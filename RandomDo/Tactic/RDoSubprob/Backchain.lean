/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.Intro
public meta import Lean.Meta.Tactic.Symm

/-!
# The `backchain` tactic

`backchain` proves a goal by backward chaining: it applies a hypothesis whose conclusion is the
goal, then proves the premises of this hypothesis in the same way. It unifies up to the reducible
definitions and the instances, where `solve_by_elim` unfolds every definition by default. It
proves `a = b` from `b = a`, and does not try `exfalso`.

## The search

A *hole* is a metavariable `?x`: a term left to find. A goal is a hole, and proving it is filling
it with a proof. The search keeps an *agenda*, the list of the holes left to fill, which starts
with the goal. It fills the first hole of the agenda with a *candidate*: a hypothesis, a lemma
given to the tactic, or the constructor of the goal.

To prove `⊢ p c₀` with the candidate `h : ∀ c, 0 < c → p c`, `applyCandidate`
* replaces the arguments of `h` by the holes `?c` and `?hc : 0 < ?c`;
* unifies the conclusion `p ?c` with the goal, which fills `?c` with `c₀`;
* fills the goal with `h ?c ?hc`;
* returns the holes left, here `?hc : 0 < c₀`, which are put first in the agenda.

When no candidate proves a goal `a = b`, they are tried again on `b = a`. This holds for every
relation with a `@[symm]` lemma, such as `≠` or `↔`.

## Backtracking

A candidate may fill a hole that the rest of the agenda shares. When the rest then fails, the
search empties the holes that the candidate filled, and tries the next candidate. Take the
hypotheses `hb : 0 < b`, `ha : 0 < a`, `hb1 : b < 1` and `h : ∀ c, 0 < c → c < 1 → p`, in this
order. The premise `0 < ?c` is first proved by `ha`, the newest hypothesis that fits, which fills
`?c` with `a`. No candidate proves `a < 1`, so the search empties `?c` and proves `0 < ?c` by `hb`.

A goal without holes is proved alone, and only once: none of its proofs changes the rest of the
agenda. When it fails, the failure is recorded: the same goal, with the same hypotheses, then fails
at once wherever the search meets it again.

## Termination

The search fails at the recursion limit `maxRecDepth`, so that it stops on hypotheses such as
`p → q` and `q → p`.
-/

public meta section

open Lean Meta Elab Tactic

namespace RDo.Tactic.Backchain

/-- A hole of the agenda, and how it is filled. -/
inductive Hole where
  /-- A proposition, proved by a candidate. -/
  | prop (goal : MVarId)
  /-- An instance argument `[C]`, found by instance synthesis. -/
  | inst (hole : MVarId)
  /-- Another argument, such as `c : ℝ`, that the propositions before it must fill. -/
  | data (hole : MVarId)

/-- A goal without holes, as the failure cache stores it. -/
structure HoleFreeGoal where
  /-- The statement of the goal. -/
  type : Expr
  /-- The hypotheses of the goal, with their types and the values of the `let` variables. The
  types matter: when the search backtracks, `h : t ?c` may read `t a`, then `t b`. -/
  hyps : Array (FVarId × Expr × Option Expr)
  deriving BEq, Hashable

/-- What the search keeps when it backtracks. -/
structure State where
  /-- The goals without holes that failed. -/
  failed : Std.HashSet HoleFreeGoal := {}

/-- The monad of the search, which reads the lemmas given to the tactic. Emptying the holes with
`SavedState.restore` leaves its `State` as it is. -/
abbrev SearchM : Type → Type := ReaderT (Array Expr) <| StateRefT State MetaM

/-! ### One candidate -/

/-- The term `e`, with universe levels of its own when it is a declaration. A lemma polymorphic in
universes may be used twice in a proof, at different levels: with shared levels, its first use
would choose for the second one. -/
def withFreshLevels : Expr → MetaM Expr
  | .const name _ => mkConstWithFreshMVarLevels name
  | e => pure e

/-- The goal `goal` as the failure cache stores it, when neither its statement nor its hypotheses
have holes. -/
def holeFree? (goal : MVarId) : MetaM (Option HoleFreeGoal) := do
  -- `instantiateMVars` writes the holes that are filled as their values.
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar then return none
  let mut hyps := #[]
  for h in (← goal.getDecl).lctx do
    -- A hypothesis introduced under a binder may have a hole in its type, or in its value for a
    -- `let`.
    let hypType ← instantiateMVars h.type
    let value ← h.value?.mapM instantiateMVars
    if hypType.hasMVar || value.any (·.hasMVar) then return none
    hyps := hyps.push (h.fvarId, hypType, value)
  return some { type, hyps }

/-- Fill `goal` with the candidate `e`, and return the arguments of `e` left to find. Fail when the
conclusion of `e` is not the goal. -/
def applyCandidate (goal : MVarId) (e : Expr) : MetaM (List Hole) :=
  -- `withContext` gives access to the hypotheses of `goal`.
  goal.withContext do
    let e ← withFreshLevels e
    -- `forallMetaTelescope` replaces the arguments of `e` by holes: `h : ∀ c, 0 < c → p c` gives
    -- `?c`, `?hc : 0 < ?c` and the conclusion `p ?c`. A `BinderInfo` says whether an argument
    -- is written `(x)`, `{x}` or `[x]`.
    let (args, binderInfos, conclusion) ← forallMetaTelescope (← inferType e)
    -- `isDefEq` unifies the conclusion with the goal, which fills the holes it mentions. Under
    -- `withReducibleAndInstances`, it unfolds only the reducible definitions and the instances.
    unless ← withReducibleAndInstances (isDefEq conclusion (← goal.getType)) do
      throwError "the conclusion is not the goal"
    -- The goal is filled with `h ?c ?hc`.
    goal.assign (mkAppN e args)
    -- The holes left go to the agenda, sorted by the way they are filled.
    let mut holeFreeProps := #[]
    let mut propsWithHoles := #[]
    let mut others := #[]
    for arg in args, binderInfo in binderInfos do
      -- `arg` is the term `?x`, and `hole` is the name of this hole.
      let hole := arg.mvarId!
      if ← hole.isAssigned then continue
      if binderInfo.isInstImplicit then
        let type ← instantiateMVars (← hole.getType)
        -- An instance whose type has no hole is found at once: a lemma whose instance does not
        -- exist then fails before its premises are proved.
        if type.hasExprMVar then
          others := others.push (.inst hole)
        else
          hole.assign (← synthInstance type)
      else if ← isProp (← hole.getType) then
        -- A premise `∀ x, q x` is proved under its binders: `intros` fills it with `fun x ↦ ?h`
        -- and returns `?h`.
        let (_, premise) ← hole.intros
        if (← holeFree? premise).isSome then
          holeFreeProps := holeFreeProps.push (.prop premise)
        else
          propsWithHoles := propsWithHoles.push (.prop premise)
      else
        others := others.push (.data hole)
    -- A proposition without holes does not depend on the other ones: it goes first, to fail
    -- early. The propositions go before the other arguments, which they may fill.
    return (holeFreeProps ++ propsWithHoles ++ others).toList

/-- Whether the relation of `goal`, such as `=` in `a = b`, has a `@[symm]` lemma. -/
def isSymmetric (goal : MVarId) : MetaM Bool := do
  let type ← instantiateMVars (← goal.getType)
  -- `getSymmLems` fails when `type` is not a relation `r a b`.
  try return !(← type.cleanupAnnotations.getSymmLems).isEmpty
  catch _ => return false

/-- The constructor of the proposition `p`, when it has exactly one: `And.intro` for `a ∧ b`,
`Exists.intro` for `∃ x, q x`. -/
def soleConstructor? (p : Expr) : MetaM (Option Expr) := do
  -- `whnfR` unfolds the reducible definitions heading `p`, to reach an inductive type.
  let p ← whnfR p
  -- The symbol heading `p`, such as `And` in `And a b`.
  let .const name _ := p.getAppFn | return none
  -- Its declaration must be an inductive type with one constructor.
  let some (.inductInfo { ctors := [ctor], .. }) := (← getEnv).find? name | return none
  -- A type of data, such as `ℕ × ℕ`, is not proved by its constructor.
  unless ← isProp p do return none
  return some (← mkConstWithFreshMVarLevels ctor)

/-- The candidates for `goal`, in the order they are tried: its hypotheses from the newest to the
oldest, the lemmas given, then its constructor. -/
def candidates (goal : MVarId) : SearchM (Array Expr) := goal.withContext do
  -- The hypotheses that are proofs, and not variables such as `c : ℝ`.
  let hyps ← (← getLocalHyps).filterM fun h ↦ do isProp (← inferType h)
  let lemmas ← read
  let ctor ← soleConstructor? (← goal.getType)
  return hyps.reverse ++ lemmas ++ ctor.toArray

/-! ### The agenda -/

/-- Run `proof`, which proves `goal`, and record its failure. Fail at once when `goal` has already
failed. -/
def unlessFailed (goal : HoleFreeGoal) (proof : SearchM Unit) : SearchM Unit := do
  if (← get).failed.contains goal then throwError "the goal has already failed"
  try proof
  catch ex =>
    modify fun s ↦ { s with failed := s.failed.insert goal }
    throw ex

mutual

/-- Fill the holes of the agenda, in order. -/
partial def search (agenda : List Hole) : SearchM Unit := withIncRecDepth do
  -- `withIncRecDepth` fails at `maxRecDepth`, on a search that never ends.
  match agenda with
  | [] => pure ()
  | .inst hole :: rest => do
    -- A proposition before it may have filled it.
    unless ← hole.isAssigned do
      hole.withContext do hole.assign (← synthInstance (← hole.getType))
    search rest
  | .data hole :: rest => do
    unless ← hole.isAssigned do throwError "an argument is left undetermined"
    search rest
  | .prop goal :: rest => do
    -- Unifying another hole may have filled this one.
    if ← goal.isAssigned then return ← search rest
    match ← holeFree? goal with
    | none =>
      -- The candidate chosen fills holes that `rest` may share: `tryCandidates` keeps a
      -- candidate only if `rest` succeeds after it.
      tryCandidates goal rest
    | some holeFree =>
      -- None of the proofs of `goal` changes `rest`: `goal` is proved alone, once.
      unlessFailed holeFree (tryCandidates goal [])
      search rest

/-- Prove `goal`, then fill the holes of `rest`, with the first candidate that allows both. -/
partial def tryCandidates (goal : MVarId) (rest : List Hole) : SearchM Unit := do
  let candidates ← candidates goal
  -- The candidates are tried on `a = b`, then on `b = a`.
  let swaps := if ← isSymmetric goal then [false, true] else [false]
  for swap in swaps do
    for e in candidates do
      -- A snapshot of the holes, to empty those that a failed attempt has filled.
      let saved ← Meta.saveState
      try
        -- `applySymm` fills the goal `a = b` with `Eq.symm ?h`, and returns `?h : b = a`.
        let target ← if swap then goal.withContext goal.applySymm else pure goal
        let holes ← applyCandidate target e
        search (holes ++ rest)
        return
      catch _ =>
        saved.restore
  goal.withContext do throwError "no hypothesis or lemma proves{indentExpr (← goal.getType)}"

end

/-- Prove `goal` by backward chaining, with its hypotheses and `lemmas`. -/
def prove (goal : MVarId) (lemmas : Array Expr) : MetaM Unit := do
  -- A goal `∀ x, q x` is proved under its binders.
  let (_, goal) ← goal.intros
  -- The search reads `lemmas`, and starts with no failure.
  ((search [.prop goal]).run lemmas).run' {}

/-! ### The tactic -/

/-- `backchain` proves the goal with a hypothesis whose conclusion is the goal, and proves the
premises of this hypothesis in the same way. It also uses the constructor of a goal such as `p ∧ q`
or `∃ x, p x`, and proves a goal `a = b` from `b = a`, as for every relation with a `@[symm]`
lemma. `backchain [t₁, …, tₙ]` also uses the proofs `tᵢ`, and ignores the terms that are not
proofs.

It unifies up to the reducible definitions and the instances, and does not reason by
contradiction. -/
syntax (name := backchain) "backchain" (" [" term,* "]")? : tactic

/-- Elaborate a lemma given to `backchain`. -/
def elabLemma (stx : Term) : TacticM Expr := do
  -- `resolveId?` reads a name as a hypothesis or a declaration, without its arguments: each use
  -- of the lemma then has holes of its own.
  let named? ← if stx.raw.isIdent then Term.resolveId? stx (withInfo := true) else pure none
  match named? with
  | some e => return e
  -- Another term, such as `h.le`, is elaborated once.
  | none => elabTerm stx none

elab_rules : tactic
  | `(tactic| backchain $[[$terms,*]]?) => withMainContext do
    -- Without brackets, no lemma is given.
    let terms := match terms with
      | some terms => terms.getElems
      | none => #[]
    let mut lemmas := #[]
    for term in terms do
      let e ← elabLemma term
      -- A hypothesis is already a candidate, and a term that is not a proof cannot be one.
      if !e.isFVar && (← isProp (← inferType e)) then lemmas := lemmas.push e
    -- `liftMetaFinishingTactic` runs on the main goal a function that must close it.
    liftMetaFinishingTactic (prove · lemmas)

end RDo.Tactic.Backchain

end
