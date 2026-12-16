/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Lean.Elab.Tactic.Config
public meta import Lean.Meta.Tactic.Delta
public meta import Lean.Meta.Tactic.Replace
public import Mathlib.Order.Filter.Basic

/-!
# The engine of the `rdo` tactics

The `rdo` tactics prove a property of a program by walking through it, with the engine of this file.
A tactic describes its property by a `Spec`: how to read the program off a goal, and a list of
rules. A rule says, for a construct of `rdo` such as a bind, a loop or a `match`, which step
takes apart a program headed by this construct, and which step to run on each goal it leaves. A
step is a tactic, such as `refine` with a lemma or `split`, or a function taking the goal apart in
`MetaM`, for what a tactic cannot do. The step a rule runs on the goal about a smaller program is
the `rdo` tactic itself, so that the engine walks through the whole program.

On a goal asking for the property of a program, the engine
* closes it with a hypothesis, if one matches;
* applies the rules of the construct heading the program, and runs their steps on the goals the
  first step leaves;
* otherwise, proves it with the leaf step of the spec;
* otherwise, looks through the definitions heading the program, and the coercions to functions
  such as `⇑κ` for a kernel `κ`, until a rule applies or a leaf is proved;
* otherwise, hands it back.

The bind rules of `rdo_prob` ask what follows a draw `x ← μ` to have the property only almost
everywhere, by a goal `∀ᵐ x ∂μ, P x`. On a goal `∀ᶠ x in l, P x`, the engine proves `P x` for a
variable `x`, and hands back the goals left as `∀ᶠ x in l, Q x` when they mention `x`, and as they
are otherwise. Such a goal is also closed by a hypothesis.

A goal on which a step fails is handed back unchanged. Set `trace.Tactic.rdo` to see the rules
the engine applies.
-/

public meta section

open Lean Meta Elab Tactic

namespace RDo.Tactic

initialize registerTraceClass `Tactic.rdo

/-- The options of the `rdo` tactics. -/
structure RDoConfig where
  /-- The number of definitions or coercions heading a program that the tactic looks through. -/
  fuel : Nat := 8

/-- Elaborate the options of the `rdo` tactics. -/
declare_config_elab elabRDoConfig RDoConfig

/-- A step of the engine on a goal. It returns the goals it leaves, and fails when it does not
apply. -/
inductive Step where
  /-- The step running the tactic `tac`. -/
  | tactic (tac : TSyntax `tactic)
  /-- The step running `f`, which takes the goal apart in `MetaM`: it assigns the goal and returns
  the goals it leaves. -/
  | metaM (f : MVarId → MetaM (List MVarId))

instance : Coe (TSyntax `tactic) Step :=
  ⟨.tactic⟩

instance : Coe (MVarId → MetaM (List MVarId)) Step :=
  ⟨.metaM⟩

/-- Run the step `s` on the goal `g`, a tactic without error recovery. Return the goals it leaves,
or `none`, with the state restored, if it fails or logs an error, as `done` does before aborting. -/
def Step.run? (s : Step) (g : MVarId) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let log ← Core.getMessageLog
  Core.resetMessageLog
  try
    let gs ← match s with
      | .tactic tac => Lean.Elab.Tactic.run g (withoutRecover (evalTactic tac))
      | .metaM f => do
        let gs ← f g
        unless ← g.isAssigned do throwError "the step did not assign the goal"
        pure gs
    unless (← Core.getMessageLog).hasErrors do
      Core.setMessageLog (log ++ (← Core.getMessageLog))
      return some gs
  catch _ =>
    pure ()
  saved.restore
  return none

/-- How a property of programs goes through a construct of `rdo`. -/
structure Rule where
  /-- Whether this rule applies to the programs headed by a constant. -/
  appliesTo : Name → MetaM Bool
  /-- The step taking the program apart, such as `refine lemma ?_ ?_` or `split`. -/
  step : Step
  /-- The steps to run on the goals that `step` leaves, in order. -/
  goals : List Step := []
  /-- The step to run on the goals after those of `goals`, such as the branches of a `match` that
  `split` leaves. Without it, these goals are handed back. -/
  rest : Option Step := none

/-- Whether a constant is `c`, for the rules of the programs headed by `c`. -/
def Rule.headIs (c : Name) : Name → MetaM Bool :=
  (return · == c)

/-- The rules applying the lemmas `lemmas` to the programs headed by `head`, each by
`refine lemma ?_ … ?_`, with one `?_` for each step of `goals`. -/
def Rule.ofLemmas (head : Name) (lemmas : List Name) (goals : List Step) : MetaM (List Rule) := do
  let holes ← goals.toArray.mapM fun _ ↦ `(?_)
  lemmas.mapM fun n ↦ do
    return { appliesTo := Rule.headIs head, goals,
             step := ← `(tactic| refine $(Syntax.mkApp (mkCIdent n) holes)) }

/-- A property of programs, as the engine proves it. -/
structure Spec where
  /-- The name of the tactic, for its error message. -/
  name : String
  /-- The program that a goal asking for the property is about, such as `f` in `Measurable f`. -/
  program? : Expr → MetaM (Option Expr)
  /-- The rules of the constructs of `rdo`, tried in order. -/
  rules : List Rule
  /-- The step proving the property of a program to which no rule applies. -/
  leaf : Step

/-- The constant heading the program `prog`, or heading its body when `prog` is a function. -/
def headOf? (prog : Expr) : MetaM (Option Name) :=
  lambdaTelescope prog fun _ body ↦ return body.headBeta.getAppFn.constName?

/-- The program of the goal `g`, when `g` asks for the property of `spec`. -/
def Spec.programOf? (spec : Spec) (g : MVarId) : MetaM (Option Expr) := g.withContext do
  spec.program? (← instantiateMVars (← g.getType)).cleanupAnnotations

/-- The constant heading the program of the goal `g`, when `g` asks for the property of `spec`. -/
def Spec.headOf? (spec : Spec) (g : MVarId) : MetaM (Option Name) := g.withContext do
  let some prog ← spec.programOf? g | return none
  RDo.Tactic.headOf? prog

/-- Whether `spec` has a rule for the construct heading the program of the goal `g`. -/
def Spec.hasRule (spec : Spec) (g : MVarId) : MetaM Bool := do
  let some n ← spec.headOf? g | return false
  spec.rules.anyM (·.appliesTo n)

/-- Reduce the target of the goal `g` with `dsimp only`, which removes the `let`s and the β-redexes
that the elaboration of `rdo` leaves. Return `none` if this proves `g`, as `Lean.Meta.dsimpGoal`
does. -/
def dsimpOnly (g : MVarId) : TacticM (Option MVarId) := do
  match ← Step.run? (← `(tactic| dsimp only)) g with
  | some [] => return none
  | some [g'] => return some g'
  | _ => return some g

/-- Replace the target `T` of the goal `g` with `f T`, which is defeq to it. Return `none` if
`f T` is `T`. -/
def replaceTarget? (g : MVarId) (f : Expr → MetaM Expr) : MetaM (Option MVarId) := do
  let target ← instantiateMVars (← g.getType)
  let target' ← f target
  if target' == target then return none
  return some (← g.replaceTargetDefEq target')

/-- Look through the coercion `⇑f` to a function heading the program `prog` of the goal `g`, such
as a kernel `κ` in `κ a`: unfold the definition heading `f`, then reduce the coercion of the
structure it gives, such as `⇑{ toFun := fun a ↦ … }`, to its field. When `f` unfolds to another
definition, its coercion is kept, for the next step. Return `none` if `f` is not headed by a
definition, as when it is a variable, or if it depends on the variables of `prog`. -/
def unfoldCoe? (g : MVarId) (prog : Expr) : MetaM (Option MVarId) := g.withContext do
  let some coe ← lambdaTelescope prog fun xs body ↦ do
      let body := body.headBeta
      -- `DFunLike.coe F α β inst f` takes five arguments before those of `f`.
      unless body.isAppOf ``DFunLike.coe && 5 ≤ body.getAppNumArgs do return none
      let coe := body.getBoundedAppFn (body.getAppNumArgs - 5)
      return if coe.hasAnyFVar (xs.contains <| .fvar ·) then none else some coe
    | return none
  let .const n _ := coe.appArg!.getAppFn | return none
  unless (← getConstInfo n).hasValue do return none
  let coe' ← deltaExpand coe (· == n)
  let fn ← withReducibleAndInstances <| whnf coe'
  -- When the definition unfolds to another one, such as `Kernel.comap κ g hg`, keep its coercion.
  let fn := if fn.getAppFn.isProj then coe' else fn
  replaceTarget? g (pure <| ·.replace fun e ↦ if e == coe then some fn else none)

/-- Look through the definition heading the program `prog` of the goal `g`, or through the coercion
to a function heading it, with `unfoldCoe?`. The constructs for which `isConstruct` holds are not
looked through. Return `none` if `prog` is headed by such a construct, by a variable, or by a
constant that cannot be unfolded. -/
def unfoldHead? (isConstruct : Name → MetaM Bool) (g : MVarId) (prog : Expr) :
    MetaM (Option MVarId) := g.withContext do
  let some n ← RDo.Tactic.headOf? prog | return none
  if ← isConstruct n then return none
  if n == ``DFunLike.coe then return ← unfoldCoe? g prog
  if (← isProjectionFn n) || !(← getConstInfo n).hasValue then return none
  replaceTarget? g (deltaExpand · (· == n))

/-- Look through the definition heading the program of the goal `g`, or through the coercion to a
function heading it, with `unfoldHead?`. The constructs that `spec` has rules for are not looked
through. -/
def Spec.unfold? (spec : Spec) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some prog ← spec.programOf? g | return none
  unfoldHead? (fun n ↦ spec.rules.anyM (·.appliesTo n)) g prog

/-- Prove the goal `g` with a rule of `spec`, or as a leaf. Return the goals handed back, or `none`
if neither applies. -/
def Spec.applyRules? (spec : Spec) (g : MVarId) : TacticM (Option (List MVarId)) := do
  if let some n ← spec.headOf? g then
    for rule in spec.rules do
      unless ← rule.appliesTo n do continue
      let some gs ← rule.step.run? g | continue
      trace[Tactic.rdo] "{n}:{indentExpr (← g.getType)}"
      let mut handed : Array MVarId := #[]
      for g' in gs, i in [:gs.length] do
        match rule.goals[i]? <|> rule.rest with
        | some s => handed := handed ++ ((← s.run? g').getD [g'])
        | none => handed := handed.push g'
      return some handed.toList
  spec.leaf.run? g

/-- Look through the definitions heading the program of the goal `g`, at most `fuel` of them,
until a rule of `spec` applies or a leaf is proved. -/
def Spec.lookThrough? (spec : Spec) (g : MVarId) (fuel : Nat) : TacticM (Option (List MVarId)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let some g ← spec.unfold? g | return none
    let some g ← dsimpOnly g | return some []
    match ← spec.applyRules? g with
    | some gs => return some gs
    | none => spec.lookThrough? g fuel

/-- Prove the goal `g` as far as the engine of `spec` can, looking through at most `fuel`
definitions, and return the goals it hands back. When the engine looks through a definition and
then gets stuck on a construct of its body, the goal about the definition is handed back rather
than the goal about the construct. -/
def Spec.walk (spec : Spec) (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if (← spec.programOf? g).isNone then return [g]
  if ← withReducible g.assumptionCore then return []
  let s ← saveState
  let some g' ← dsimpOnly g | return []
  if let some gs ← spec.applyRules? g' then return gs
  if let some gs ← spec.lookThrough? g' fuel then
    if not (← gs.anyM (spec.hasRule ·)) then return gs
  s.restore
  return [g]

/-- The name of the bound variable of `∀ᶠ x in l, P x`, from the predicate before its metavariables
are instantiated. When `P x` applies a continuation `?f` to `x`, as the statements of the bind
lemmas do, the name is `u` if `?f := fun u ↦ …`, the name of the value drawn, the name of the
original bound variable otherwise. -/
def eventuallyVarName (p : Expr) : MetaM Name := do
  let .lam n type body _ := p | return `x
  withLocalDeclD n type fun y ↦ do
    let some e := (body.instantiate1 y).find? fun e ↦
        e.isApp && e.appArg! == y && e.appFn!.getAppFn.isMVar | return n
    let .lam u .. ← instantiateMVars e.appFn! | return `x
    return u

/-- A goal left by the proof of `P x`, in `openEventually?`. -/
structure GoalLeft where
  /-- The goal, reverted to the context of `x`: its statement is `∀ Γ, T`, for the goal `T` left
  and the hypotheses `Γ` introduced after `x`. -/
  goal : MVarId
  /-- The number of hypotheses of `Γ`. -/
  numHyps : Nat
  /-- The statement `∀ Γ, T`. -/
  stmt : Expr
  /-- Whether `∀ Γ, T` mentions `x`. -/
  mentionsX : Bool

/-- Prove `∀ᶠ x in l, P x` in the context `gDecl`, from a proof `proof : P x` in the context of `x`
and of the hypotheses `hs`, one `h : ∀ Γ, T` for each goal of `left`.

A hypothesis mentioning `x`, such as `h₁ : x < 1 → 0 < x`, is given almost everywhere by a new goal
`G₁ : ∀ᶠ x in l, x < 1 → 0 < x`. Another hypothesis, such as `h₂ : 0 < c`, is given by a new goal
`G₂ : 0 < c`. The proof is then
```
(fun h₂ ↦ Filter.Eventually.mp G₁ (Filter.Eventually.of_forall fun x h₁ ↦ proof)) G₂
```
with one `Filter.Eventually.mp` for each hypothesis mentioning `x`, and `G₂` substituted for `h₂`.

Return this proof and the goals handed back: `G₁`, unless a hypothesis of the context proves it,
and `G₂` with its hypotheses `Γ` introduced, so that its goal is `T`. -/
def eventuallyOfGoalsLeft (gDecl : MetavarDecl) (l x proof : Expr) (left : Array GoalLeft)
    (hs : Array Expr) : MetaM (Expr × List MVarId) := do
  let mut handed := #[]
  let mut aboutX := #[]
  let mut others := #[]
  let mut otherGoals := #[]
  for r in left, h in hs do
    if r.mentionsX then
      let goal ← mkFreshExprMVarAt gDecl.lctx gDecl.localInstances
        (← mkAppM ``Filter.Eventually #[← mkLambdaFVars #[x] r.stmt, l]) .syntheticOpaque
      aboutX := aboutX.push (h, goal)
      unless ← withReducible goal.mvarId!.assumptionCore do handed := handed.push goal.mvarId!
    else
      let goal ← mkFreshExprMVarAt gDecl.lctx gDecl.localInstances r.stmt .syntheticOpaque
      others := others.push h
      otherGoals := otherGoals.push goal
      handed := handed.push (← goal.mvarId!.introNP r.numHyps).2
  let mut eventually ← mkAppOptM ``Filter.Eventually.of_forall
    #[none, none, some l, some (← mkLambdaFVars (#[x] ++ aboutX.map (·.1)) proof)]
  for (_, goal) in aboutX do
    eventually ← mkAppM ``Filter.Eventually.mp #[goal, eventually]
  return ((← mkLambdaFVars others eventually).beta otherGoals, handed.toList)

/-- Prove the goal `g`, of the form `∀ᶠ x in l, P x`, with a hypothesis, or by proving `P x` for a
new `x` with `prove`. A goal `T` left in the context of `x` and of the hypotheses `Γ` introduced
after it is handed back as `∀ᶠ x in l, ∀ Γ, T` when `T` or `Γ` mention `x`, unless a hypothesis
proves it, and as `T`, in the context of `Γ`, otherwise. Return `none` if `g` is not of this form,
or if `prove` makes no progress on `P x` and `x` keeps its name. -/
def openEventually? (prove : MVarId → TacticM (List MVarId)) (g : MVarId) :
    TacticM (Option (List MVarId)) := g.withContext do
  let raw := (← g.getType).cleanupAnnotations
  let_expr Filter.Eventually α p l := (← instantiateMVars raw).cleanupAnnotations | return none
  if ← withReducible g.assumptionCore then return some []
  -- Name the variable after the value drawn, rather than after the variable of the bind lemma.
  let name ← eventuallyVarName <|
    if raw.isAppOfArity ``Filter.Eventually 3 then raw.appFn!.appArg! else p
  let (g, p, renamed) ← match p with
    | .lam n type body bi =>
      if n == name then pure (g, p, false) else
        let p := Expr.lam name type body bi
        pure (← g.replaceTargetDefEq (← mkAppM ``Filter.Eventually #[p, l]), p, true)
    | _ => pure (g, p, false)
  let target ← instantiateMVars (← g.getType)
  let gDecl ← g.getDecl
  withLocalDeclD name α fun x ↦ do
    let xId := x.fvarId!
    let body ← mkFreshExprSyntheticOpaqueMVar (p.beta #[x])
    let (_, bodyGoal) ← body.mvarId!.intros
    let left ← prove bodyGoal
    if left == [bodyGoal] then return if renamed then some [g] else none
    let left ← (← left.filterM fun r ↦ return !(← r.isAssigned)).toArray.mapM fun r ↦ do
      let (hyps, r) ← r.revertAfter xId
      let stmt ← instantiateMVars (← r.getType)
      return ({ goal := r, numHyps := hyps.size, stmt, mentionsX := stmt.containsFVar xId } :
        GoalLeft)
    -- The proof of `P x` takes a hypothesis `h : ∀ Γ, T` for each goal left.
    withLocalDeclsDND (left.map (`h, ·.stmt)) fun hs ↦ do
      for r in left, h in hs do
        r.goal.assign h
      let (proof, handed) ← eventuallyOfGoalsLeft gDecl l x (← instantiateMVars body) left hs
      unless ← isDefEq (← inferType proof) target do
        throwError "the goals left do not give `∀ᶠ x in l, P x`"
      g.assign proof
      return some handed

/-- Prove the goal `g` as far as the engine of `spec` can, after opening its `∀ᶠ`, looking through
at most `fuel` definitions. Return the goals it hands back. -/
partial def Spec.prove (spec : Spec) (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := do
  match ← openEventually? (spec.prove fuel) g with
  | some gs => return gs
  | none => spec.walk fuel g

/-- Remove the duplicates from `gs`: a goal with the statement of an earlier goal, in a local
context extending it, is assigned to that goal. -/
def shareDuplicateGoals (gs : List MVarId) : MetaM (List MVarId) := do
  let mut kept : Array (MVarId × Expr) := #[]
  for g in gs do
    let decl ← g.getDecl
    let type ← instantiateMVars decl.type
    let dup ← kept.findM? fun (k, kType) ↦ do
      return (← k.getDecl).lctx.isSubPrefixOf decl.lctx && type == kType
    match dup with
    | some (k, _) => g.assign (mkMVar k)
    | none => kept := kept.push (g, type)
  return kept.toList.map (·.1)

/-- Run the engine of `spec` with the options `cfg` on the main goal, and replace it with the goals
handed back. Fail if the engine makes no progress. -/
def evalRDo (spec : Spec) (cfg : RDoConfig) : TacticM Unit := do
  let main ← getMainGoal
  let (_, g) ← main.intros
  let gs ← shareDuplicateGoals (← spec.prove cfg.fuel g)
  if gs == [g] then throwError "`{spec.name}` made no progress"
  let tag ← main.getTag
  for g' in gs do
    g'.setTag tag
  replaceMainGoal gs

end RDo.Tactic

end
