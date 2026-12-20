/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.FunProp
public meta import Mathlib.Tactic.Measurability
public meta import Mathlib.Util.AddRelatedDecl
public meta import RandomDo.Tactic.Core
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable

/-!
# The `rdo_subprob` and `rdo_measurable` tactics

`rdo_subprob` proves a goal `prog Set.univ ≤ 1` for an `rdo` program in the `Measure` monad, and
`rdo_measurable` a goal `Measurable prog`. They run the engine of `RandomDo.Tactic.Core` with the
lemmas of `RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass` and of
`RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable`, and hand back the goals they cannot
prove. The leaves of `rdo_measurable` are proved by `fun_prop`.

The two tactics call each other: `rdo_measurable` needs the finiteness of the measures a program
binds, and `rdo_subprob` the measurability of what follows a draw.

The attribute `@[rdo_measurable]` adds the lemma `measurable_prog` for a program `prog`, and
registers it with `fun_prop`.
-/

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic MeasureTheory

namespace RDo.Tactic

/-- `rdo_subprob` proves that an `rdo` program in the `Measure` monad has mass at most `1`, that
is, a goal `prog Set.univ ≤ 1`, without asking its loops to terminate. It closes the draws with
`prob_le_one` or with a hypothesis, and hands back the goals it cannot prove. A condition on a
value `x` drawn from `μ` is handed back as a goal `∀ᵐ x ∂μ, P x`.

* `rdo_subprob (fuel := n)` looks through up to `n` definitions heading each program, `8` by
  default.
* On a goal `∀ᶠ x in l, prog x Set.univ ≤ 1`, `rdo_subprob` proves the property for a variable
  `x`, and hands back what it cannot prove under `∀ᶠ x in l`. -/
syntax (name := rdoSubprob) "rdo_subprob" optConfig : tactic

/-- `rdo_measurable` proves that an `rdo` program in the `Measure` monad depends measurably on its
parameter, that is, a goal `Measurable prog`.

It walks through the constructs of the program, proves the leaves with `fun_prop`, or with
`measurable_of_countable` when the parameter has a countable type, and looks through the
definitions it meets. It hands back the goals it cannot prove, such as the
measurability of the set where the condition of an `if` holds.

It splits a `match` on a value computed from the last values drawn, whatever its type, when these
values have countable types such as `Bool` or `ℕ`. It also splits a `match` on a value of a
countable type with measurable singletons, such as `Bool`, `ℕ` or `Option ℕ`, and then hands back
the measurability of this value when it cannot prove it.

* `rdo_measurable [f, g]` also unfolds the definitions `f` and `g` in the leaves, as
  `fun_prop [f, g]` does.
* `rdo_measurable (fuel := n)` looks through up to `n` definitions heading each program, `8` by
  default.

Example:

```
noncomputable def prog (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

example : Measurable prog := by
  rdo_measurable
```
-/
syntax (name := rdoMeasurable) "rdo_measurable" optConfig (" [" ident,* "]")? : tactic

/-! ### The rules -/

/-- The rules of a property of measures, such as having mass at most `1`, that goes through a bind
by the tactic `bind`, through a `for` loop by the lemmas `forIn`, or `forIn'` when its body reads
the membership of the element, and through an `if` or a `match` by cases. The tactic `self` proves
the property of a smaller program, and `measurable` the measurability of what follows a draw. -/
def massRules (self measurable bind : TSyntax `tactic) (forIn forIn' : List Name) :
    MetaM (List Rule) := do
  let split ← `(tactic| split)
  return [
    { appliesTo := Rule.headIs ``MeasurableSpaceBind.mBind, step := bind,
      goals := [self, measurable, self] },
    { appliesTo := fun n ↦ return n == ``ite || n == ``dite || (← isMatcher n), step := split,
      rest := self },
    { appliesTo := Rule.headIs ``Break.runK, step := ← `(tactic| (unfold Break.runK; split)),
      rest := self }] ++
    (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn forIn [measurable, self]) ++
    (← Rule.ofLemmas ``MeasurableSpaceForIn'.mForIn' forIn' [measurable, self])

/-- The spec of `rdo_subprob`, whose calls to the `rdo` tactics take the options `cfg`. -/
def subprobSpec (cfg : TSyntax ``Parser.Term.optConfig) : MetaM Spec := do
  let self ← `(tactic| rdo_subprob $cfg)
  let measurable ← `(tactic| rdo_measurable $cfg)
  let rules ← massRules self measurable
    (bind := ← `(tactic|
      refine Measure.bind_apply_univ_le_one ?_ (Measurable.aemeasurable ?_) ?_))
    (forIn := [``Measure.mForIn_list_apply_univ_le_one, ``Measure.mForIn_array_apply_univ_le_one,
      ``Measure.mForIn_vector_apply_univ_le_one, ``Measure.mForIn_loop_apply_univ_le_one])
    (forIn' := [``Measure.mForIn'_list_apply_univ_le_one,
      ``Measure.mForIn'_array_apply_univ_le_one, ``Measure.mForIn'_vector_apply_univ_le_one])
  return {
    name := "rdo_subprob"
    program? := fun e ↦ do
      let_expr LE.le _ _ lhs _ := e | return none
      let_expr DFunLike.coe F _ _ _ μ _ := lhs | return none
      return if F.isAppOf ``Measure then some μ else none
    rules := {
      appliesTo := Rule.headIs ``MeasurableSpaceLoop.mRepeatM
      step := ← `(tactic| refine Measure.mRepeatM_apply_univ_le_one ?_ ?_ _)
      goals := [measurable, self] } :: rules
    leaf := ← `(tactic| first | exact prob_le_one | solve_by_elim only [*]) }

/-- Take apart a goal `Measurable fun a ↦ match d a, … with …`, where the value `d a` matched on
depends on `a`, by `measurable_bind_of_countable`. Return the goals that the function is measurable
for each value `i` matched on, `∀ i, Measurable fun a ↦ match i, … with …`, and that `d` is
measurable. Fail if no value matched on depends on `a`, or if its type is not countable with
measurable singletons. -/
def abstractMatch (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let_expr Measurable _ _ _ _ f := target.cleanupAnnotations | throwError "not a `Measurable` goal"
  let .lam n type body bi := f.consumeMData | throwError "not a function"
  let (hFType, hdType) ← withLocalDecl n bi type fun a ↦ do
    let body := (body.instantiate1 a).headBeta
    let some app ← matchMatcherApp? body | throwError "not a `match`"
    let some d := app.discrs.find? (·.containsFVar a.fvarId!) |
      throwError "no value matched on depends on the argument"
    withLocalDeclD `i (← inferType d) fun i ↦ do
      let F ← mkLambdaFVars #[a] ((← kabstract body d).instantiate1 i)
      unless ← isTypeCorrect F do throwError "the value matched on cannot be abstracted"
      return (← mkForallFVars #[i] (← mkAppM ``Measurable #[F]),
        ← mkAppM ``Measurable #[← mkLambdaFVars #[a] d])
  let hF ← mkFreshExprSyntheticOpaqueMVar hFType
  let hd ← mkFreshExprSyntheticOpaqueMVar hdType
  let proof ← mkAppM ``measurable_bind_of_countable #[hF, hd]
  unless ← isDefEq (← inferType proof) target do
    throwError "`measurable_bind_of_countable` does not give the goal"
  g.assign proof
  return [hF.mvarId!, hd.mvarId!]

/-- The spec of `rdo_measurable`, whose calls to the `rdo` tactics take the options `cfg`, and
whose leaves unfold the definitions `ids`. -/
def measurableSpec (cfg : TSyntax ``Parser.Term.optConfig) (ids : Array Ident) : MetaM Spec := do
  let self ← `(tactic| rdo_measurable $cfg [$ids,*])
  let finite ← `(tactic| (intros; first
    | exact measure_ne_top _ _
    | solve_by_elim only [*]
    | (refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_; rdo_subprob $cfg; done)))
  let setOf ← `(tactic| (apply Measurable.setOf; fun_prop))
  /- A `match` on a value that varies is split once this value is fixed. The rules first fix the
  second or the first component of the pair the program reads, when it has a countable type: the
  value matched on may be computed from it, whatever its type. `dsimp +instances only` then reduces
  the projections of the pair, and fails when there are none: the `match` then reads the whole
  pair. It reduces them also in the `Decidable` instance of an `if`: `split` checks only the
  condition of the `if`, and builds an ill-typed proof when its instance reads the pair. Otherwise,
  `abstractMatch` fixes the value matched on itself, when it has a countable type. -/
  let reduce ← `(tactic| dsimp +instances only)
  let splitMatch : List Step := [← `(tactic| split),
    ← `(tactic| (refine measurable_from_prod_countable_left fun _ ↦ ?_; $reduce:tactic)),
    ← `(tactic| (refine measurable_from_prod_countable_right fun _ ↦ ?_; $reduce:tactic)),
    abstractMatch]
  return {
    name := "rdo_measurable"
    program? := fun e ↦ do
      let_expr Measurable _ _ _ _ f := e | return none
      return some f
    rules := [
      { appliesTo := Rule.headIs ``MeasurableSpacePure.mPure
        step := ← `(tactic| refine LawfulMeasurableSpaceMonad.measurable_mPure.comp ?_)
        goals := [self] }] ++
      (← Rule.ofLemmas ``MeasurableSpaceBind.mBind [``Measurable.mBind] [self, finite, self]) ++
      (← Rule.ofLemmas ``ite [``Measurable.ite]
        [← `(tactic| first | $setOf:tactic | measurability), self, self]) ++
      (← Rule.ofLemmas ``dite [``Measurable.dite_setOf]
        [← `(tactic| first | $setOf:tactic | measurability), self, self]) ++
      (← Rule.ofLemmas ``Break.runK [``Measurable.breakRunK] [self, self, self]) ++
      splitMatch.map ({ appliesTo := isMatcher, step := ·, rest := self }) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn [``Measurable.mForIn_loop_fixed]
        [self, self]) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn [``Measurable.mForIn_list,
        ``Measurable.mForIn_array, ``Measurable.mForIn_vector, ``Measurable.mForIn_loop]
        [self, self, finite]) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn [``Measurable.mForIn_list_comp,
        ``Measurable.mForIn_array_comp, ``Measurable.mForIn_vector_comp]
        [self, self, self, finite]) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn'.mForIn' [``Measurable.mForIn'_list,
        ``Measurable.mForIn'_array, ``Measurable.mForIn'_vector] [self, self, finite])
    leaf := ← `(tactic| first
      | fun_prop (disch := first | $setOf:tactic | ($finite:tactic; done) | measurability) [$ids,*]
      | exact measurable_of_countable _) }

elab_rules : tactic
  | `(tactic| rdo_subprob $cfg:optConfig) => do
    evalRDo (← subprobSpec cfg) (← elabRDoConfig cfg)

elab_rules : tactic
  | `(tactic| rdo_measurable $cfg:optConfig $[[$ids?,*]]?) => do
    evalRDo (← measurableSpec cfg (ids?.map (·.getElems) |>.getD #[])) (← elabRDoConfig cfg)

/-! ### Adding the lemma of an attribute on a program -/

/-- Run `k` on the arguments of the program `declName` and on `declName` applied to them, after
checking that it is valued in `Measure`. The error names the attribute `attr`. -/
def withProgram {α : Type} (attr : String) (declName : Name) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  let info ← getConstInfo declName
  forallTelescope info.type fun args body ↦ do
    unless body.isAppOfArity ``Measure 2 do
      throwError "`@[{attr}]` applies to a program valued in `Measure`, but \
        `{.ofConstName declName}` is valued in{indentExpr body}"
    k args (mkAppN (mkConst declName (info.levelParams.map .param)) args)

/-- Prove `goal` with the tactic `tac`. Fail, rather than give a proof with `sorry`, when `tac`
fails or leaves goals, which are reported. The tactic runs on the goal itself, rather than in a
`by` block whose proof a module would move to an auxiliary lemma, out of the sight of
`Expr.hasSyntheticSorry`. -/
def proveWith (goal : Expr) (tac : TSyntax `tactic) : MetaM Expr := withoutExporting do
  let g ← mkFreshExprSyntheticOpaqueMVar goal
  let left ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (evalTactic tac)
  unless left.isEmpty do
    Term.reportUnsolvedGoals left
    throwAbortCommand
  let proof ← instantiateMVars g
  if proof.hasSyntheticSorry then throwAbortCommand
  return proof

/-- Add the lemma `pref ++ src` about the program `src`, proved by `prove`, and register it with
`register`. This is the attribute `@[attr]`. -/
def addProgramLemma (attr pref : String) (prove : Name → MetaM Expr)
    (register : Name → MetaM Unit) (src : Name) (ref : Syntax) (optAttr : TSyntax ``optAttrArg)
    (kind : AttributeKind) : AttrM Unit := MetaM.run' do
  unless kind == AttributeKind.global do
    throwError "`@[{attr}]` must be global"
  let tgt := src.appendBefore pref
  addRelatedDecl src tgt ref optAttr fun _ levels ↦ return (← prove src, levels)
  register tgt

/-! ### The `@[rdo_measurable]` attribute -/

/-- Prove with `rdo_measurable` that the program `declName` is measurable in its last argument,
for all values of the arguments before it. -/
def proveMeasurable (declName : Name) : MetaM Expr :=
  withProgram "rdo_measurable" declName fun args prog ↦ do
    let some last := args.back? |
      throwError "`@[rdo_measurable]` needs a program with a parameter, but \
        `{.ofConstName declName}` has none"
    unless (← last.fvarId!.getDecl).binderInfo.isExplicit do
      throwError "`@[rdo_measurable]` reads the last argument of `{.ofConstName declName}` as \
        its parameter, so this argument must be explicit"
    let goal ← mkAppM ``Measurable #[(← mkLambdaFVars #[last] prog).eta]
    mkLambdaFVars args.pop (← proveWith goal (← `(tactic| rdo_measurable)))

/-- `@[rdo_measurable]` on a program `prog` valued in `Measure` proves, with `rdo_measurable`, that
`prog` is measurable in its last argument, which must be explicit. It adds this lemma as
`measurable_prog` and registers it with `fun_prop`, so that the programs calling `prog` can use it:
```
@[rdo_measurable]
noncomputable def centred (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x

example : Measurable centred := measurable_centred
```
`@[rdo_measurable (attr := simp)]` also applies `simp` to `prog` and to `measurable_prog`.
-/
syntax (name := rdoMeasurableAttr) "rdo_measurable" optAttrArg : attr

initialize registerBuiltinAttribute {
  name := `rdoMeasurableAttr
  descr := "prove that this `rdo` program is measurable in its parameter, and register the lemma \
    with `fun_prop`"
  applicationTime := .afterCompilation
  add := fun src ref kind ↦ match ref with
    | `(attr| rdo_measurable $optAttr) => addProgramLemma "rdo_measurable" "measurable_"
      proveMeasurable (Mathlib.Meta.FunProp.addTheorem ·) src ref optAttr kind
    | _ => throwUnsupportedSyntax
}

end RDo.Tactic

end
