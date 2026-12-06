/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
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
`prob_le_one` or with a hypothesis, and hands back the goals it cannot prove.

* `rdo_subprob (fuel := n)` looks through up to `n` definitions heading each program, `8` by
  default. -/
syntax (name := rdoSubprob) "rdo_subprob" optConfig : tactic

/-- `rdo_measurable` proves that an `rdo` program in the `Measure` monad depends measurably on its
parameter, that is, a goal `Measurable prog`.

It walks through the constructs of the program, proves the leaves with `fun_prop`, and looks
through the definitions it meets. It hands back the goals it cannot prove, such as the
measurability of the set where the condition of an `if` holds. It does not split a `match`, and
hands back the measurability of a `match` that `fun_prop` does not prove.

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
by the tactic `bind`, through a `for` loop by the lemmas `forIn`, and through an `if` or a `match`
by cases. The tactic `self` proves the property of a smaller program, and `measurable` the
measurability of what follows a draw. -/
def massRules (self measurable bind : TSyntax `tactic) (forIn : List Name) : MetaM (List Rule) := do
  let split ← `(tactic| split)
  return [
    { appliesTo := Rule.headIs ``MeasurableSpaceBind.mBind, step := bind,
      goals := [self, measurable, self] },
    { appliesTo := fun n ↦ return n == ``ite || n == ``dite || (← isMatcher n), step := split,
      rest := self },
    { appliesTo := Rule.headIs ``Break.runK, step := ← `(tactic| (unfold Break.runK; split)),
      rest := self }] ++
    (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn forIn [measurable, self])

/-- The spec of `rdo_subprob`, whose calls to the `rdo` tactics take the options `cfg`. -/
def subprobSpec (cfg : TSyntax ``Parser.Term.optConfig) : MetaM Spec := do
  return {
    name := "rdo_subprob"
    program? := fun e ↦ do
      let_expr LE.le _ _ lhs _ := e | return none
      let_expr DFunLike.coe F _ _ _ μ _ := lhs | return none
      return if F.isAppOf ``Measure then some μ else none
    rules := ← massRules (← `(tactic| rdo_subprob $cfg))
      (measurable := ← `(tactic| rdo_measurable $cfg))
      (bind := ← `(tactic|
        refine Measure.mBind_apply_univ_le_one ?_ (Measurable.aemeasurable ?_) ?_))
      (forIn := [``Measure.mForIn_list_apply_univ_le_one, ``Measure.mForIn_array_apply_univ_le_one,
        ``Measure.mForIn_vector_apply_univ_le_one, ``Measure.mForIn_loop_apply_univ_le_one])
    leaf := ← `(tactic| first | exact prob_le_one | solve_by_elim only [*]) }

/-- The spec of `rdo_measurable`, whose calls to the `rdo` tactics take the options `cfg`, and
whose leaves unfold the definitions `ids`. -/
def measurableSpec (cfg : TSyntax ``Parser.Term.optConfig) (ids : Array Ident) : MetaM Spec := do
  let self ← `(tactic| rdo_measurable $cfg [$ids,*])
  let finite ← `(tactic| (intros; first
    | exact measure_ne_top _ _
    | (refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_; rdo_subprob $cfg)))
  let setOf ← `(tactic| (apply Measurable.setOf; fun_prop))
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
      (← Rule.ofLemmas ``Break.runK [``Measurable.breakRunK] [self, self, self]) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn [``Measurable.forInList,
        ``Measurable.forInArray, ``Measurable.forInVector, ``Measurable.forInLoop]
        [self, self, finite]) ++
      (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn [``Measurable.forInList_comp,
        ``Measurable.forInArray_comp, ``Measurable.forInVector_comp] [self, self, self, finite])
    leaf := ← `(tactic|
      fun_prop (disch := first | $setOf:tactic | ($finite:tactic; done) | measurability) [$ids,*]) }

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
fails or leaves goals. -/
def proveWith (goal : Expr) (tac : TSyntax `tactic) : MetaM Expr := do
  let proof ← Term.TermElabM.run' <| Term.withoutErrToSorry do
    instantiateMVars (← Term.elabTermAndSynthesize (← `(by $tac:tactic)) goal)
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
