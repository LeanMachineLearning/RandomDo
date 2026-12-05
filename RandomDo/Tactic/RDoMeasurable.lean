/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.FunProp
public meta import Mathlib.Tactic.Measurability
public meta import Mathlib.Util.AddRelatedDecl
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.SubProbability

/-!
# The `rdo_measurable` and `rdo_subprob` tactics

`rdo_measurable` proves a goal `Measurable prog` for an `rdo` program in the `Measure` monad. It
runs `fun_prop` with the lemmas of `RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable`, and
looks through the definitions heading the program.

`rdo_subprob` proves a goal `prog Set.univ ≤ 1`. The two tactics call each other: `rdo_measurable`
needs the finiteness of the measures a program binds, and `rdo_subprob` the measurability of what
follows a draw.

The attribute `@[rdo_measurable]` adds the lemma `measurable_prog` for a program `prog`, and
registers it with `fun_prop`.
-/

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic MeasureTheory

namespace RDo.Tactic

/-! ### Looking through the definitions heading a program -/

/-- Look through the definition heading the program of a goal `Measurable f`, that is, the body of
`f`, as in `Measurable prog` or `Measurable fun c ↦ prog (c + 1)`, or of a goal `μ s ≤ 1` for a
measure `μ`, that is, `μ`. Projections such as `mBind`, and the constructs that `fun_prop` and
`rdo_subprob` handle themselves, such as `if` and `match`, are left alone: the tactic then reports
why it failed on them. -/
def unfoldProgram? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let prog ← match_expr target with
    | Measurable _ _ _ _ f => pure f
    | LE.le _ _ lhs _ => match_expr lhs with
      | DFunLike.coe F _ _ _ μ _ => if F.isAppOf ``Measure then pure μ else return none
      | _ => return none
    | _ => return none
  let some n ← lambdaTelescope prog fun _ body ↦ do
      let .const n _ := body.getAppFn | return none
      if ← isProjectionFn n then return none
      if n == ``ite || n == ``dite || n == ``_root_.cond || (← isMatcher n) then return none
      return if (← getConstInfo n).hasValue then some n else none
    | return none
  let target' ← deltaExpand target (· == n)
  if target' == target then return none
  return some (← g.replaceTargetDefEq target')

/-- Run `tac`. If it fails, look through the definition heading the program and try again, at most
`fuel` times. -/
def retryWithUnfolding (tac : TacticM Unit) : Nat → TacticM Unit
  | 0 => tac
  | fuel + 1 => do
    try tac
    catch e =>
      let some g ← unfoldProgram? (← getMainGoal) | throw e
      replaceMainGoal [g]
      retryWithUnfolding tac fuel

/-- The options of `rdo_measurable` and `rdo_subprob`. -/
structure RDoMeasurableConfig where
  /-- The number of definitions heading the program that the tactic looks through. -/
  fuel : Nat := 8

/-- Elaborate the options of `rdo_measurable` and `rdo_subprob`. -/
declare_config_elab elabRDoMeasurableConfig RDoMeasurableConfig

/-! ### Syntax

`rdo_measurable` and `rdo_subprob` call each other, so the syntax of both comes before their rules.
-/

/-- `rdo_measurable` proves that an `rdo` program in the `Measure` monad depends measurably on its
parameter, that is, a goal `Measurable prog`.

It runs `fun_prop`, with `rdo_measurable_disch` for the side goals, and looks through the
definitions heading the program when `fun_prop` does not know it.

* `rdo_measurable [f, g]` also unfolds the definitions `f` and `g` wherever they appear, as
  `fun_prop [f, g]` does.
* `rdo_measurable (fuel := n)` looks through up to `n` definitions heading the program, `8` by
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

/-- `rdo_measurable_disch` proves the side goals of `rdo_measurable`: such as the measurability of
the set where the condition of an `if` holds, or the finiteness of the measures that a program
binds. More ways to prove them can be added with `macro_rules`. -/
syntax (name := rdoMeasurableDisch) "rdo_measurable_disch" : tactic

/-- `rdo_subprob` proves that an `rdo` program in the `Measure` monad has mass at most `1`, that
is, a goal `prog Set.univ ≤ 1`, without asking its loops to terminate. It closes the draws with
`prob_le_one` or with a hypothesis.

* `rdo_subprob (fuel := n)` looks through up to `n` definitions heading the program, `8` by
  default. -/
syntax (name := rdoSubprob) "rdo_subprob" optConfig : tactic

/-- One step of `rdo_subprob`, on the construct heading the program. More constructs can be added
with `macro_rules`. -/
syntax (name := rdoSubprobStep) "rdo_subprob_step" : tactic

/-! ### `rdo_measurable` -/

elab_rules : tactic
  | `(tactic| rdo_measurable $cfg:optConfig $[[$ids?,*]]?) => do
    let cfg ← elabRDoMeasurableConfig cfg
    let ids := ids?.map (·.getElems) |>.getD #[]
    let tac ← `(tactic| fun_prop (disch := rdo_measurable_disch) [$ids,*])
    retryWithUnfolding (evalTactic tac) cfg.fuel

macro_rules
  | `(tactic| rdo_measurable_disch) => `(tactic| first
    | (apply Measurable.setOf; fun_prop)
    | (intros; (try dsimp only); first
      | exact measure_ne_top _ _
      | (refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_; rdo_subprob))
    | measurability)

/-! ### `rdo_subprob` -/

macro_rules
  | `(tactic| rdo_subprob_step) => `(tactic| first
    | exact prob_le_one
    | solve_by_elim only [*]
    | ((first
        | refine Measure.mForIn_list_apply_univ_le_one ?_ ?_
        | refine Measure.mForIn_array_apply_univ_le_one ?_ ?_
        | refine Measure.mForIn_vector_apply_univ_le_one ?_ ?_) <;>
        [(intros; rdo_measurable); rdo_subprob])
    | (refine Measure.mForIn_loop_apply_univ_le_one ?_ ?_ <;> [rdo_measurable; rdo_subprob])
    | (refine Measure.mBind_apply_univ_le_one ?_ (Measurable.aemeasurable ?_) ?_ <;>
        [rdo_subprob; rdo_measurable; rdo_subprob])
    | (split <;> rdo_subprob)
    | fail "`rdo_subprob` cannot prove that this program has mass at most `1`")

elab_rules : tactic
  | `(tactic| rdo_subprob $cfg:optConfig) => do
    let cfg ← elabRDoMeasurableConfig cfg
    evalTactic (← `(tactic| intros))
    let tac ← `(tactic| ((try dsimp only); rdo_subprob_step))
    retryWithUnfolding (evalTactic tac) cfg.fuel

/-! ### The `@[rdo_measurable]` attribute -/

/-- Prove with `rdo_measurable` that the program `declName` is measurable in its last argument,
for all values of the arguments before it. Fail, rather than give a proof with `sorry`, when
`rdo_measurable` fails. -/
def proveMeasurable (declName : Name) : MetaM Expr := do
  let info ← getConstInfo declName
  forallTelescope info.type fun args body ↦ do
    unless body.isAppOfArity ``MeasureTheory.Measure 2 do
      throwError "`@[rdo_measurable]` applies to a program valued in `Measure`, but \
        {.ofConstName declName} is valued in{indentExpr body}"
    let some last := args.back? |
      throwError "`@[rdo_measurable]` needs a program with a parameter, but \
        {.ofConstName declName} has none"
    unless (← last.fvarId!.getDecl).binderInfo.isExplicit do
      throwError "`@[rdo_measurable]` reads the last argument of {.ofConstName declName} as its \
        parameter, so this argument must be explicit"
    let prog := mkAppN (mkConst declName (info.levelParams.map .param)) args
    let goal ← mkAppM ``Measurable #[(← mkLambdaFVars #[last] prog).eta]
    let proof ← Term.TermElabM.run' <| Term.withoutErrToSorry do
      instantiateMVars (← Term.elabTermAndSynthesize (← `(by rdo_measurable)) goal)
    if proof.hasSyntheticSorry then throwAbortCommand
    mkLambdaFVars args.pop proof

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
    | `(attr| rdo_measurable $optAttr) => MetaM.run' do
      unless kind == AttributeKind.global do
        throwError "`rdo_measurable` must be a global attribute"
      let tgt := src.appendBefore "measurable_"
      addRelatedDecl src tgt ref optAttr fun _ levels ↦ return (← proveMeasurable src, levels)
      Mathlib.Meta.FunProp.addTheorem tgt
    | _ => throwUnsupportedSyntax
}

end RDo.Tactic

end
