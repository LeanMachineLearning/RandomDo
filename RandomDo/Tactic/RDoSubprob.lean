/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.DefEqTransformations
public meta import Mathlib.Tactic.FailIfNoProgress
public meta import RandomDo.Tactic.Core
public import RandomDo.WP.Measure.Subprob

/-!
# The `rdo_subprob` tactic

`rdo_subprob` proves a goal `prog Set.univ ≤ 1` for an `rdo` program in the `Measure` monad. It
states the goal as the triple `⦃ atMost 1 ⦄ prog ⦃ fun _ ↦ atMost 1 ⦄`, and runs `vcgen` with the
specifications of `RandomDo.WP.Measure.Subprob`. It then proves in the same way the mass of the
draws and of the bodies of the loops that `vcgen` hands back, and hands back the measurability of
what follows each draw and of the bodies of the loops.

`vcgen` does not unfold the definitions of the programs. A program defined elsewhere, such as
`twoStep c` in `let x ← twoStep c`, is a draw to `vcgen`: `rdo_subprob` unfolds it, then proves its
mass.

## Implementation notes

The tactic is a macro, with three auxiliary tactics. On a goal `μ Set.univ ≤ 1`, `rdo_subprob`

1. closes it by `prob_le_one` or by a hypothesis;
2. otherwise, states it as a triple and runs `vcgen` (`rdo_subprob_vcgen`);
3. runs on each goal left by `vcgen` either `rdo_subprob`, or `rdo_subprob_leaf` on the goals
   `SubprobLeaf μ` left by the specification of the draws, and closes the measurability of the
   constant postconditions.

`rdo_subprob_leaf` closes `SubprobLeaf μ` by `prob_le_one` or by a hypothesis. Otherwise, it
unfolds the definitions heading `μ` (`rdo_subprob_unfold`), trying again after each of them, until
a construct of `rdo` heads `μ`, and then runs `rdo_subprob`. It never runs `vcgen` on a program
already headed by a construct of `rdo`: the specification of the draws applies to such a program
only when no other specification takes it apart, as a loop over a container without an instance of
`MeasureTheory.Internal.PureMeasurableSpaceForIn`, and would apply again to the same program. Each
call of `rdo_subprob` thus runs on a smaller program, or on a program with a definition unfolded,
and the tactic terminates.

The specifications of `RandomDo.WP.Measure.Subprob` are registered with `vcgen` in the scope
`RDo.Subprob`, which `rdo_subprob` opens around `vcgen`. Global, they would replace
`MeasureTheory.Measure.spec` and the specifications of the loops with an invariant in every call
to `vcgen` on a measure. The specification of a draw has priority `1`, above
`MeasureTheory.Measure.spec` and below every other specification. Those of the loops, annotated or
not, and of the assertions have priority `1100`, above the specifications of `vcgen`: these ask for
an invariant, or use the annotations, which do not bear on the mass.
-/

public section

scoped[RDo.Subprob] attribute [spec 1] MeasureTheory.Measure.subprob_spec
scoped[RDo.Subprob] attribute [spec 1100] MeasureTheory.Measure.mForIn_subprob_spec
  MeasureTheory.Measure.mForIn'_subprob_spec MeasureTheory.Measure.mForIn_loop_subprob_spec
  MeasureTheory.Measure.mForInPureWithInvariant_subprob_spec
  MeasureTheory.Measure.mForInPureWithInvariant'_subprob_spec
  MeasureTheory.Measure.mForInLoopWithInvariant_subprob_spec
  MeasureTheory.Measure.mForInLoopWithVariant_subprob_spec
  MeasureTheory.Measure.mForInLoopWithInvariantAndVariant_subprob_spec
  MeasureTheory.Measure.assertGadget_subprob_spec

end

public meta section

open Lean Meta Elab Tactic MeasureTheory

namespace RDo.Tactic

/-- `rdo_subprob` proves that an `rdo` program in the `Measure` monad has mass at most `1`, that
is, a goal `prog Set.univ ≤ 1`, without asking its loops to terminate. It closes the draws with
`prob_le_one` or with a hypothesis, unfolds the programs defined elsewhere, and hands back the goals
it cannot prove, as the measurability of what follows each draw.

It proves the `for` loops over lists, arrays and vectors, and the `while` and `repeat` loops,
annotated or not.

* `rdo_subprob (fuel := n)` looks through up to `n` definitions heading each program, `8` by
  default. -/
syntax (name := rdoSubprob) "rdo_subprob" optConfig : tactic

/-- An auxiliary tactic of `rdo_subprob`: state a goal `μ Set.univ ≤ 1` as a triple, run `vcgen`
on it, and run `rdo_subprob` on the goals left. -/
syntax (name := rdoSubprobVCGen) "rdo_subprob_vcgen" optConfig : tactic

/-- An auxiliary tactic of `rdo_subprob`: prove a goal `SubprobLeaf μ` left by the specification of
the draws, without running `vcgen` on `μ` when a construct of `rdo` heads it. -/
syntax (name := rdoSubprobLeaf) "rdo_subprob_leaf" optConfig : tactic

/-- An auxiliary tactic of `rdo_subprob`: look through the definitions heading the program `μ` of
a goal `μ Set.univ ≤ 1` until a construct of `rdo` heads it, or until the goal is closed by
`prob_le_one` or by a hypothesis. It fails when a construct of `rdo` already heads `μ`, or when
neither happens once the definitions are unfolded. -/
syntax (name := rdoSubprobUnfold) "rdo_subprob_unfold" optConfig : tactic

macro_rules
  | `(tactic| rdo_subprob $cfg) => `(tactic| (intros; try beta_reduce); first
    | exact prob_le_one
    | solve_by_elim only [*]
    | fail_if_no_progress rdo_subprob_vcgen $cfg
    | fail "`rdo_subprob` made no progress")

macro_rules
  | `(tactic| rdo_subprob_vcgen $cfg) => `(tactic| (
      refine (Measure.apply_univ_le_one_iff_triple _).2 ?_
      open RDo.Subprob in set_option experimental.vcgen true in vcgen
      all_goals try first
        | exact measurable_const
        | rdo_subprob_leaf $cfg
        | rdo_subprob $cfg
      all_goals try unfold Measure.SubprobLeaf))

macro_rules
  | `(tactic| rdo_subprob_leaf $cfg) => `(tactic| (unfold Measure.SubprobLeaf; first
    | exact prob_le_one
    | solve_by_elim only [*]
    | (rdo_subprob_unfold $cfg; all_goals rdo_subprob $cfg)))

/-- The program `μ` of a goal `μ Set.univ ≤ 1`. -/
def subprobProgram? (e : Expr) : MetaM (Option Expr) := do
  let_expr LE.le _ _ lhs _ := e | return none
  let_expr DFunLike.coe F _ _ _ μ _ := lhs | return none
  return if F.isAppOf ``Measure then some μ else none

/-- Whether `vcgen` takes apart the programs headed by the constant `n`, with the specifications of
`rdo_subprob`. -/
def isSubprobConstruct (n : Name) : MetaM Bool :=
  return n == ``MeasurableSpaceBind.mBind || n == ``MeasurableSpacePure.mPure ||
    n == ``MeasurableSpaceFunctor.mMap || n == ``ite || n == ``dite || n == ``Break.runK ||
    n == ``MeasurableSpaceForIn.mForIn || n == ``MeasurableSpaceForIn'.mForIn' ||
    (← isMatcher n)

/-- The program of the goal `g`, a goal `μ Set.univ ≤ 1`. -/
def subprobProgramOf? (g : MVarId) : MetaM (Option Expr) := g.withContext do
  subprobProgram? (← instantiateMVars (← g.getType)).cleanupAnnotations

/-- Whether a construct of `rdo` heads the program of the goal `g`. -/
def subprobConstructHeads (g : MVarId) : MetaM Bool := do
  let some μ ← subprobProgramOf? g | return false
  let some n ← g.withContext (headOf? μ) | return false
  isSubprobConstruct n

elab_rules : tactic
  | `(tactic| rdo_subprob_unfold $cfg) => do
    let fuel := (← elabRDoConfig cfg).fuel
    let leaf : Step ← `(tactic| first | exact prob_le_one | solve_by_elim only [*])
    let mut g ← getMainGoal
    if ← subprobConstructHeads g then
      throwError "a construct of `rdo` heads the program"
    for _ in [:fuel] do
      let some μ ← subprobProgramOf? g | break
      let some g' ← unfoldHead? isSubprobConstruct g μ | break
      let some g'' ← dsimpOnly g' | replaceMainGoal []; return
      g := g''
      if ← subprobConstructHeads g then
        replaceMainGoal [g]
        return
      if let some gs ← leaf.run? g then
        replaceMainGoal gs
        return
    throwError "the mass of the program is not proved to be at most `1`, and no construct of \
      `rdo` heads it once its definitions are unfolded"

end RDo.Tactic

end
