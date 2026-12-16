/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.DefEqTransformations
public meta import Mathlib.Tactic.FailIfNoProgress
public import RandomDo.WP.Measure.Subprob

/-!
# The `rdo_subprob` tactic

`rdo_subprob` proves a goal `prog Set.univ ≤ 1` for an `rdo` program in the `Measure` monad. It
states the goal as the triple `⦃ atMost 1 ⦄ prog ⦃ fun _ ↦ atMost 1 ⦄` and runs `vcgen` with the
specifications of `RandomDo.WP.Measure.Subprob`. It hands back the measurability of what follows
each draw and of the bodies of the loops.

## Implementation notes

`vcgen` leaves a goal `SubprobLeaf μ` for each draw `μ` that no specification takes apart, and the
mass of the body of each loop. `rdo_subprob` closes a draw by `prob_le_one` or by a hypothesis.
Otherwise, it unfolds the definition heading `μ`, such as `twoStep c` in `let x ← twoStep c`, and
runs again on the program it gets. It also runs again on the bodies of the loops.

The goals `SubprobLeaf μ` are told apart from the others so that `rdo_subprob` does not run `vcgen`
on them again: the specification of the draws would apply to the same program. As `SubprobLeaf` is
irreducible, `rdo_subprob` fails on them.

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

* `rdo_subprob [h₁, …, hₙ]` also uses the theorems and definitions `hᵢ`. `vcgen` uses the
  specifications `⦃ atMost 1 ⦄ prog ⦃ fun _ ↦ atMost 1 ⦄` among them before its own, and unfolds
  the definitions among them. The theorems `prog Set.univ ≤ 1` among them close the draws of
  `prog`. -/
syntax (name := rdoSubprob) "rdo_subprob" (" [" ident,* "]")? : tactic

/-- Unfold the definition heading the program `μ`. On the coercion `⇑κ x` of a kernel, or of
another structure, unfold `κ` and reduce `⇑κ` to the function it gives. Do not unfold any other
projection, such as `volume`, which would lead into the instances of Mathlib. -/
def unfoldProgram? (μ : Expr) : MetaM (Option Expr) := do
  let .const n _ := μ.getAppFn | return none
  if μ.isAppOfArity ``DFunLike.coe 6 then
    let some κ ← unfoldDefinition? μ.appFn!.appArg! | return none
    let f ← withReducibleAndInstances <| whnf (mkApp μ.appFn!.appFn! κ)
    -- When `κ` unfolds to another kernel, such as `Kernel.comap κ' g hg`, keep its coercion.
    let f := if f.getAppFn.isProj then mkApp μ.appFn!.appFn! κ else f
    return some (mkApp f μ.appArg!).headBeta
  if ← isProjectionFn n then return none
  unfoldDefinition? μ

/-- An auxiliary tactic of `rdo_subprob`: unfold the definition heading the program `μ` of a goal
`μ Set.univ ≤ 1`, with `unfoldProgram?`. -/
elab (name := rdoSubprobUnfold) "rdo_subprob_unfold" : tactic => liftMetaTactic1 fun g ↦ do
  let target ← instantiateMVars (← g.getType)
  let_expr LE.le _ _ lhs _ := target | throwError "not a goal `μ Set.univ ≤ 1`"
  let_expr DFunLike.coe _ _ _ _ μ _ := lhs | throwError "not a goal `μ Set.univ ≤ 1`"
  let some μ' ← unfoldProgram? μ | throwError "no definition heads{indentExpr μ}"
  return some (← g.replaceTargetDefEq (target.replace fun e ↦ if e == μ then μ' else none))

macro_rules
  | `(tactic| rdo_subprob) => `(tactic| rdo_subprob [])
  | `(tactic| rdo_subprob [$ids,*]) => do
    let star ← `(Parser.Tactic.SolveByElim.arg| *)
    let args := #[star] ++ (← ids.getElems.mapM fun h ↦ `(Parser.Tactic.SolveByElim.arg| $h:term))
    let specs ← ids.getElems.mapM fun h ↦ `(Parser.Tactic.simpLemma| $h:term)
    `(tactic| (intros; try beta_reduce); first
      | exact prob_le_one
      | solve_by_elim only [$args,*]
      | fail_if_no_progress (
          refine (Measure.apply_univ_le_one_iff_triple _).2 ?_
          open RDo.Subprob in set_option experimental.vcgen true in vcgen [$specs,*]
          all_goals try first
            | exact measurable_const
            | (unfold Measure.SubprobLeaf; first
                | exact prob_le_one
                | solve_by_elim only [$args,*]
                | (rdo_subprob_unfold; rdo_subprob [$ids,*]))
            | rdo_subprob [$ids,*]
          all_goals try unfold Measure.SubprobLeaf)
      | fail "`rdo_subprob` made no progress")

end RDo.Tactic

end
