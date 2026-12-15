/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

import Lean.Elab.Tactic.VCGen
import RandomDo.RDo.Loop
import RandomDo.Polymorphic.Distributions.Measure
import RandomDo.Tactic.RDoMeasurable
import RandomDo.Utils.MeasureTheory.Measure.Prod
import RandomDo.Utils.Probability.UniformOn
import RandomDo.WP.Measure.WP

/-!
# Expectations under the distributions

With the specifications of `RandomDo.Polymorphic.Distributions.Measure`, `vcgen` replaces each draw
by its measure in Mathlib. These tests check that the lemmas on these measures compute the integrals
that `vcgen` leaves, also when a branch or an invariant follows the draw.
-/

set_option linter.privateModule false
set_option experimental.vcgen true

open MeasureTheory Measure ProbabilityTheory Distributions Std.WP
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal Lean.Order

namespace Test.DistributionSpecs

private noncomputable def die : Measure ℕ := rdo
  let i ← uniformInterval (m := Measure) 1 7
  return i

-- This checks that `vcgen` leaves the integral of a uniform draw against `uniformOn`, which
-- `lintegral_uniformOn_Ico` computes.
example : ⦃ exactly (1 / 6) ⦄ die ⦃ fun i ↦ exactly (if i = 3 then 1 else 0) ⦄ := by
  unfold die
  vcgen
  simp [lintegral_uniformOn_Ico]

private noncomputable def walk (p : ℝ) (T : ℕ) : Measure ℕ := rdo
  let mut steps := 0
  for _ in List.range T rdo
    let up ← bernoulli p
    if up then
      steps := steps + 1
  return steps

-- This checks that the branch after a draw is computed under its integral, by `wp_ite`.
example {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (T : ℕ) :
    ⦃ exactly (T * ENNReal.ofReal p) ⦄ walk p T ⦃ fun k : ℕ ↦ exactly k ⦄ := by
  unfold walk
  vcgen invariants
  · fun _ rest steps ↦ exactly (steps + rest.length * ENNReal.ofReal p)
  case vc1 => simp
  case vc2 => simp
  case vc6 _ _ rest _ steps =>
    have hp : ENNReal.ofReal p + ENNReal.ofReal (1 - p) = 1 := by
      rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
    suffices h : (steps + (rest.length + 1) * ENNReal.ofReal p : ℝ≥0∞) =
        ENNReal.ofReal p * (steps + 1 + rest.length * ENNReal.ofReal p) +
          ENNReal.ofReal (1 - p) * (steps + rest.length * ENNReal.ofReal p) by
      simpa (disch := fun_prop (maxTransitionDepth := 2)) [binderNameHint,
        lintegral_bernoulliMeasure, Set.projIcc_of_mem _ ⟨h0, h1⟩] using h
    calc _ = (ENNReal.ofReal p + ENNReal.ofReal (1 - p)) *
          (steps + rest.length * ENNReal.ofReal p) + ENNReal.ofReal p := by rw [hp]; ring
      _ = _ := by ring
  all_goals first
    | fun_prop (maxTransitionDepth := 2)
    | rdo_measurable

-- This checks that the conjunction of a condition and a bound, as in an invariant, is measurable.
example : Measurable fun s : ℕ × ℝ≥0∞ ↦ Lean.Order.meet ⌜s.1 ≠ 0⌝ (atMost s.2) := by
  rdo_measurable

-- The probability of an event, on `ℤ`.
example : (uniformOn (Set.Ico (-1) 2) : Measure ℤ) {0} = 1 / 3 := by
  rw [← lintegral_indicator_one (measurableSet_singleton 0), lintegral_uniformOn_Ico]
  simp [Set.indicator_apply]

-- Two independent draws in a program are a draw from the product measure.
example (μ ν : Measure ℝ) [SFinite ν] : (rdo
    let x ← μ
    let y ← ν
    return x + y : Measure ℝ) = (μ.prod ν).bind fun z ↦ dirac (z.1 + z.2) := by
  dsimp only [mBind, mPure]
  rw [bind_bind_eq_prod_bind _ _ (by fun_prop)]

end Test.DistributionSpecs
