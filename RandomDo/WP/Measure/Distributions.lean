/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import RandomDo.Polymorphic.Distributions.Measure.Gaussian
public import RandomDo.Polymorphic.Distributions.Measure.UniformInterval
public import RandomDo.WP.Measure.WP

/-!
# Verifying random draws

Use `vcgen [Spec.uniformInterval_real]` to verify the rest of a program assuming the draw
lies strictly between the endpoints. By default, `vcgen` integrates over the interval.
-/

@[expose] public section

open MeasureTheory Distributions ProbabilityTheory Std.WP
open scoped Lean.Order

-- For the constant payoff one, the integral specification gives `1 = μ Set.univ`.
-- Distribution lemmas simplify `μ Set.univ = 1`.
theorem MeasureTheory.Measure.one_eq_apply_univ {α : Type*} [MeasurableSpace α]
    (μ : Measure α) : 1 = μ Set.univ ↔ μ Set.univ = 1 := eq_comm

namespace MeasureTheory.WP

attribute [scoped vcgen_simp] lintegral_one Measure.one_eq_apply_univ
  HasGaussian.gaussian_apply_univ_eq_one

/-- A uniform real draw from `[a, b)` hits the left endpoint with probability zero.
It therefore suffices to verify the postcondition for every `x` with `a < x < b`. -/
theorem Spec.uniformInterval_real (a b : ℝ) {p : ExpectationBounds}
    {Q : ℝ → ExpectationBounds} {E : EStack⟨⟩}
    (hQ : ∀ x, a < x ∧ x < b → p ⊑ Q x) (hab : a < b) :
    ⦃ p ⦄ uniformInterval (m := Measure) a b ⦃ Q; E ⦄ := by
  apply Measure.triple_of_ae
    (HasUniformInterval.isProbabilityMeasure_uniformInterval_real hab).measure_univ
  filter_upwards [ae_cond_mem measurableSet_Ico, cond_absolutelyContinuous.ae_le (volume.ae_ne a)]
    with x hx ha
  exact hQ x ⟨lt_of_le_of_ne hx.1 ha.symm, hx.2⟩

end MeasureTheory.WP
