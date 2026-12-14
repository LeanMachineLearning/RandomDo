/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, Rémy Degenne
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Measurability and integrals of the Bernoulli distribution

A Bernoulli distribution whose two outcomes and probability depend measurably on a parameter is a
measurable family of measures. The integral of a function against a Bernoulli distribution is the
mean of its values at the two outcomes.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

variable {γ α : Type*} [MeasurableSpace γ] [MeasurableSpace α]

@[fun_prop]
lemma Measurable.bernoulliMeasure {x y : γ → α} {p : γ → unitInterval} (hx : Measurable x)
    (hy : Measurable y) (hp : Measurable p) :
    Measurable fun c ↦ bernoulliMeasure (x c) (y c) (p c) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [bernoulliMeasure_def, add_apply, smul_apply, Measure.dirac_apply' _ hs,
    ENNReal.smul_def, smul_eq_mul]
  fun_prop

/-- Compare `integral_bernoulliMeasure`, for functions valued in a Banach space. -/
lemma ProbabilityTheory.lintegral_bernoulliMeasure [MeasurableSingletonClass α] (x y : α) (p : I)
    (f : α → ℝ≥0∞) :
    ∫⁻ z, f z ∂Ber(x, y, p) = ENNReal.ofReal p * f x + ENNReal.ofReal (1 - p) * f y := by
  have h (q : I) : ((unitInterval.toNNReal q : NNReal) : ℝ≥0∞) = ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  simp [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure, ENNReal.smul_def, h]
