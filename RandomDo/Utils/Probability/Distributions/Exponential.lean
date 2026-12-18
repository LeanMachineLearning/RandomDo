/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import RandomDo.Utils.Probability.Distributions.Gamma

/-!
# Measurability and mass of the exponential distribution

The exponential distribution is a measurable function of its rate. It is a probability measure for
a positive rate, and zero otherwise.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_expMeasure : Measurable expMeasure := by
  unfold expMeasure
  fun_prop

@[simp] lemma expMeasure_of_nonpos {r : ℝ} (hr : r ≤ 0) : expMeasure r = 0 := by
  have : gammaPDF 1 r = 0 := by
    ext x
    simp only [gammaPDF, gammaPDFReal, Pi.zero_apply, ENNReal.ofReal_eq_zero]
    split_ifs
    · simpa using mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le
    · exact le_rfl
  rw [expMeasure, gammaMeasure, this, withDensity_zero]

instance (r : ℝ) : IsZeroOrProbabilityMeasure (expMeasure r) := by
  rcases lt_or_ge 0 r with hr | hr
  · have := isProbabilityMeasure_expMeasure hr
    infer_instance
  · rw [expMeasure_of_nonpos hr]
    infer_instance

end ProbabilityTheory
