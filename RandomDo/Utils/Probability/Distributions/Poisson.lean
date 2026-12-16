/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Measurability of the Poisson distribution in its parameter

The Poisson distribution is a measurable function of its rate.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_poissonMeasure : Measurable poissonMeasure := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [poissonMeasure, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  exact .tsum fun n ↦ by fun_prop

end ProbabilityTheory
