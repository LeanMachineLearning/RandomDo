/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Geometric

/-!
# Measurability of the geometric distribution in its parameter

The geometric distribution is a measurable function of its probability of success.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_geometricMeasure : Measurable geometricMeasure := by
  refine Measurable.ite (measurableSet_singleton 0).compl ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  exact .tsum fun n ↦ by fun_prop

end ProbabilityTheory
