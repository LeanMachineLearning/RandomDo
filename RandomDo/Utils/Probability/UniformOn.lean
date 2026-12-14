/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.UniformOn

/-!
# Integration against the uniform distribution on a finite set

The integral of a function against `uniformOn s`, for a finite set `s`, is the mean of its values
on `s`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Finset

namespace ProbabilityTheory

theorem lintegral_uniformOn_finset {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Finset Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ x, f x ∂uniformOn (s : Set Ω) = (∑ x ∈ s, f x) / #s := by
  rw [uniformOn, cond, lintegral_smul_measure, lintegral_finset, Measure.count_apply_finset,
    ENNReal.div_eq_inv_mul]
  simp

end ProbabilityTheory
