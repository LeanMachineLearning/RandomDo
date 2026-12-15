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
on `s`. On a locally finite order, such as `ℕ` or `ℤ`, this applies to an interval `[a, b)`: it is
the law of a draw `uniformInterval a b` in a program read in `Measure`.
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

/-- If the interval is empty, the measure is zero, and so are both sides. -/
theorem lintegral_uniformOn_Ico {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Preorder Ω] [LocallyFiniteOrder Ω] (a b : Ω) (f : Ω → ℝ≥0∞) :
    ∫⁻ x, f x ∂uniformOn (Set.Ico a b) = (∑ x ∈ Finset.Ico a b, f x) / #(Finset.Ico a b) := by
  rw [← Finset.coe_Ico, lintegral_uniformOn_finset]

end ProbabilityTheory
