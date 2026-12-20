/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Comparing measures by their integrals

To prove `μ ≤ ν`, it suffices to compare the integrals of all nonnegative measurable functions
against the two measures.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α]

theorem le_iff_lintegral {μ ν : Measure α} :
    μ ≤ ν ↔ ∀ f : α → ℝ≥0∞, Measurable f → ∫⁻ a, f a ∂μ ≤ ∫⁻ a, f a ∂ν := by
  refine ⟨fun h _ _ ↦ lintegral_mono' h le_rfl, fun h ↦ le_iff.mpr fun s hs ↦ ?_⟩
  simpa [hs] using h (s.indicator 1) (measurable_const.indicator hs)

end MeasureTheory.Measure
