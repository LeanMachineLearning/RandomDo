/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Measurability of a bind along an s-finite kernel

Binding the measures of an s-finite kernel `κ` with a family `η` that depends measurably on both
the parameter and the bound variable gives a measurable family of measures.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {γ α β : Type*} [MeasurableSpace γ] [MeasurableSpace α] [MeasurableSpace β]

/-- This is `Measurable.measurable_bind_left` with the measure replaced by an s-finite kernel. -/
lemma measurable_bind (κ : Kernel γ α) [IsSFiniteKernel κ] {η : γ → α → Measure β}
    (hη : Measurable η.uncurry) :
    Measurable fun c ↦ (κ c).bind (η c) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [Measure.bind_apply hs hη.of_uncurry_left.aemeasurable]
  exact Measurable.lintegral_kernel_prod_right (κ := κ) ((Measure.measurable_coe hs).comp hη)

end ProbabilityTheory.Kernel
