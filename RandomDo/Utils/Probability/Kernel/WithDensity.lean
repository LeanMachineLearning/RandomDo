/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Probability.Kernel.WithDensity

/-!
# Kernels of finite measures are s-finite

A kernel whose measures are all finite is s-finite, even when their total masses are not
uniformly bounded. Such a kernel is the kernel of its normalized measures, which is finite, with
the total mass as density.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A kernel whose measures are all finite is s-finite, even without a uniform bound on their
masses. Compare `isSFiniteKernel_withDensity_of_isFiniteKernel`. -/
theorem isSFiniteKernel_of_isFiniteMeasure (κ : Kernel α β) [∀ a, IsFiniteMeasure (κ a)] :
    IsSFiniteKernel κ := by
  have hmass : Measurable fun a ↦ κ a Set.univ := κ.measurable_coe MeasurableSet.univ
  let η : Kernel α β := ⟨fun a ↦ (κ a Set.univ)⁻¹ • κ a, by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul]
    exact hmass.inv.mul (κ.measurable_coe hs)⟩
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, fun a ↦ by simp [η]⟩⟩
  have hκ : κ = withDensity η fun a _ ↦ κ a Set.univ := by
    ext a : 1
    rw [Kernel.withDensity_apply (f := fun a _ ↦ κ a Set.univ) _ (hmass.comp measurable_fst),
      withDensity_const]
    rcases eq_or_ne (κ a Set.univ) 0 with h | h
    · simp [Measure.measure_univ_eq_zero.mp h]
    · simp [η, smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _)]
  rw [hκ]
  exact isSFiniteKernel_withDensity_of_isFiniteKernel η fun a _ ↦ measure_ne_top _ _

end ProbabilityTheory.Kernel
