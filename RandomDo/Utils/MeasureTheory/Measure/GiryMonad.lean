/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measurability of measure evaluation and countable sums, and mass of a bind

This file adds `fun_prop` rules for evaluating a measurable family of measures on a fixed
measurable set and for taking a countable sum of measures. It also bounds the mass of a bind.
-/

@[expose] public section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

@[fun_prop]
theorem Measurable.measure_apply {β : Type*} [MeasurableSpace β] {μ : β → Measure α}
    (hμ : Measurable μ) {s : Set α} (hs : MeasurableSet s) :
    Measurable (fun b ↦ μ b s) :=
  (Measure.measurable_coe hs).comp hμ

theorem MeasurableEmbedding.bind_map {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β} (hf : MeasurableEmbedding f) {μ : Measure α} {g : β → Measure γ} :
    (μ.map f).bind g = μ.bind (g ∘ f) := by
  by_cases hg : AEMeasurable g (μ.map f)
  · exact Measure.bind_map hf.measurable.aemeasurable hg
  obtain rfl | hμ := eq_or_ne μ 0
  · simp
  have hmap := (Measure.map_ne_zero_iff hf.measurable.aemeasurable).mpr hμ
  simp [Measure.bind, hg, hf.aemeasurable_map_iff.not.mp hg, hmap, hμ]

namespace MeasureTheory.Measure

@[fun_prop]
theorem measurable_sum {ι : Type*} [Countable ι] :
    Measurable (sum : (ι → Measure α) → Measure α) := by
  refine measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [Measure.sum_apply _ hs]
  fun_prop

theorem bind_add_right {β : Type*} [MeasurableSpace β] {μ : Measure α} {f g : α → Measure β}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    μ.bind (f + g) = μ.bind f + μ.bind g := by
  ext s hs
  rw [bind_apply hs (hf.add hg), add_apply, bind_apply hs hf, bind_apply hs hg]
  exact lintegral_add_left' ((measurable_coe hs).comp_aemeasurable hf) _

/-- Binding a measure of mass at most `1` with an almost everywhere measurable family of measures of
mass at most `1` gives a measure of mass at most `1`. Compare `isProbabilityMeasure_bind`. -/
theorem bind_apply_univ_le_one {β : Type*} [MeasurableSpace β] {μ : Measure α}
    {η : α → Measure β} (hμ : μ Set.univ ≤ 1) (hη : AEMeasurable η μ)
    (hsub : ∀ᵐ a ∂μ, η a Set.univ ≤ 1) : μ.bind η Set.univ ≤ 1 :=
  calc μ.bind η Set.univ = ∫⁻ a, η a Set.univ ∂μ := bind_apply .univ hη
    _ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono_ae hsub
    _ = μ Set.univ := lintegral_one
    _ ≤ 1 := hμ

end MeasureTheory.Measure
