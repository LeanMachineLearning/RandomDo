/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Binding a product measure

Two independent draws are a draw from the product measure. This is Tonelli's theorem for
`Measure.bind`, and it complements `MeasureTheory.Measure.bind_comm`.
-/

@[expose] public section

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Binding a product measure is binding its two factors one after the other. Compare
`lintegral_prod`. -/
theorem prod_bind (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α × β → Measure γ}
    (hf : Measurable f) : (μ.prod ν).bind f = μ.bind fun x ↦ ν.bind fun y ↦ f (x, y) := by
  ext s hs
  have hfs : Measurable fun z ↦ f z s := (measurable_coe hs).comp hf
  have hf' (x : α) : Measurable fun y ↦ f (x, y) := hf.comp measurable_prodMk_left
  have hbind : Measurable fun x ↦ ν.bind fun y ↦ f (x, y) := Measurable.measurable_bind_left hf
  rw [bind_apply hs hf.aemeasurable, lintegral_prod _ hfs.aemeasurable,
    bind_apply hs hbind.aemeasurable]
  simp_rw [bind_apply hs (hf' _).aemeasurable]

/-- The reverse of `prod_bind`, for a function in curried form. It rewrites two independent draws of
a program as one draw from the product measure. Compare `lintegral_lintegral`. -/
theorem bind_bind_eq_prod_bind (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α → β → Measure γ}
    (hf : Measurable fun z : α × β ↦ f z.1 z.2) :
    (μ.bind fun x ↦ ν.bind fun y ↦ f x y) = (μ.prod ν).bind fun z ↦ f z.1 z.2 :=
  (prod_bind μ ν hf).symm

end MeasureTheory.Measure
