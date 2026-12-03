/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# The measurable space on `Option`

Equip `Option α` with the largest σ-algebra making `some` measurable. This is the disjoint-union
measurable structure, with `none` as the additional point. We also prove measurability of
`some`, `isSome`, and `getD`, and characterize measurability of functions on options.
-/

@[expose] public section

namespace Option

variable {α : Type*} [MeasurableSpace α]

instance instMeasurableSpace : MeasurableSpace (Option α) :=
  MeasurableSpace.map some inferInstance

@[simp] theorem measurableSet_iff {s : Set (Option α)} :
    MeasurableSet s ↔ MeasurableSet (some ⁻¹' s) := Iff.rfl

@[fun_prop] theorem measurable_some : Measurable (some : α → Option α) := fun _ hs => hs

/-- A function on `Option` is measurable when its restriction to `some` is measurable. -/
@[fun_prop] theorem measurable_fun {β : Type*} [MeasurableSpace β] {f : Option α → β}
    (hf : Measurable (fun a => f (some a))) : Measurable f :=
  fun _ hs => hf hs

end Option

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

theorem measurableSet_option_iff {s : Set (Option α)} :
    MeasurableSet s ↔ MeasurableSet (some ⁻¹' s) := Iff.rfl

theorem measurable_option_iff {Y : Type*} [MeasurableSpace Y] {f : Option α → Y} :
    Measurable f ↔ Measurable (f ∘ some) := Iff.rfl

@[fun_prop]
lemma measurable_some : Measurable (some : α → Option α) := fun _ hs ↦ hs

lemma measurableEmbedding_some : MeasurableEmbedding (some : α → Option α) where
  injective := Option.some_injective α
  measurable := measurable_some
  measurableSet_image' {t} ht := by
    rw [measurableSet_option_iff, preimage_image_eq _ (Option.some_injective α)]
    exact ht

@[fun_prop]
lemma measurable_isSome : Measurable (Option.isSome : Option α → Bool) :=
  measurable_option_iff.2 measurable_const

@[fun_prop]
lemma measurable_getD (a : α) : Measurable (fun o : Option α ↦ o.getD a) :=
  measurable_option_iff.2 measurable_id

end
