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
measurable structure, with `none` as the additional point. Its singletons are measurable when
those of `α` are. We also prove measurability of `some`, `isSome`, and `getD`, characterize
measurability of functions on options, and prove measurability of the case analysis `Break.runK`
that a `do` block performs after a loop.
-/

@[expose] public section

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

instance Option.instMeasurableSpace : MeasurableSpace (Option α) :=
  MeasurableSpace.map some inferInstance

@[simp] theorem measurableSet_option_iff {s : Set (Option α)} :
    MeasurableSet s ↔ MeasurableSet (some ⁻¹' s) := Iff.rfl

instance Option.instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Option α) where
  measurableSet_singleton
    | none => by simp [Set.preimage]
    | some a => by simp [Set.preimage]

theorem measurable_option_iff {β : Type*} [MeasurableSpace β] {f : Option α → β} :
    Measurable f ↔ Measurable (f ∘ some) := Iff.rfl

/-- A function on `Option` is measurable when its restriction to `some` is measurable. This is the
form of `measurable_option_iff` that `fun_prop` can use. -/
@[fun_prop]
theorem measurable_fun_option {β : Type*} [MeasurableSpace β] {f : Option α → β}
    (hf : Measurable fun a ↦ f (some a)) : Measurable f :=
  measurable_option_iff.2 hf

@[fun_prop]
lemma measurable_option_elim {β : Type*} [MeasurableSpace β] (b : β) {f : α → β}
    (hf : Measurable f) : Measurable fun o ↦ Option.elim o b f :=
  measurable_fun_option hf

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

/-- `Option α` is measurably equivalent to the disjoint union of `α` and a single point. -/
def MeasurableEquiv.optionEquivSumPUnit (α : Type*) [MeasurableSpace α] :
    Option α ≃ᵐ α ⊕ PUnit where
  toEquiv := Equiv.optionEquivSumPUnit α
  measurable_toFun := measurable_fun_option measurable_inl
  measurable_invFun := measurable_fun_sum measurable_some measurable_const

@[fun_prop]
theorem measurable_fun_option_prod {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : Option α × β → γ} (hnone : Measurable fun b ↦ f (none, b))
    (hsome : Measurable fun p : α × β ↦ f (some p.1, p.2)) : Measurable f := by
  let e := MeasurableEquiv.optionEquivSumPUnit α
  rw [← (e.symm.prodCongr (.refl β)).measurable_comp_iff,
    ← (MeasurableEquiv.sumProdDistrib α Unit β).symm.measurable_comp_iff]
  exact measurable_fun_sum hsome (hnone.comp measurable_snd)

/-- The case analysis `Break.runK` that an `rdo` block performs on the value returned early from a
loop is measurable as soon as both of its branches are. -/
@[fun_prop]
lemma Measurable.breakRunK {β δ : Type*} [MeasurableSpace β] [MeasurableSpace δ]
    {o : δ → Option α} (ho : Measurable o) {breakK : δ → β} {successK : δ → α → β}
    (h_break : Measurable breakK) (h_success : Measurable fun p : δ × α ↦ successK p.1 p.2) :
    Measurable fun d ↦ Break.runK (o d) (fun _ ↦ breakK d) (successK d) := by
  refine Measurable.comp (g := fun p : Option α × δ ↦
    Break.runK p.1 (fun _ ↦ breakK p.2) (successK p.2)) ?_ (ho.prodMk measurable_id)
  exact measurable_fun_option_prod h_break (h_success.comp measurable_swap)

end
