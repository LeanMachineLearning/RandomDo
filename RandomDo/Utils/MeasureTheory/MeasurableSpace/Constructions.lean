/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Measurable space constructions

This file adds measurability of `Id.run` and `Fin.cons`, measurable singletons for `ULift`,
and joint measurability of function-valued maps when the second argument ranges over a countable
space with measurable singletons. It also provides `Measurable.congr` for replacing a measurable
function by a pointwise equal function. It registers `Measurable.ite` with `fun_prop`, and gives
`Measurable.dite_setOf`, a form of `Measurable.dite` that `fun_prop` can use.
-/

@[expose] public section

attribute [fun_prop] measurable_fun_sum measurable_down measurable_up Measurable.ite

/-- A function pointwise equal to a measurable function is measurable. -/
theorem Measurable.congr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} (hf : Measurable f) (h : ∀ a, f a = g a) : Measurable g :=
  funext h ▸ hf

variable {α : Type*} [MeasurableSpace α]

@[fun_prop]
theorem measurable_id_run : Measurable (fun x : α ↦ Id.run x) := measurable_id

instance ULift.instMeasurableSingletonClass [MeasurableSingletonClass α] :
    MeasurableSingletonClass (ULift α) where
  measurableSet_singleton x := by
    convert measurable_down (measurableSet_singleton x.down) using 1
    rw [← Set.image_singleton, Set.preimage_image_eq _ ULift.down_bijective.injective]

@[fun_prop]
lemma measurable_finCons {n : ℕ} :
    Measurable fun q : α × (Fin n → α) ↦ (Fin.cons q.1 q.2 : Fin (n + 1) → α) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

variable {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]

/-- A measurable function-valued map is jointly measurable when its second argument ranges over
a countable space with measurable singletons. -/
theorem Measurable.uncurry [Countable β] [MeasurableSingletonClass β]
    {f : α → β → γ} (hf : Measurable f) : Measurable (Function.uncurry f) :=
  measurable_from_prod_countable_left fun _ ↦ hf.eval

/-- A `dite` on a measurable predicate is measurable when each branch is measurable on the
subtype where it is taken. This is `Measurable.dite` for `s = {a | p a}`, in the form `fun_prop`
recognizes. -/
@[fun_prop]
theorem Measurable.dite_setOf {p : α → Prop} {_ : DecidablePred p}
    (hp : MeasurableSet {a | p a}) {f : (a : α) → p a → β}
    (hf : Measurable fun a : {a // p a} ↦ f a a.property) {g : (a : α) → ¬p a → β}
    (hg : Measurable fun a : {a // ¬p a} ↦ g a a.property) :
    Measurable fun a ↦ if h : p a then f a h else g a h :=
  Measurable.dite (s := {a | p a}) hf hg hp
