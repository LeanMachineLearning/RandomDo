/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka

Adapted from the measurable space on sums in
Mathlib/MeasureTheory/MeasurableSpace/Constructions.lean.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# The measurable space on `Except`

We equip `Except ε α` with the same measurable space as the disjoint union `ε ⊕ α`.
A function on `Except ε α` is measurable if it is measurable on errors and on successes.
-/

@[expose] public section

variable {ε ε' α β : Type*} [mε : MeasurableSpace ε] [mα : MeasurableSpace α]
  [MeasurableSpace ε'] [MeasurableSpace β]

instance Except.instMeasurableSpace : MeasurableSpace (Except ε α) :=
  mε.map Except.error ⊓ mα.map Except.ok

@[fun_prop] theorem measurable_except_error : Measurable (@Except.error ε α) :=
  Measurable.of_le_map inf_le_left

@[fun_prop] theorem measurable_except_ok : Measurable (@Except.ok ε α) :=
  Measurable.of_le_map inf_le_right

theorem measurableSet_except_iff {s : Set (Except ε α)} :
    MeasurableSet s ↔ MeasurableSet (Except.error ⁻¹' s) ∧ MeasurableSet (Except.ok ⁻¹' s) :=
  Iff.rfl

instance Except.instMeasurableSingletonClass [MeasurableSingletonClass ε]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (Except ε α) where
  measurableSet_singleton
    | .error e => by simp [measurableSet_except_iff, Set.preimage]
    | .ok a => by simp [measurableSet_except_iff, Set.preimage]

@[fun_prop] theorem measurable_fun_except {f : Except ε α → β}
    (he : Measurable fun e ↦ f (.error e)) (ha : Measurable fun a ↦ f (.ok a)) :
    Measurable f :=
  fun _ hs ↦ ⟨he hs, ha hs⟩

@[fun_prop] theorem measurable_except_toBool : Measurable (Except.toBool : Except ε α → Bool) :=
  measurable_fun_except measurable_const measurable_const

@[fun_prop] theorem measurable_fun_subtype_except {P : Except ε α → Prop} {f : Subtype P → β}
    (he : Measurable fun e : { e // P (.error e) } ↦ f ⟨.error e, e.property⟩)
    (ha : Measurable fun a : { a // P (.ok a) } ↦ f ⟨.ok a, a.property⟩) :
    Measurable f := by
  intro s hs
  obtain ⟨u, hu, heu⟩ := he hs
  obtain ⟨v, hv, hav⟩ := ha hs
  refine ⟨{x | match x with | .error e => e ∈ u | .ok a => a ∈ v}, ⟨hu, hv⟩, ?_⟩
  ext ⟨e | a, h⟩
  · exact Set.ext_iff.mp heu ⟨e, h⟩
  · exact Set.ext_iff.mp hav ⟨a, h⟩

@[fun_prop] theorem Measurable.exceptMap {f : α → β} (hf : Measurable f) :
    Measurable (Except.map (ε := ε) f) :=
  measurable_fun_except measurable_except_error (measurable_except_ok.comp hf)

@[fun_prop] theorem Measurable.exceptMapError {f : ε → ε'} (hf : Measurable f) :
    Measurable (Except.mapError (α := α) f) :=
  measurable_fun_except (measurable_except_error.comp hf) measurable_except_ok
