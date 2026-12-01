/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Monad.ForInInstances
public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.List
public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.Option

/-!
# Measurability results for vectors and options

Additional measurability results for vectors and options. The measurable spaces on finite
collections and options, and the measurability API for lists, are imported from `ForMathlib`.

## Main results

* `Vector.measurableEquivTuple`: vectors are measurably equivalent to finite tuples.
* `measurable_option_iff`: measurability of a function on options reduces to its `some` case.
-/

@[expose] public section

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

@[fun_prop]
lemma measurable_finCons {n : ℕ} :
    Measurable fun q : α × (Fin n → α) ↦ (Fin.cons q.1 q.2 : Fin (n + 1) → α) := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

/-- The σ-algebra of `Vector α n` is the one transported from `Fin n → α` along `v ↦ v[·]`. -/
lemma Vector.measurableSpace_eq_comap {n : ℕ} :
    (inferInstance : MeasurableSpace (Vector α n))
      = MeasurableSpace.comap (fun v (i : Fin n) ↦ v[i]) inferInstance := by
  have h : (Array.toList ∘ Vector.toArray : Vector α n → List α)
      = List.ofFn ∘ (fun v (i : Fin n) ↦ v[i]) := by
    funext v
    simp only [Function.comp_apply]
    rw [← Vector.ofFn_getElem (xs := v)]
    simp only [Vector.toArray_ofFn, Array.toList_ofFn]
    grind
  calc _
      = MeasurableSpace.comap (Array.toList ∘ Vector.toArray) inferInstance :=
        MeasurableSpace.comap_comp
    _ = MeasurableSpace.comap (List.ofFn ∘ fun v (i : Fin n) ↦ v[i])
          inferInstance := by rw [h]
    _ = MeasurableSpace.comap (fun v (i : Fin n) ↦ v[i])
          (MeasurableSpace.comap List.ofFn inferInstance) := MeasurableSpace.comap_comp.symm
    _ = _ := by rw [(measurableEmbedding_ofFn n).comap_eq]

/-- Vectors are equivalent to tuples of a given length. -/
def Vector.measurableEquivTuple {n : ℕ} : Vector α n ≃ᵐ (Fin n → α) where
  toFun v := fun i ↦ v[i]
  invFun := .ofFn
  left_inv := by grind
  right_inv := by grind
  measurable_toFun := Measurable.of_comap_le (ge_of_eq Vector.measurableSpace_eq_comap)
  measurable_invFun := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simp only [Fin.getElem_fin, Equiv.symm_mk, Equiv.coe_fn_mk]
    convert measurable_ofFn n hu
    ext
    simp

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
