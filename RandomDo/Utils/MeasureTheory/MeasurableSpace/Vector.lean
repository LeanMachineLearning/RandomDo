/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDo.Utils.MeasureTheory.MeasurableSpace.List

/-!
# Measurable equivalence between vectors and tuples

The measurable space on `Vector α n`, inherited through `toArray`, agrees with the one
transported from `Fin n → α`. The equivalence is `Vector.measurableEquivTuple`.
-/

@[expose] public section

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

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

end
