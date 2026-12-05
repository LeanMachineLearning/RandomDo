/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic

/-!
# `rdo` programs of mass at most one

This file proves that the constructs of `rdo` in the `Measure` monad keep the mass of a measure at
most `1`, a bound that, unlike finiteness, passes through a bind. `Measure.bind` has an arbitrary
mass when its continuation is not measurable, so the lemmas ask for the measurability of what
follows a draw. These results are the rules of `rdo_subprob`.

## Main results
* `MeasureTheory.Measure.mBind_apply_univ_le_one`: Binding a measure of mass at most `1` with a
  measurable family of measures of mass at most `1` gives a measure of mass at most `1`.
* `MeasureTheory.Measure.mForIn_list_apply_univ_le_one`: A `for` loop over a list whose body is
  measurable in the state and of mass at most `1` has mass at most `1`.
* `MeasureTheory.Measure.mForIn_loop_apply_univ_le_one`: A `while` or `repeat` loop whose body is
  measurable in the state and of mass at most `1` has mass at most `1`.
-/

@[expose] public section

namespace MeasureTheory.Measure

open Set

universe u

/-- Binding a measure of mass at most `1` with a measurable family of measures of mass at most `1`
gives a measure of mass at most `1`. -/
theorem mBind_apply_univ_le_one {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {η : α → Measure β} (hμ : μ univ ≤ 1) (hη : AEMeasurable η μ)
    (hsub : ∀ a, η a univ ≤ 1) : (μ >>=ₘ η) univ ≤ 1 :=
  bind_apply_univ_le_one hμ hη (.of_forall hsub)

variable {ι : Type*} {σ : Type u} [MeasurableSpace σ] {b : σ}

section ForIn

variable {f : ι → σ → Measure (ForInStep σ)}

/-- A `for` loop over a list whose body is measurable in the state and of mass at most `1` has mass
at most `1`. -/
theorem mForIn_list_apply_univ_le_one {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 := by
  induction xs generalizing b with
  | nil =>
    rw [List.mForIn_nil]
    exact prob_le_one
  | cons a as ih =>
    have hf' a (ha : a ∈ as) := hf a (List.mem_cons_of_mem _ ha)
    have hsub' a (ha : a ∈ as) := hsub a (List.mem_cons_of_mem _ ha)
    rw [List.mForIn_cons]
    refine mBind_apply_univ_le_one (hsub a List.mem_cons_self b)
      (Measurable.aemeasurable (by fun_prop)) ?_
    rintro (b | b)
    · exact prob_le_one
    · exact ih hf' hsub'

theorem mForIn_array_apply_univ_le_one {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 := by
  rw [← Array.mForIn_toList]
  exact mForIn_list_apply_univ_le_one (fun a ha ↦ hf a (Array.mem_toList_iff.mp ha))
    fun a ha ↦ hsub a (Array.mem_toList_iff.mp ha)

theorem mForIn_vector_apply_univ_le_one {n : ℕ} {xs : Vector ι n}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) :
    (mForIn xs b f) univ ≤ 1 :=
  mForIn_array_apply_univ_le_one (fun a ha ↦ hf a (by simpa using ha))
    fun a ha ↦ hsub a (by simpa using ha)

end ForIn

/-- A `while` or `repeat` loop whose body is measurable in the state and of mass at most `1` has
mass at most `1`, whether or not it terminates. -/
theorem mForIn_loop_apply_univ_le_one {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) : (mForIn l b f) univ ≤ 1 := by
  rw [mForIn_eq_loop]
  exact loop_apply_univ_le_one hf hsub b

end MeasureTheory.Measure
