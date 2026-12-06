/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic

/-!
# The mass of `rdo` programs

This file proves that the constructs of `rdo` in the `Measure` monad keep the mass of a measure at
most `1`, and give a probability measure when their parts are. Unlike finiteness, these properties
pass through a bind. `Measure.bind` has an arbitrary mass when its continuation is not measurable,
so the lemmas ask for the measurability of what follows a draw. These results are the rules of
`rdo_subprob` and `rdo_prob`.

## Main results

* `MeasureTheory.Measure.mBind_apply_univ_le_one`: Binding a measure of mass at most `1` with a
  measurable family of measures of mass at most `1` gives a measure of mass at most `1`.
* `MeasureTheory.Measure.isProbabilityMeasure_mBind`: Binding a probability measure with a
  measurable family of probability measures gives a probability measure.
* `MeasureTheory.Measure.mForIn_list_induction`: A property of measures that holds for Dirac masses
  and passes through binds holds for a `for` loop over a list whose body has it.
* `MeasureTheory.Measure.mForIn_loop_apply_univ_le_one`: A `while` or `repeat` loop whose body is
  measurable in the state and of mass at most `1` has mass at most `1`.
-/

@[expose] public section

namespace MeasureTheory.Measure

open Set

universe u

variable {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- Binding a measure of mass at most `1` with a measurable family of measures of mass at most `1`
gives a measure of mass at most `1`. -/
theorem mBind_apply_univ_le_one {μ : Measure α} {η : α → Measure β} (hμ : μ univ ≤ 1)
    (hη : AEMeasurable η μ) (hsub : ∀ a, η a univ ≤ 1) : (μ >>=ₘ η) univ ≤ 1 :=
  bind_apply_univ_le_one hμ hη (.of_forall hsub)

-- `MeasureTheory.isProbabilityMeasure_bind` lives in a file that brings the topology of weak
-- convergence, hence the direct proof.
/-- Binding a probability measure with a measurable family of probability measures gives a
probability measure. This is `MeasureTheory.isProbabilityMeasure_bind` for `mBind`. -/
theorem isProbabilityMeasure_mBind {μ : Measure α} [hμ : IsProbabilityMeasure μ]
    {η : α → Measure β} (hη : AEMeasurable η μ) (hprob : ∀ a, IsProbabilityMeasure (η a)) :
    IsProbabilityMeasure (μ >>=ₘ η) :=
  ⟨by simp [bind_apply .univ hη]⟩

variable {ι : Type*} {σ : Type u} [MeasurableSpace σ] {b : σ}

section ForIn

variable {f : ι → σ → Measure (ForInStep σ)}

section Induction

variable (p : ∀ {γ : Type u} [MeasurableSpace γ], Measure γ → Prop)
  (hpure : ∀ {γ : Type u} [MeasurableSpace γ] (a : γ), p (dirac a))
  (hbind : ∀ {γ δ : Type u} [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure γ}
    {η : γ → Measure δ}, p μ → Measurable η → (∀ a, p (η a)) → p (μ >>=ₘ η))
include hpure hbind

/-- A property of measures that holds for Dirac masses and passes through binds with measurable
families holds for a `for` loop over a list whose body has it and is measurable in the state.
Compare `List.prod_induction`. -/
theorem mForIn_list_induction {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) := by
  induction xs generalizing b with
  | nil =>
    rw [List.mForIn_nil]
    exact hpure b
  | cons a as ih =>
    have hf' a (ha : a ∈ as) := hf a (List.mem_cons_of_mem _ ha)
    have h' a (ha : a ∈ as) := h a (List.mem_cons_of_mem _ ha)
    rw [List.mForIn_cons]
    refine hbind (h a List.mem_cons_self b) (by fun_prop) ?_
    rintro (b | b)
    · exact hpure b
    · exact ih hf' h'

theorem mForIn_array_induction {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) := by
  rw [← Array.mForIn_toList]
  exact mForIn_list_induction p hpure hbind (fun a ha ↦ hf a (Array.mem_toList_iff.mp ha))
    fun a ha ↦ h a (Array.mem_toList_iff.mp ha)

theorem mForIn_vector_induction {n : ℕ} {xs : Vector ι n} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) := by
  rw [← Vector.mForIn_toArray]
  exact mForIn_array_induction p hpure hbind (fun a ha ↦ hf a ((Vector.mem_toArray_iff a xs).mp ha))
    fun a ha ↦ h a ((Vector.mem_toArray_iff a xs).mp ha)

end Induction

/-- A `for` loop over a list whose body is measurable in the state and of mass at most `1` has mass
at most `1`. -/
theorem mForIn_list_apply_univ_le_one {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 :=
  mForIn_list_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη ↦ mBind_apply_univ_le_one hμ hη.aemeasurable) hf hsub

theorem mForIn_array_apply_univ_le_one {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 :=
  mForIn_array_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη ↦ mBind_apply_univ_le_one hμ hη.aemeasurable) hf hsub

theorem mForIn_vector_apply_univ_le_one {n : ℕ} {xs : Vector ι n}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) :
    (mForIn xs b f) univ ≤ 1 :=
  mForIn_vector_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη ↦ mBind_apply_univ_le_one hμ hη.aemeasurable) hf hsub

/-- A `for` loop over a list whose body is measurable in the state and a probability measure is a
probability measure. -/
theorem isProbabilityMeasure_mForIn_list {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  mForIn_list_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη ↦ isProbabilityMeasure_mBind hη.aemeasurable) hf hprob

theorem isProbabilityMeasure_mForIn_array {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  mForIn_array_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη ↦ isProbabilityMeasure_mBind hη.aemeasurable) hf hprob

theorem isProbabilityMeasure_mForIn_vector {n : ℕ} {xs : Vector ι n}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  mForIn_vector_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη ↦ isProbabilityMeasure_mBind hη.aemeasurable) hf hprob

end ForIn

/-- A `while` or `repeat` loop whose body is measurable in the state and of mass at most `1` has
mass at most `1`, whether or not it terminates. -/
theorem mForIn_loop_apply_univ_le_one {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) : (mForIn l b f) univ ≤ 1 := by
  rw [mForIn_eq_loop]
  exact loop_apply_univ_le_one hf hsub b

end MeasureTheory.Measure
