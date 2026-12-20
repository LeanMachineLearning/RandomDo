/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The mass of `rdo` programs

This file proves that the for loops of `rdo` in the `Measure` monad keep the mass of a measure at
most `1`, and give a probability measure when their bodies are. Through a bind, these properties
are `MeasureTheory.Measure.bind_apply_univ_le_one` and `MeasureTheory.isProbabilityMeasure_bind`.
`Measure.bind` has an arbitrary mass when its continuation is not measurable, so the lemmas ask for
the measurability of what follows a draw. These results are the rules of `rdo_subprob` and
`rdo_prob`. They are proved for `mForIn'`, whose body may read the membership of the element, and
follow for `mForIn`.
-/

@[expose] public section

namespace MeasureTheory.Measure

open Set

universe u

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
families holds for a `for` loop over a list whose body has it and is measurable in the state. The
body may read the membership of the element. Compare `List.prod_induction`. -/
theorem mForIn'_list_induction {xs : List ι} {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (h : ∀ a (ha : a ∈ xs) s, p (f a ha s)) :
    p (mForIn' xs b f) := by
  induction xs generalizing b with
  | nil =>
    rw [List.mForIn'_nil]
    exact hpure b
  | cons a as ih =>
    rw [List.mForIn'_cons]
    refine hbind (h a List.mem_cons_self b) (by fun_prop) ?_
    rintro (b | b)
    · exact hpure b
    · exact ih (fun a' ha ↦ hf a' (List.mem_cons_of_mem _ ha))
        fun a' ha ↦ h a' (List.mem_cons_of_mem _ ha)

theorem mForIn'_array_induction {xs : Array ι} {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (h : ∀ a (ha : a ∈ xs) s, p (f a ha s)) :
    p (mForIn' xs b f) := by
  have := mForIn'_list_induction p hpure hbind (xs := xs.toList) (b := b)
    (f := fun a ha ↦ f a (Array.mem_toList_iff.mp ha)) (fun a _ ↦ hf a _) fun a _ ↦ h a _
  simpa only [Array.mForIn'_toList] using this

theorem mForIn'_vector_induction {n : ℕ} {xs : Vector ι n}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (h : ∀ a (ha : a ∈ xs) s, p (f a ha s)) :
    p (mForIn' xs b f) :=
  mForIn'_array_induction p hpure hbind (xs := xs.toArray)
    (f := fun a ha ↦ f a ((Vector.mem_toArray_iff a xs).mp ha)) (fun a _ ↦ hf a _) fun a _ ↦ h a _

/-- A property of measures that holds for Dirac masses and passes through binds with measurable
families holds for a `for` loop over a list whose body has it and is measurable in the state.
Compare `List.prod_induction`. -/
theorem mForIn_list_induction {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) :=
  mForIn'_list_induction p hpure hbind (f := fun a _ ↦ f a) hf h

theorem mForIn_array_induction {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) :=
  mForIn'_array_induction p hpure hbind (f := fun a _ ↦ f a) hf h

theorem mForIn_vector_induction {n : ℕ} {xs : Vector ι n} (hf : ∀ a ∈ xs, Measurable (f a))
    (h : ∀ a ∈ xs, ∀ s, p (f a s)) : p (mForIn xs b f) :=
  mForIn'_vector_induction p hpure hbind (f := fun a _ ↦ f a) hf h

end Induction

/-- A `for` loop over a list whose body is measurable in the state and of mass at most `1` has mass
at most `1`. The body may read the membership of the element. -/
theorem mForIn'_list_apply_univ_le_one {xs : List ι}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    (mForIn' xs b f) univ ≤ 1 :=
  mForIn'_list_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη h ↦ bind_apply_univ_le_one hμ hη.aemeasurable (.of_forall h)) hf hsub

theorem mForIn'_array_apply_univ_le_one {xs : Array ι}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    (mForIn' xs b f) univ ≤ 1 :=
  mForIn'_array_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη h ↦ bind_apply_univ_le_one hμ hη.aemeasurable (.of_forall h)) hf hsub

theorem mForIn'_vector_apply_univ_le_one {n : ℕ} {xs : Vector ι n}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    (mForIn' xs b f) univ ≤ 1 :=
  mForIn'_vector_induction (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη h ↦ bind_apply_univ_le_one hμ hη.aemeasurable (.of_forall h)) hf hsub

/-- A `for` loop over a list whose body is measurable in the state and of mass at most `1` has mass
at most `1`. -/
theorem mForIn_list_apply_univ_le_one {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 :=
  mForIn'_list_apply_univ_le_one (f := fun a _ ↦ f a) hf hsub

theorem mForIn_array_apply_univ_le_one {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 :=
  mForIn'_array_apply_univ_le_one (f := fun a _ ↦ f a) hf hsub

theorem mForIn_vector_apply_univ_le_one {n : ℕ} {xs : Vector ι n}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) :
    (mForIn xs b f) univ ≤ 1 :=
  mForIn'_vector_apply_univ_le_one (f := fun a _ ↦ f a) hf hsub

/-- A `for` loop over a list whose body is measurable in the state and a probability measure is a
probability measure. The body may read the membership of the element. -/
theorem isProbabilityMeasure_mForIn'_list {xs : List ι}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, IsProbabilityMeasure (f a ha s)) :
    IsProbabilityMeasure (mForIn' xs b f) :=
  mForIn'_list_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf hprob

theorem isProbabilityMeasure_mForIn'_array {xs : Array ι}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, IsProbabilityMeasure (f a ha s)) :
    IsProbabilityMeasure (mForIn' xs b f) :=
  mForIn'_array_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf hprob

theorem isProbabilityMeasure_mForIn'_vector {n : ℕ} {xs : Vector ι n}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, IsProbabilityMeasure (f a ha s)) :
    IsProbabilityMeasure (mForIn' xs b f) :=
  mForIn'_vector_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
    (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf hprob

/-- A `for` loop over a list whose body is measurable in the state and a probability measure is a
probability measure. -/
theorem isProbabilityMeasure_mForIn_list {xs : List ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  isProbabilityMeasure_mForIn'_list (f := fun a _ ↦ f a) hf hprob

theorem isProbabilityMeasure_mForIn_array {xs : Array ι} (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  isProbabilityMeasure_mForIn'_array (f := fun a _ ↦ f a) hf hprob

theorem isProbabilityMeasure_mForIn_vector {n : ℕ} {xs : Vector ι n}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  isProbabilityMeasure_mForIn'_vector (f := fun a _ ↦ f a) hf hprob

end ForIn

/-- A `while` or `repeat` loop whose body is measurable in the state and of mass at most `1` has
mass at most `1`, whether or not it terminates. -/
theorem mForIn_loop_apply_univ_le_one {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) : (mForIn l b f) univ ≤ 1 := by
  have : Nonempty σ := ⟨b⟩
  exact mRepeatM_apply_univ_le_one (measurable_mForIn_step hf)
    (by simp [mForIn_step_apply_univ, hsub]) b

end MeasureTheory.Measure
