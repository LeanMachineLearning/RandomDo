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

This file proves that `for` loops over pure collections in the `Measure` monad have mass at
most `1` if each step has mass at most `1`, and give a probability measure if each step does.
The mass bound also holds for `while` and `repeat` loops, even when they do not terminate.

The corresponding results for `Measure.bind` are `MeasureTheory.Measure.bind_apply_univ_le_one`
and `MeasureTheory.isProbabilityMeasure_bind`. Both require the continuation to be almost
everywhere measurable. For loops, we ensure this by requiring the body to be measurable in
the loop state.

These results are used by `rdo_subprob` and `rdo_prob`. We prove them for both `mForIn` and
`mForIn'`, whose body may also use the proof that the current element belongs to the collection.
-/

@[expose] public section

namespace MeasureTheory.Measure

open Set MeasureTheory.Internal Std.Internal

universe u

variable {ι : Type*} {σ : Type u} [MeasurableSpace σ] {b : σ}

section ForIn

variable {ρ : Type*} [ForIn Id ρ ι] {xs : ρ}

theorem mForIn'_pure_apply_univ_le_one [d : Membership ι ρ] [LawfulMemForInId ρ ι]
    [MeasurableSpaceForIn' Measure ρ ι d] [PureMeasurableSpaceForIn' Measure ρ ι]
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha)) (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    (mForIn' xs b f) univ ≤ 1 :=
  mForIn'_pure_induction (m := Measure) (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη h ↦ bind_apply_univ_le_one hμ hη.aemeasurable (.of_forall h)) hf hsub

theorem isProbabilityMeasure_mForIn'_pure [d : Membership ι ρ] [LawfulMemForInId ρ ι]
    [MeasurableSpaceForIn' Measure ρ ι d] [PureMeasurableSpaceForIn' Measure ρ ι]
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, IsProbabilityMeasure (f a ha s)) :
    IsProbabilityMeasure (mForIn' xs b f) :=
  mForIn'_pure_induction IsProbabilityMeasure (fun _ ↦ inferInstance)
    (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf hprob

variable [MeasurableSpaceForIn Measure ρ ι] [PureMeasurableSpaceForIn Measure ρ ι]
  {f : ι → σ → Measure (ForInStep σ)}

theorem mForIn_pure_apply_univ_le_one
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hsub : ∀ a ∈ ForIn.toList xs, ∀ s, f a s univ ≤ 1) :
    (mForIn xs b f) univ ≤ 1 :=
  mForIn_pure_induction (m := Measure) (· univ ≤ 1) (fun _ ↦ prob_le_one)
    (fun hμ hη h ↦ bind_apply_univ_le_one hμ hη.aemeasurable (.of_forall h)) hf hsub

theorem isProbabilityMeasure_mForIn_pure
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hprob : ∀ a ∈ ForIn.toList xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) :=
  mForIn_pure_induction IsProbabilityMeasure (fun _ ↦ inferInstance)
    (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf hprob

variable [Membership ι ρ] [LawfulMemForInId ρ ι]

theorem mForIn_pure_apply_univ_le_one_of_mem
    (hf : ∀ a ∈ xs, Measurable (f a))
    (hsub : ∀ a ∈ xs, ∀ s, f a s univ ≤ 1) : (mForIn xs b f) univ ≤ 1 := by
  simp only [← LawfulMemForInId.mem_toList_iff (xs := xs)] at hf hsub
  exact mForIn_pure_apply_univ_le_one hf hsub

theorem isProbabilityMeasure_mForIn_pure_of_mem
    (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ s, IsProbabilityMeasure (f a s)) :
    IsProbabilityMeasure (mForIn xs b f) := by
  simp only [← LawfulMemForInId.mem_toList_iff (xs := xs)] at hf hprob
  exact isProbabilityMeasure_mForIn_pure hf hprob

end ForIn

/-- A `while` or `repeat` loop whose body is measurable in the state and of mass at most `1` has
mass at most `1`, whether or not it terminates. -/
theorem mForIn_loop_apply_univ_le_one {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) : (mForIn l b f) univ ≤ 1 := by
  have : Nonempty σ := ⟨b⟩
  exact mRepeatM_apply_univ_le_one (measurable_mForIn_step hf)
    (by simp [mForIn_step_apply_univ, hsub]) b

end MeasureTheory.Measure
