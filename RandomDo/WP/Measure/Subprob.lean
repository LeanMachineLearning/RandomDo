/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.WP.Measure.WP

/-!
# Specifications of the mass of `rdo` programs

A measure `μ` has mass at most `1` if and only if `⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄`. This file
gives the specifications with which `vcgen` proves this triple for an `rdo` program, in the tactic
`rdo_subprob`. They keep the bound `1` through the draws and through the loops, and ask for the
mass of each draw and of the body of each loop to be at most `1`.

`RandomDo.Tactic.RDoSubprob` registers them as specifications of `vcgen`, scoped in `RDo.Subprob`,
so that they apply only in `rdo_subprob`. Elsewhere, `vcgen` keeps `MeasureTheory.Measure.spec` for
the draws, which computes their integrals.

## Main statements

* `MeasureTheory.Measure.apply_univ_le_one_iff_triple`: the mass of `μ` is at most `1` if and only
  if the triple holds.
* `MeasureTheory.Measure.subprob_spec`: the specification of a draw.
* `MeasureTheory.Measure.mForIn_subprob_spec`, `MeasureTheory.Measure.mForIn'_subprob_spec`: the
  specifications of a `for` loop over a container that yields its elements without effects.
* `MeasureTheory.Measure.mForIn_loop_subprob_spec`: the specification of a `while` or `repeat`
  loop, whether or not it terminates.
* `MeasureTheory.Measure.mForInPureWithInvariant_subprob_spec` and its variants: the
  specifications of the loops annotated with an invariant or a termination measure.
* `MeasureTheory.Measure.assertGadget_subprob_spec`: the specification of an assertion.

## Implementation notes

The specification of a draw applies to any measure: `rdo_subprob` gives it the lowest priority
but that of `MeasureTheory.Measure.spec`, so that `vcgen` uses it for the programs that no other
specification takes apart. Its hypothesis is `SubprobLeaf μ` rather than `μ Set.univ ≤ 1`, so that
`rdo_subprob` tells these goals apart: on them, it does not run `vcgen` again on a construct of
`rdo`, which would apply this specification again to the same program.

The `for` loops are covered for the containers with an instance of
`MeasureTheory.Internal.PureMeasurableSpaceForIn`, as for the specifications of `vcgen`: lists, but
not arrays and vectors.

The invariants, the termination measures and the assertions written in a program bear on the
property that the program is verified for, not on its mass. Their specifications here ignore them:
an annotated loop is a loop, and an assertion is `mPure ⟨⟩`, of mass `1`.
-/

@[expose] public section

open Set Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds MeasureTheory.Internal
  Std.Internal

namespace MeasureTheory.Measure

universe u

variable {α : Type*} [MeasurableSpace α]

theorem apply_univ_le_one_iff_triple (μ : Measure α) :
    μ univ ≤ 1 ↔ ⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄ := by
  simp [triple_iff]

/-- The mass of a program is at most `1`. This is `μ Set.univ ≤ 1` under another name, the goal
left by `subprob_spec`, so that `rdo_subprob` tells it apart. It is irreducible, so that no tactic
proving `μ Set.univ ≤ 1`, such as `refine`, sees through it. -/
@[irreducible] def SubprobLeaf (μ : Measure α) : Prop := μ univ ≤ 1

/-- A draw of mass at most `1` keeps the bound `1`. -/
theorem subprob_spec (μ : Measure α) (hμ : SubprobLeaf μ) :
    ⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄ := by
  unfold SubprobLeaf at hμ
  exact (apply_univ_le_one_iff_triple μ).1 hμ

variable {ι : Type*} {σ : Type u} [MeasurableSpace σ] {b : σ}

/-- A `for` loop over a container that yields its elements without effects keeps the bound `1`
when its body is measurable in the state and has mass at most `1`. -/
theorem mForIn_subprob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι] [ForIn Id ρ ι]
    [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ} {f : ι → σ → Measure (ForInStep σ)}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hsub : ∀ a ∈ ForIn.toList xs, ∀ s, f a s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn xs b f ⦃ fun _ ↦ atMost 1 ⦄ := by
  rw [PureMeasurableSpaceForIn.mForIn_eq]
  exact (apply_univ_le_one_iff_triple _).1 (mForIn_list_apply_univ_le_one hf hsub)

/-- A `for` loop whose body reads the membership of the element. -/
theorem mForIn'_subprob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn' xs b f ⦃ fun _ ↦ atMost 1 ⦄ := by
  rw [PureMeasurableSpaceForIn'.mForIn'_eq]
  exact (apply_univ_le_one_iff_triple _).1
    (mForIn'_list_apply_univ_le_one (fun a _ ↦ hf a _) (fun a _ s ↦ hsub a _ s))

/-- A `while` or `repeat` loop keeps the bound `1` when its body is measurable in the state and has
mass at most `1`, whether or not it terminates. -/
theorem mForIn_loop_subprob_spec {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn l b f ⦃ fun _ ↦ atMost 1 ⦄ :=
  (apply_univ_le_one_iff_triple _).1 (mForIn_loop_apply_univ_le_one hf hsub)

/-! ### Annotations -/

/-- A `while` or `repeat` loop annotated with an invariant. -/
theorem mForInLoopWithInvariant_subprob_spec {Pred : Type*} {l : Lean.Loop}
    {f : Unit → σ → Measure (ForInStep σ)} {inv : WhileInvariant σ Pred}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithInvariant l b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

/-- A `while` or `repeat` loop annotated with a termination measure. -/
theorem mForInLoopWithVariant_subprob_spec {Fun : Type} {l : Lean.Loop}
    {f : Unit → σ → Measure (ForInStep σ)} {var : σ → Fun}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithVariant l b f var ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

/-- A `while` or `repeat` loop annotated with an invariant and a termination measure. -/
theorem mForInLoopWithInvariantAndVariant_subprob_spec {Pred : Type*} {Fun : Type}
    {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)} {inv : WhileInvariant σ Pred}
    {var : σ → Fun} (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithInvariantAndVariant l b f inv var ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

/-- An assertion, which is `mPure ⟨⟩`, keeps the bound `1`. -/
theorem assertGadget_subprob_spec (as : ExpectationBounds) :
    ⦃ atMost 1 ⦄ assertGadget (m := Measure) as ⦃ fun _ ↦ atMost 1 ⦄ :=
  (apply_univ_le_one_iff_triple _).1 (by simp [assertGadget, mPure])

section ForIn

universe u₁ u₂

variable {ι : Type u₁} {σ : Type (max u₁ u₂)} [MeasurableSpace σ] {b : σ}
  {Pred : Type (max u₁ u₂)}

/-- A `for` loop annotated with an invariant. -/
theorem mForInPureWithInvariant_subprob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι]
    [ForIn Id ρ ι] [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ}
    {f : ι → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hsub : ∀ a ∈ ForIn.toList xs, ∀ s, f a s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInPureWithInvariant xs b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_subprob_spec hf hsub

/-- A `for` loop annotated with an invariant, whose body reads the membership of the element. -/
theorem mForInPureWithInvariant'_subprob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInPureWithInvariant' xs b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn'_subprob_spec hf hsub

end ForIn

end MeasureTheory.Measure
