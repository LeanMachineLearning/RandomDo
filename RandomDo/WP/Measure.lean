/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.Measure
public import RandomDo.WP.ForIn
public import RandomDo.WP.MeasurableSpaceMonad
public import Std.WP.EStack

/-!
# Weakest preexpectations of measures

The weakest preexpectation of a measure is the integral of its nonnegative extended
postexpectation. Thus `Triple μ p Q estack⟨⟩` means `p ≤ ∫⁻ x, Q x ∂μ`. There is no normalization
and no restriction to probability measures.

This interpretation implements `WPMeasurableSpaceMonad`, so the same bind and map rules work
for qualitative and quantitative verification. Integration is monotone but does not in general
preserve conjunction (pointwise minimum); no such instance is supplied. The assertion lattice
itself does have finite meets distributing over arbitrary suprema, supplying the `PreservesSup`
instance needed by the generic well-founded loop specifications.

## Main theorems

* `Measure.isProbabilityMeasure_iff_triple_one`: for a measure of mass at most one, a triple
  with precondition and postcondition one expresses probability-one return.
* `Measure.wp_loop_le`: an upper invariant bounds the loop's postexpectation.
* `Measure.le_wp_loop_of_tendsto_lintegral`: a lower invariant bounds the loop's postexpectation
  when its residual expectation tends to zero.
* `Measure.le_wp_loop_of_tendsto`: the bounded-invariant specialization using continuation mass.

## References

* Annabelle McIver and Carroll Morgan,
  [*Abstraction, Refinement and Proof for Probabilistic Systems*](https://doi.org/10.1007/b138392),
  Monographs in Computer Science, Springer (2005).
-/

@[expose] public section

open MeasureTheory Std.WP
open scoped ENNReal

namespace Lean.Order

noncomputable instance instCompleteLatticeENNReal : CompleteLattice ℝ≥0∞ where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_sup s := ⟨sSup {x | s x}, fun _ => sSup_le_iff⟩

@[simp] theorem le_ennreal_iff (x y : ℝ≥0∞) :
    PartialOrder.rel x y ↔ x ≤ y := Iff.rfl

@[simp] theorem sup_ennreal_eq_sSup (s : ℝ≥0∞ → Prop) :
    CompleteLattice.sup s = sSup {x | s x} :=
  is_sup_unique (CompleteLattice.sup_spec s) (fun _ => sSup_le_iff)

@[simp] theorem meet_ennreal_eq_min (x y : ℝ≥0∞) :
    meet x y = min x y :=
  eq_of_forall_le_iff fun z ↦ (inf_spec (x := z)).trans (by simp)

@[simp] theorem top_ennreal_eq_top : (top : ℝ≥0∞) = ∞ := by
  simp [top]

@[simp] theorem bot_ennreal_eq_zero : (bot : ℝ≥0∞) = 0 :=
  bot_unique (bot_le (0 : ℝ≥0∞))

@[simp] theorem ofProp_ennreal_eq_ite (p : Prop) [Decidable p] :
    (CompleteLattice.ofProp p : ℝ≥0∞) = if p then ∞ else 0 := by
  simp [CompleteLattice.ofProp]

instance (x : ℝ≥0∞) : PreservesSup (meet x) where
  map_sup s := by
    simp_rw [sup_ennreal_eq_sSup, meet_ennreal_eq_min, inf_sSup_eq, ← sSup_image]
    simp [Set.image, eq_comm]

end Lean.Order

namespace MeasureTheory.Measure

noncomputable instance : WPMeasurableSpaceMonad Measure ℝ≥0∞ EStack⟨⟩ where
  toWP _ :=
    { wpTrans := fun μ => ⟨fun Q _ => ∫⁻ x, Q x ∂μ⟩
      wp_trans_monotone := fun _ _ _ _ _ _ hQ => lintegral_mono hQ }
  measurable_wp hQ _ := measurable_lintegral hQ
  mPure_le_wp_mPure a _ _ hQ := (lintegral_dirac' a hQ).symm.le
  mBind_le_wp_mBind _ _ _ _ hf hQ := (lintegral_bind hf.aemeasurable hQ.aemeasurable).symm.le

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem wp_eq_lintegral (μ : Measure α) (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    wp μ Q E = ∫⁻ x, Q x ∂μ := rfl

theorem triple_iff (μ : Measure α) (p : ℝ≥0∞) (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    Triple μ p Q E ↔ p ≤ ∫⁻ x, Q x ∂μ :=
  ⟨fun h => h.le_wp, fun h => ⟨h⟩⟩

@[simp] theorem wp_dirac (a : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (dirac a) Q E = Q a := lintegral_dirac' a hQ

@[simp] theorem wp_bind (μ : Measure α) (f : α → Measure β)
    (Q : β → ℝ≥0∞) (E : EStack⟨⟩) (hf : Measurable f) (hQ : Measurable Q) :
    wp (μ.bind f) Q E = wp μ (fun a => wp (f a) Q E) E :=
  lintegral_bind hf.aemeasurable hQ.aemeasurable

theorem wp_indicator (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (E : EStack⟨⟩) :
    wp μ (s.indicator 1) E = μ s := lintegral_indicator_one hs

@[simp] theorem wp_const (μ : Measure α) (c : ℝ≥0∞) (E : EStack⟨⟩) :
    wp μ (fun _ => c) E = c * μ Set.univ := lintegral_const c

theorem wp_one (μ : Measure α) (E : EStack⟨⟩) :
    wp μ (fun _ => 1) E = μ Set.univ := lintegral_one

theorem isProbabilityMeasure_iff_wp_one (μ : Measure α) (E : EStack⟨⟩) :
    IsProbabilityMeasure μ ↔ wp μ (fun _ => 1) E = 1 := by
  rw [wp_one, isProbabilityMeasure_iff]

theorem isProbabilityMeasure_iff_triple_one (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    (E : EStack⟨⟩) : IsProbabilityMeasure μ ↔ Triple μ 1 (fun _ => 1) E := by
  rw [isProbabilityMeasure_iff, triple_iff, lintegral_one]
  exact ⟨fun h => h.ge, fun h => le_antisymm hμ h⟩

section Loop

open Filter
open scoped NNReal Topology

theorem wp_loop_eq_tsum (f : α → Measure (ForInStep α)) (b : α)
    (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    wp (loop f b) Q E = ∑' n, wp (loopExit f n b) Q E :=
  lintegral_sum_measure _ _

theorem wp_loop {f : α → Measure (ForInStep α)} (hf : Measurable f) (b : α)
    {Q : α → ℝ≥0∞} (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (loop f b) Q E = wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => wp (loop f a) Q E) E := by
  rw [wp_eq_lintegral, lintegral_loop hf b hQ]
  exact lintegral_congr fun t => by cases t <;> rfl

theorem wp_loop_le {f : α → Measure (ForInStep α)}
    (V Q : α → ℝ≥0∞) (E : EStack⟨⟩) (hf : Measurable f) (hQ : Measurable Q)
    (step : ∀ b, wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => V a) E ≤ V b) (b : α) :
    wp (loop f b) Q E ≤ V b := by
  apply le_of_tendsto' (tendsto_lintegral_loopUpTo f b Q)
  intro n
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [lintegral_loopUpTo_succ hf n b hQ]
    refine (lintegral_mono (fun t ↦ ?_)).trans (step b)
    cases t <;> simp [ih]

/-- A measurable upper bound `R` on the subinvariant bounds the reward of continuing runs.
This version does not require the subinvariant `I` to be measurable. -/
theorem le_wp_loopUpTo_add_wp_loopContinue_of_le {f : α → Measure (ForInStep α)}
    (I Q R : α → ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ b, I b ≤ R b)
    (step : ∀ b, I b ≤ wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => I a) E)
    (n : ℕ) (b : α) :
    I b ≤ wp (loopUpTo f n b) Q E + wp (loopContinue f n b) R E := by
  simp only [wp_eq_lintegral] at step ⊢
  induction n generalizing b with
  | zero => simp [lintegral_dirac' _ hR, hIR]
  | succ n ih =>
    grw [step b, lintegral_loopUpTo_succ hf n b hQ, lintegral_loopContinue_succ hf n b hR,
      ← lintegral_add_left (by fun_prop)]
    gcongr with t
    cases t <;> simp [ih]

theorem le_wp_loopUpTo_add_wp_loopContinue {f : α → Measure (ForInStep α)}
    (I Q : α → ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hI : Measurable I)
    (step : ∀ b, I b ≤ wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => I a) E) (n : ℕ) (b : α) :
    I b ≤ wp (loopUpTo f n b) Q E + wp (loopContinue f n b) I E :=
  le_wp_loopUpTo_add_wp_loopContinue_of_le I Q I E hf hQ hI (fun _ => le_rfl) step n b

/-- A measurable subinvariant bounds the loop's postexpectation from below when its residual
expectation on continuing runs tends to zero. The invariant may be unbounded, and the loop
need not return with probability one. -/
theorem le_wp_loop_of_tendsto_lintegral {f : α → Measure (ForInStep α)}
    (I Q : α → ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hI : Measurable I)
    (step : ∀ b, I b ≤ wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => I a) E) (b : α)
    (htail : Tendsto (fun n => ∫⁻ a, I a ∂loopContinue f n b) atTop (𝓝 0)) :
    I b ≤ wp (loop f b) Q E := by
  have hlim := (tendsto_lintegral_loopUpTo f b Q).add htail
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim (fun n => le_wp_loopUpTo_add_wp_loopContinue I Q E hf hQ hI step n b)

theorem le_wp_loopUpTo_add_loopContinue {f : α → Measure (ForInStep α)}
    (I Q : α → ℝ≥0∞) (C : ℝ≥0) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hbound : ∀ b, I b ≤ C)
    (step : ∀ b, I b ≤ wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => I a) E) (n : ℕ) (b : α) :
    I b ≤ wp (loopUpTo f n b) Q E + C * loopContinue f n b Set.univ := by
  simpa using le_wp_loopUpTo_add_wp_loopContinue_of_le I Q (fun _ => C) E
    hf hQ measurable_const hbound step n b

/-- Vanishing continuation mass makes the residual contribution of a bounded subinvariant vanish.
The bound is on the invariant; the measurable postexpectation may be unbounded. -/
theorem le_wp_loop_of_tendsto {f : α → Measure (ForInStep α)}
    (I Q : α → ℝ≥0∞) (C : ℝ≥0) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hbound : ∀ b, I b ≤ C)
    (step : ∀ b, I b ≤ wp (f b) (fun t => match t with
      | .done a => Q a
      | .yield a => I a) E)
    (b : α) (htail : Tendsto (fun n => loopContinue f n b Set.univ) atTop (𝓝 0)) :
    I b ≤ wp (loop f b) Q E := by
  have hlim := (tendsto_lintegral_loopUpTo f b Q).add
    (ENNReal.Tendsto.const_mul htail (a := (C : ℝ≥0∞)) (Or.inr ENNReal.coe_ne_top))
  rw [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim
    (fun n => le_wp_loopUpTo_add_loopContinue I Q C E hf hQ hbound step n b)

-- Related core rule: vanishing residual expectation replaces the well-founded variant.
-- These specifications are selected explicitly when a bounded invariant is unsuitable.
#check Std.WP.Spec.forIn_loop

theorem loop_spec_of_tendsto_lintegral (f : α → Measure (ForInStep α)) (b : α)
    (inv : WhileInvariant α ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable (inv true)) (hinv : Measurable (inv false))
    (htail : Tendsto (fun n => ∫⁻ a, inv false a ∂loopContinue f n b) atTop (𝓝 0))
    (step : ∀ a, Triple (f a) (inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (loop f b) (inv false b) (fun a => inv true a) E :=
  ⟨le_wp_loop_of_tendsto_lintegral _ _ E hf hpost hinv (fun a => (step a).le_wp) b htail⟩

theorem mForIn_loop_spec_of_tendsto_lintegral (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hpost : Measurable (inv true)) (hinv : Measurable (inv false))
    (htail : Tendsto (fun n => ∫⁻ a, inv false a ∂loopContinue (f ()) n b) atTop (𝓝 0))
    (step : ∀ a, Triple (f () a) (inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (mForIn l b f) (inv false b) (fun a => inv true a) E :=
  loop_spec_of_tendsto_lintegral (f ()) b inv E hf hpost hinv htail step

theorem mForInLoop_invariant_spec_of_tendsto_lintegral (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hpost : Measurable (inv true)) (hinv : Measurable (inv false))
    (htail : Tendsto (fun n => ∫⁻ a, inv false a ∂loopContinue (f ()) n b) atTop (𝓝 0))
    (step : ∀ a, Triple (f () a) (binderNameHint a (inv false) <| inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (MeasureTheory.WP.mForInLoopWithInvariant l b f (WhileInvariant.mk inv))
      (inv false b) (fun a => binderNameHint a (inv true) <| inv true a) E :=
  loop_spec_of_tendsto_lintegral (f ()) b (WhileInvariant.mk inv) E hf hpost hinv htail step

@[spec] theorem loop_spec (f : α → Measure (ForInStep α)) (b : α)
    (inv : WhileInvariant α ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable f) (hinv : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, inv false a ≤ C)
    (htail : Tendsto (fun n => loopContinue f n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, Triple (f a) (inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (loop f b) (inv false b) (fun a => inv true a) E := by
  obtain ⟨C, hC⟩ := hbound
  exact ⟨le_wp_loop_of_tendsto _ _ C E hf hinv hC (fun a => (step a).le_wp) b htail⟩

@[spec] theorem mForIn_loop_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, inv false a ≤ C)
    (htail : Tendsto (fun n => loopContinue (f ()) n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, Triple (f () a) (inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (mForIn l b f) (inv false b) (fun a => inv true a) E :=
  loop_spec (f ()) b inv E hf hinv hbound htail step

@[spec] theorem mForInLoop_invariant_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ℝ≥0∞) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, inv false a ≤ C)
    (htail : Tendsto (fun n => loopContinue (f ()) n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, Triple (f () a) (binderNameHint a (inv false) <| inv false a)
      (fun t => match t with
        | .done a => inv true a
        | .yield a => inv false a) E) :
    Triple (MeasureTheory.WP.mForInLoopWithInvariant l b f (WhileInvariant.mk inv))
      (inv false b) (fun a => binderNameHint a (inv true) <| inv true a) E :=
  loop_spec (f ()) b (WhileInvariant.mk inv) E hf hinv hbound htail step

end Loop

end MeasureTheory.Measure
