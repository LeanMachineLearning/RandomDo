/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic
public import RandomDo.WP.Measure.ExpectationBounds
public import RandomDo.WP.ForIn
public import Std.WP.EStack

/-!
# Verifying both expectation bounds of a measure

`⦃ between l u ⦄ μ ⦃ fun x ↦ exactly (Q x) ⦄` states `l ≤ ∫⁻ x, Q x ∂μ ≤ u`.
Use `atLeast`, `atMost`, or `exactly` for a lower bound, an upper bound, or equality.

## Implementation details

The WP integrates both coordinates. The lower coordinate has the usual order and the upper
coordinate has the dual order. The monad laws are equalities, so the existing generic `vcgen`
rules apply to both coordinates at once.

The loop rule is proved from finite approximations of the loop. The upper bound holds for
every finite approximation and passes to the limit. For the lower bound, the approximation
also includes the expected invariant on runs still continuing. This residual expectation
must tend to zero. For an upper-only invariant it is already zero, so this condition
simplifies away even if the loop does not terminate.

The `_of_bounded` specifications instead use a uniform bound on the lower invariant and
vanishing continuation mass. Select them explicitly with `vcgen [...]`.
-/

@[expose] public section

open Std.WP MeasureTheory.WP ExpectationBounds
open scoped ENNReal Lean.Order Topology

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

noncomputable instance instWPMeasure :
    WP (Measure α) α ExpectationBounds EStack⟨⟩ where
  trans μ := Lean.Order.PredTrans.mk
    (fun Q _ ↦ between (∫⁻ x, (Q x).lb ∂μ) (∫⁻ x, (Q x).ub ∂μ))
    fun hQ _ ↦ ⟨lintegral_mono (fun x ↦ (hQ x).1), lintegral_mono (fun x ↦ (hQ x).2)⟩

theorem wp_eq_between_lintegrals (μ : Measure α) (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    wp μ Q E = between (∫⁻ x, (Q x).lb ∂μ) (∫⁻ x, (Q x).ub ∂μ) := by
  exact congrFun (congrFun Lean.Order.PredTrans.apply_mk Q) E

@[simp] theorem lb_wp
    (μ : Measure α) (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    (wp μ Q E).lb = ∫⁻ x, (Q x).lb ∂μ := by simp [wp_eq_between_lintegrals]

@[simp] theorem ub_wp
    (μ : Measure α) (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    (wp μ Q E).ub = ∫⁻ x, (Q x).ub ∂μ := by simp [wp_eq_between_lintegrals]

@[simp] theorem wp_exactly (μ : Measure α) (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    wp μ (fun x ↦ exactly (Q x)) E = exactly (∫⁻ x, Q x ∂μ) := by
  simp [wp_eq_between_lintegrals, exactly]

theorem triple_iff (μ : Measure α) (p : ExpectationBounds)
    (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    ⦃ p ⦄ μ ⦃ Q; E ⦄ ↔ p.lb ≤ ∫⁻ x, (Q x).lb ∂μ ∧ ∫⁻ x, (Q x).ub ∂μ ≤ p.ub := by
  simp [Triple.iff]

section

variable {μ : Measure α} {p : ExpectationBounds} {Q : α → ExpectationBounds} {E : EStack⟨⟩}

theorem triple_mono_ae {R : α → ExpectationBounds} (h : ⦃ p ⦄ μ ⦃ Q; E ⦄)
    (hQR : ∀ᵐ x ∂μ, Q x ⊑ R x) : ⦃ p ⦄ μ ⦃ R; E ⦄ := by
  rw [triple_iff] at h ⊢
  exact ⟨h.1.trans (lintegral_mono_ae (hQR.mono fun _ hx ↦ hx.1)),
    (lintegral_mono_ae (hQR.mono fun _ hx ↦ hx.2)).trans h.2⟩

theorem triple_of_ae (hμ : μ Set.univ = 1) (h : ∀ᵐ x ∂μ, p ⊑ Q x) :
    ⦃ p ⦄ μ ⦃ Q; E ⦄ := by
  apply triple_mono_ae _ h
  simp [triple_iff, hμ]

/-- A property of a draw that holds almost surely, supplied to `vcgen` via `invariants`. -/
@[spec_invariant_type] def AEInvariant (α : Type*) := α → Prop

/--
To verify a program that draws `x` from a probability measure `μ`, prove that `P x` holds
almost surely and verify the rest of the program assuming `P x`.

For example, `κ x` only needs to be a probability measure for almost every `x` drawn from `μ`.

```lean
import RandomDo.WP.Measure.WP
import Lean.Elab.Tactic.VCGen

open MeasureTheory Std.WP

set_option experimental.vcgen true in
example {μ : Measure ℝ} [IsProbabilityMeasure μ] {κ : ℝ → Measure ℝ}
    (hκ : Measurable κ) (h : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x)) :
    IsProbabilityMeasure (μ >>=ₘ κ) := by
  apply (Measure.isProbabilityMeasure_iff_triple_one _ estack⟨⟩).2
  vcgen [Measure.triple_of_ae_invariant (μ := μ)] invariants
  | inv1 => fun x ↦ IsProbabilityMeasure (κ x)
  case vc1 => exact h
  all_goals first | fun_prop | simp
```

When `h : ∀ᵐ x ∂μ, P x` is already available, `vcgen [Measure.triple_of_ae_invariant h]`
infers the invariant from `h`.
-/
theorem triple_of_ae_invariant {P : AEInvariant α} (h : ∀ᵐ x ∂μ, P x) (hμ : μ Set.univ = 1)
    (hQ : ∀ x, P x → p ⊑ Q x) : ⦃ p ⦄ μ ⦃ Q; E ⦄ :=
  triple_of_ae hμ (h.mono hQ)

end

/--
The default specification for a measure, expressing both expectation bounds as integrals.

When this rule applies, `vcgen` leaves the program `f` under the integrals without unfolding it.
Use `vcgen [f]` to unfold `f` or `vcgen [f_spec]` to supply a specification for `f`. By default,
`vcgen` tries specifications tagged with `@[spec]` before this rule.
-/
@[spec 0] theorem spec (μ : Measure α) (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    ⦃ between (∫⁻ x, (Q x).lb ∂μ) (∫⁻ x, (Q x).ub ∂μ) ⦄ μ ⦃ Q; E ⦄ := by
  simp [triple_iff]

@[simp] theorem triple_atLeast_iff (μ : Measure α) (l : ℝ≥0∞)
    (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    ⦃ atLeast l ⦄ μ ⦃ fun x ↦ exactly (Q x); E ⦄ ↔ l ≤ ∫⁻ x, Q x ∂μ := by
  simp [triple_iff]

@[simp] theorem triple_atMost_iff (μ : Measure α) (u : ℝ≥0∞)
    (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    ⦃ atMost u ⦄ μ ⦃ fun x ↦ exactly (Q x); E ⦄ ↔ ∫⁻ x, Q x ∂μ ≤ u := by
  simp [triple_iff]

@[simp] theorem triple_exactly_iff (μ : Measure α) (c : ℝ≥0∞)
    (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    ⦃ exactly c ⦄ μ ⦃ fun x ↦ exactly (Q x); E ⦄ ↔ c = ∫⁻ x, Q x ∂μ := by
  simp [triple_iff, le_and_ge_iff]

@[simp] theorem wp_dirac (a : α) {Q : α → ExpectationBounds}
    (hQ : Measurable Q) (E : EStack⟨⟩) : wp (dirac a) Q E = Q a := by
  ext
  · simpa using lintegral_dirac' a (measurable_lb.comp hQ)
  · simpa using lintegral_dirac' a (measurable_ub.comp hQ)

@[simp] theorem wp_bind (μ : Measure α) (f : α → Measure β)
    {Q : β → ExpectationBounds} (hf : Measurable f) (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (μ.bind f) Q E = wp μ (fun a ↦ wp (f a) Q E) E := by
  ext
  · simpa using lintegral_bind hf.aemeasurable (measurable_lb.comp hQ).aemeasurable
  · simpa using lintegral_bind hf.aemeasurable (measurable_ub.comp hQ).aemeasurable

noncomputable instance :
    WPMeasurableSpaceMonad Measure ExpectationBounds EStack⟨⟩ where
  toWP _ := instWPMeasure
  measurable_wp hQ _ := by simp only [wp_eq_between_lintegrals]; fun_prop
  mPure_le_wp_mPure a _ E hQ := (wp_dirac a hQ E).symm.le
  mBind_le_wp_mBind μ f _ E hf hQ := (wp_bind μ f hf hQ E).symm.le

theorem wp_indicator (μ : Measure α) {s : Set α} (hs : MeasurableSet s) (E : EStack⟨⟩) :
    wp μ (fun a ↦ exactly (s.indicator 1 a)) E = exactly (μ s) := by
  rw [wp_exactly, lintegral_indicator_one hs]

@[simp] theorem wp_const (μ : Measure α) (c : ExpectationBounds) (E : EStack⟨⟩) :
    wp μ (fun _ ↦ c) E = between (c.lb * μ Set.univ) (c.ub * μ Set.univ) := by
  simp [wp_eq_between_lintegrals]

theorem wp_one (μ : Measure α) (E : EStack⟨⟩) :
    wp μ (fun _ ↦ exactly 1) E = exactly (μ Set.univ) := by
  simp

theorem wp_one_of_isProbabilityMeasure (μ : Measure α) [IsProbabilityMeasure μ]
    (E : EStack⟨⟩) : wp μ (fun _ ↦ exactly 1) E = exactly 1 := by
  simp

theorem isProbabilityMeasure_iff_wp_one (μ : Measure α) (E : EStack⟨⟩) :
    IsProbabilityMeasure μ ↔ wp μ (fun _ ↦ exactly 1) E = exactly 1 := by
  simp [ExpectationBounds.ext_iff, isProbabilityMeasure_iff]

theorem isProbabilityMeasure_iff_triple_one (μ : Measure α) (E : EStack⟨⟩) :
    IsProbabilityMeasure μ ↔ ⦃ exactly 1 ⦄ μ ⦃ fun _ ↦ exactly 1; E ⦄ := by
  simp [triple_exactly_iff, isProbabilityMeasure_iff, eq_comm]

theorem isProbabilityMeasure_iff_triple_atLeast_one (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    (E : EStack⟨⟩) : IsProbabilityMeasure μ ↔ ⦃ atLeast 1 ⦄ μ ⦃ fun _ ↦ exactly 1; E ⦄ := by
  rw [isProbabilityMeasure_iff, triple_atLeast_iff, lintegral_one]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm hμ h⟩

theorem eq_of_forall_triple {μ ν : Measure α}
    (h : ∀ Q : α → ℝ≥0∞, Measurable Q →
      ⦃ exactly (∫⁻ x, Q x ∂ν) ⦄ μ ⦃ fun x ↦ exactly (Q x) ⦄) : μ = ν := by
  apply ext_of_lintegral
  intro Q hQ
  simpa [triple_exactly_iff, eq_comm] using h Q hQ

theorem eq_of_forall_triple_atLeast {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ Q : α → ℝ≥0∞, Measurable Q →
      ⦃ atLeast (∫⁻ x, Q x ∂ν) ⦄ μ ⦃ fun x ↦ exactly (Q x) ⦄) : μ = ν := by
  apply (eq_of_le_of_isProbabilityMeasure ?_).symm
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simpa [hs] using h (s.indicator 1) (measurable_const.indicator hs)

theorem eq_of_forall_triple_atMost {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ Q : α → ℝ≥0∞, Measurable Q →
      ⦃ atMost (∫⁻ x, Q x ∂ν) ⦄ μ ⦃ fun x ↦ exactly (Q x) ⦄) : μ = ν := by
  apply eq_of_le_of_isProbabilityMeasure
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simpa [hs] using h (s.indicator 1) (measurable_const.indicator hs)

section Loop

open Filter Std.Internal Assertion
open scoped NNReal

variable {f : α → Measure (ForInStep α)}

theorem wp_loop_eq_tsum (f : α → Measure (ForInStep α)) (b : α)
    (Q : α → ExpectationBounds) (E : EStack⟨⟩) :
    wp (loop f b) Q E =
      between (∑' n, (wp (loopExit f n b) Q E).lb) (∑' n, (wp (loopExit f n b) Q E).ub) := by
  simp [wp_eq_between_lintegrals, loop]

theorem wp_loop (hf : Measurable f) (b : α)
    {Q : α → ExpectationBounds} (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (loop f b) Q E = wp (f b) (fun t ↦ match t with
      | .done a => Q a
      | .yield a => wp (loop f a) Q E) E := by
  ext <;> simp only [lb_wp, ub_wp]
  all_goals
    rw [lintegral_loop hf b (by fun_prop)]
    exact lintegral_congr fun t ↦ by cases t <;> simp

theorem lintegral_loop_le (V Q : α → ℝ≥0∞) (hf : Measurable f) (hQ : Measurable Q)
    (step : ∀ b, ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => V a) ∂f b ≤ V b) (b : α) :
    ∫⁻ a, Q a ∂loop f b ≤ V b := by
  apply le_of_tendsto' (tendsto_lintegral_loopUpTo f b Q)
  intro n
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [lintegral_loopUpTo_succ hf n b hQ]
    refine (lintegral_mono (fun t ↦ ?_)).trans (step b)
    cases t <;> simp [ih]

theorem le_lintegral_loopUpTo_add_loopContinue_of_le (I Q R : α → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ b, I b ≤ R b)
    (step : ∀ b, I b ≤ ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => I a) ∂f b) (n : ℕ) (b : α) :
    I b ≤ (∫⁻ a, Q a ∂loopUpTo f n b) + ∫⁻ a, R a ∂loopContinue f n b := by
  induction n generalizing b with
  | zero => simp [lintegral_dirac' _ hR, hIR]
  | succ n ih =>
    grw [step b, lintegral_loopUpTo_succ hf n b hQ, lintegral_loopContinue_succ hf n b hR,
      ← lintegral_add_left (by fun_prop)]
    gcongr with t
    cases t <;> simp [ih]

theorem le_lintegral_loopUpTo_add_loopContinue (I Q : α → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (hI : Measurable I)
    (step : ∀ b, I b ≤ ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => I a) ∂f b) (n : ℕ) (b : α) :
    I b ≤ (∫⁻ a, Q a ∂loopUpTo f n b) + ∫⁻ a, I a ∂loopContinue f n b :=
  le_lintegral_loopUpTo_add_loopContinue_of_le I Q I hf hQ hI (fun _ ↦ le_rfl) step n b

theorem le_lintegral_loop_of_tendsto (I Q : α → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (hI : Measurable I)
    (step : ∀ b, I b ≤ ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => I a) ∂f b) (b : α)
    (htail : Tendsto (fun n ↦ ∫⁻ a, I a ∂loopContinue f n b) atTop (𝓝 0)) :
    I b ≤ ∫⁻ a, Q a ∂loop f b := by
  have hlim := (tendsto_lintegral_loopUpTo f b Q).add htail
  simp only [add_zero] at hlim
  exact ge_of_tendsto' hlim
    (fun n ↦ le_lintegral_loopUpTo_add_loopContinue I Q hf hQ hI step n b)

theorem le_lintegral_loopUpTo_add_loopContinue_of_bounded (I Q : α → ℝ≥0∞) (C : ℝ≥0)
    (hf : Measurable f) (hQ : Measurable Q) (hbound : ∀ b, I b ≤ C)
    (step : ∀ b, I b ≤ ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => I a) ∂f b) (n : ℕ) (b : α) :
    I b ≤ (∫⁻ a, Q a ∂loopUpTo f n b) + C * loopContinue f n b Set.univ := by
  simpa using le_lintegral_loopUpTo_add_loopContinue_of_le I Q (fun _ ↦ C)
    hf hQ measurable_const hbound step n b

theorem le_lintegral_loop_of_bounded (I Q : α → ℝ≥0∞) (C : ℝ≥0)
    (hf : Measurable f) (hQ : Measurable Q) (hbound : ∀ b, I b ≤ C)
    (step : ∀ b, I b ≤ ∫⁻ t, (match t with
      | .done a => Q a
      | .yield a => I a) ∂f b) (b : α)
    (htail : Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0)) :
    I b ≤ ∫⁻ a, Q a ∂loop f b := by
  have hlim := (tendsto_lintegral_loopUpTo f b Q).add
    (ENNReal.Tendsto.const_mul htail (a := C) (Or.inr ENNReal.coe_ne_top))
  simp only [mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim
    (fun n ↦ le_lintegral_loopUpTo_add_loopContinue_of_bounded I Q C hf hQ hbound step n b)

theorem le_wp_loop_of_tendsto_lintegral (I Q : α → ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hI : Measurable (fun a ↦ (I a).lb))
    (step : ∀ b, I b ⊑ wp (f b) (fun t ↦ match t with
      | .done a => Q a
      | .yield a => I a) E) (b : α)
    (htail : Tendsto (fun n ↦ ∫⁻ a, (I a).lb ∂loopContinue f n b) atTop (𝓝 0)) :
    I b ⊑ wp (loop f b) Q E := by
  simp only [rel_iff, lb_wp, ub_wp] at step ⊢
  constructor
  · refine le_lintegral_loop_of_tendsto _ _ hf (measurable_lb.comp hQ) hI ?_ b htail
    intro a
    exact (step a).1.trans_eq (lintegral_congr fun t ↦ by cases t <;> rfl)
  · refine lintegral_loop_le (fun a ↦ (I a).ub) _ hf (measurable_ub.comp hQ) ?_ b
    intro a
    exact (lintegral_congr fun t ↦ by cases t <;> rfl).le.trans (step a).2

theorem le_wp_loop_of_tendsto (I Q : α → ExpectationBounds) (C : ℝ≥0) (E : EStack⟨⟩)
    (hf : Measurable f) (hQ : Measurable Q) (hbound : ∀ b, (I b).lb ≤ C)
    (step : ∀ b, I b ⊑ wp (f b) (fun t ↦ match t with
      | .done a => Q a
      | .yield a => I a) E) (b : α)
    (htail : Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0)) :
    I b ⊑ wp (loop f b) Q E := by
  simp only [rel_iff, lb_wp, ub_wp] at step ⊢
  constructor
  · refine le_lintegral_loop_of_bounded _ _ C hf (measurable_lb.comp hQ) hbound ?_ b htail
    intro a
    exact (step a).1.trans_eq (lintegral_congr fun t ↦ by cases t <;> rfl)
  · refine lintegral_loop_le (fun a ↦ (I a).ub) _ hf (measurable_ub.comp hQ) ?_ b
    intro a
    exact (lintegral_congr fun t ↦ by cases t <;> rfl).le.trans (step a).2

@[spec] theorem loop_spec (f : α → Measure (ForInStep α)) (b : α)
    (inv : WhileInvariant α ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable (inv true))
    (hinv : Measurable (fun a ↦ (inv false a).lb))
    (htail : Tendsto (fun n ↦ ∫⁻ a, (inv false a).lb ∂loopContinue f n b) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ loop f b ⦃ fun a ↦ inv true a; E ⦄ :=
  ⟨le_wp_loop_of_tendsto_lintegral _ _ E hf hpost hinv (fun a ↦ (step a).le_wp) b htail⟩

@[spec] theorem mForIn_loop_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ()))
    (hpost : Measurable (inv true)) (hinv : Measurable (fun a ↦ (inv false a).lb))
    (htail : Tendsto (fun n ↦ ∫⁻ a, (inv false a).lb ∂loopContinue (f ()) n b)
      atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ :=
  loop_spec (f ()) b inv E hf hpost hinv htail step

@[spec] theorem mForInLoop_invariant_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ()))
    (hpost : Measurable (inv true)) (hinv : Measurable (fun a ↦ (inv false a).lb))
    (htail : Tendsto (fun n ↦ ∫⁻ a, (inv false a).lb ∂loopContinue (f ()) n b)
      atTop (𝓝 0))
    (step : ∀ a, ⦃ binderNameHint a (inv false) <| inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄
      MeasureTheory.WP.mForInLoopWithInvariant l b f (WhileInvariant.mk inv)
      ⦃ fun a ↦ binderNameHint a (inv true) <| inv true a; E ⦄ :=
  loop_spec (f ()) b (WhileInvariant.mk inv) E hf hpost hinv htail step

theorem loop_spec_of_bounded (f : α → Measure (ForInStep α)) (b : α)
    (inv : WhileInvariant α ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ loop f b ⦃ fun a ↦ inv true a; E ⦄ := by
  obtain ⟨C, hC⟩ := hbound
  exact ⟨le_wp_loop_of_tendsto _ _ C E hf hpost hC (fun a ↦ (step a).le_wp) b htail⟩

theorem mForIn_loop_spec_of_bounded (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ())) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue (f ()) n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ :=
  loop_spec_of_bounded (f ()) b inv E hf hpost hbound htail step

theorem mForInLoop_invariant_spec_of_bounded (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ())) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue (f ()) n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, ⦃ binderNameHint a (inv false) <| inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄
      MeasureTheory.WP.mForInLoopWithInvariant l b f (WhileInvariant.mk inv)
      ⦃ fun a ↦ binderNameHint a (inv true) <| inv true a; E ⦄ :=
  loop_spec_of_bounded (f ()) b (WhileInvariant.mk inv) E hf hpost hbound htail step

end Loop

end MeasureTheory.Measure
