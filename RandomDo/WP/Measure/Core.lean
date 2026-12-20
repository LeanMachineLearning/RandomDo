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

The `mRepeatM` rule is proved from finite approximations. The rules for `while` and `repeat` use
the same proof, with `.yield` for continuation and `.done` for exit. The upper bound holds for
every finite approximation and passes to the limit, even for a nonmeasurable upper payoff.
For the lower bound, the approximation also includes the expected invariant on runs still
continuing. This residual expectation must tend to zero. For an upper-only invariant it is
already zero, so this condition simplifies away even if the loop does not terminate.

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

theorem _root_.MeasurableEmbedding.wp_map {g : α → β} (hg : MeasurableEmbedding g)
    (μ : Measure α) (Q : β → ExpectationBounds) (E : EStack⟨⟩) :
    wp (μ.map g) Q E = wp μ (fun a ↦ Q (g a)) E := by
  simp [wp_eq_between_lintegrals, hg.lintegral_map]

noncomputable instance : MeasurableSpaceMonadicWP Measure ExpectationBounds EStack⟨⟩ where
  toWP _ := instWPMeasure

open Lean.Order (PredTrans) in
instance : MeasurableSpaceMonadicWP.IsDistrib Measure where
  measurable_wp hQ _ := by simp only [wp_eq_between_lintegrals]; fun_prop
  trans_mPure a := by
    funext ⟨Q, hQ⟩ E
    simp [PredTrans.apply_Pure_pure, mPure, hQ]
  trans_mBind μ f hf := by
    funext ⟨Q, hQ⟩ E
    simp [PredTrans.apply_Bind_bind, mBind, hf, hQ]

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

section RepeatM

universe u

variable {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] {f : α → Measure (α ⊕ β)}

theorem le_lintegral_repeatMUpTo_add_repeatMContinue (I : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (R : α → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ a, I a ≤ R a)
    (step : ∀ a, I a ≤ ∫⁻ t, Sum.elim I Q t ∂f a) (n : ℕ) (a : α) :
    I a ≤ (∫⁻ b, Q b ∂repeatMUpTo f n a) + ∫⁻ x, R x ∂repeatMContinue f n a := by
  induction n generalizing a with
  | zero => simp [lintegral_dirac' _ hR, hIR]
  | succ n ih =>
    grw [step a, lintegral_repeatMUpTo_succ hf n a hQ, lintegral_repeatMContinue_succ hf n a hR,
      ← lintegral_add_left (by fun_prop)]
    gcongr with t
    cases t <;> simp [ih]

variable [Nonempty β]

theorem wp_mRepeatM_eq_tsum (f : α → Measure (α ⊕ β)) (a : α)
    (Q : β → ExpectationBounds) (E : EStack⟨⟩) :
    wp (mRepeatM f a) Q E =
      between (∑' n, (wp (repeatMExit f n a) Q E).lb) (∑' n, (wp (repeatMExit f n a) Q E).ub) := by
  simp [wp_eq_between_lintegrals, mRepeatM_eq_sum]

theorem wp_mRepeatM (hf : Measurable f) (a : α)
    {Q : β → ExpectationBounds} (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (mRepeatM f a) Q E =
      wp (f a) (Sum.elim (fun a' ↦ wp (mRepeatM f a') Q E) Q) E := by
  rw [LawfulMeasurableSpaceLoop.mRepeatM_eq hf a, mRepeatM.body, mBind_def,
    wp_bind _ _ (by fun_prop) hQ]
  refine congrArg (fun post ↦ wp (f a) post E) (funext fun t ↦ ?_)
  cases t <;> simp [mPure, hQ]

theorem lintegral_mRepeatM_le (V : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (hf : Measurable f)
    (step : ∀ a, ∫⁻ t, Sum.elim V Q t ∂f a ≤ V a) (a : α) :
    ∫⁻ b, Q b ∂mRepeatM f a ≤ V a := by
  obtain ⟨q, hq, hle, heq⟩ := exists_measurable_le_lintegral_eq (mRepeatM f a) Q
  rw [heq]
  clear heq
  apply le_of_tendsto' (tendsto_lintegral_repeatMUpTo f a q)
  intro n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [lintegral_repeatMUpTo_succ hf n a hq]
    refine (lintegral_mono (fun t ↦ ?_)).trans (step a)
    cases t <;> simp [ih, hle _]

theorem le_lintegral_mRepeatM_of_tendsto (I : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (R : α → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ a, I a ≤ R a)
    (step : ∀ a, I a ≤ ∫⁻ t, Sum.elim I Q t ∂f a) (a : α)
    (htail : Tendsto (fun n ↦ ∫⁻ x, R x ∂repeatMContinue f n a) atTop (𝓝 0)) :
    I a ≤ ∫⁻ b, Q b ∂mRepeatM f a := by
  have hlim := (tendsto_lintegral_repeatMUpTo f a Q).add htail
  simp only [add_zero] at hlim
  exact ge_of_tendsto' hlim
    (fun n ↦ le_lintegral_repeatMUpTo_add_repeatMContinue I Q R hf hQ hR hIR step n a)

theorem le_wp_mRepeatM_of_tendsto (inv : RepeatInvariant α β ExpectationBounds) (R : α → ℝ≥0∞)
    (E : EStack⟨⟩) (hf : Measurable f) (hpost : Measurable fun b ↦ (inv (.inr b)).lb)
    (hR : Measurable R) (hbound : ∀ a, (inv (.inl a)).lb ≤ R a)
    (step : ∀ a, inv (.inl a) ⊑ wp (f a) (fun t ↦ inv t) E) (a : α)
    (htail : Tendsto (fun n ↦ ∫⁻ x, R x ∂repeatMContinue f n a) atTop (𝓝 0)) :
    inv (.inl a) ⊑ wp (mRepeatM f a) (fun b ↦ inv (.inr b)) E := by
  simp only [rel_iff, lb_wp, ub_wp] at step ⊢
  constructor
  · refine le_lintegral_mRepeatM_of_tendsto _ _ R hf hpost hR hbound ?_ a htail
    intro x
    exact (step x).1.trans_eq (lintegral_congr fun t ↦ by cases t <;> rfl)
  · refine lintegral_mRepeatM_le (fun x ↦ (inv (.inl x)).ub) _ hf ?_ a
    intro x
    exact (lintegral_congr fun t ↦ by cases t <;> rfl).le.trans (step x).2

@[spec low + 10] theorem mRepeatM_spec (f : α → Measure (α ⊕ β)) (a : α)
    (inv : RepeatInvariant α β ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable fun b ↦ (inv (.inr b)).lb)
    (hinv : Measurable fun x ↦ (inv (.inl x)).lb)
    (htail : Tendsto (fun n ↦ ∫⁻ x, (inv (.inl x)).lb ∂repeatMContinue f n a) atTop (𝓝 0))
    (step : ∀ x, ⦃ inv (.inl x) ⦄ f x ⦃ fun t ↦ inv t; E ⦄) :
    ⦃ inv (.inl a) ⦄ mRepeatM f a ⦃ fun b ↦ inv (.inr b); E ⦄ :=
  ⟨le_wp_mRepeatM_of_tendsto inv _ E hf hpost hinv (fun _ ↦ le_rfl) (fun x ↦ (step x).le_wp)
    a htail⟩

theorem mRepeatM_spec_of_bounded (f : α → Measure (α ⊕ β)) (a : α)
    (inv : RepeatInvariant α β ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable fun b ↦ (inv (.inr b)).lb)
    (hbound : ∃ C : ℝ≥0, ∀ x, (inv (.inl x)).lb ≤ C)
    (htail : Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 0))
    (step : ∀ x, ⦃ inv (.inl x) ⦄ f x ⦃ fun t ↦ inv t; E ⦄) :
    ⦃ inv (.inl a) ⦄ mRepeatM f a ⦃ fun b ↦ inv (.inr b); E ⦄ := by
  obtain ⟨C, hC⟩ := hbound
  refine ⟨le_wp_mRepeatM_of_tendsto inv (fun _ ↦ C) E hf hpost measurable_const hC
    (fun x ↦ (step x).le_wp) a ?_⟩
  simpa using ENNReal.Tendsto.const_mul htail (a := C) (Or.inr ENNReal.coe_ne_top)

end RepeatM

theorem wp_mForIn_step (f : α → Measure (ForInStep α)) (a : α)
    (Q : α ⊕ α → ExpectationBounds) (E : EStack⟨⟩) :
    wp (Lean.Loop.mForIn.step f a) Q E =
      wp (f a) (fun t ↦ match t with
        | .done x => Q (.inr x)
        | .yield x => Q (.inl x)) E := by
  rw [mForIn_step_eq_map, (MeasurableEquiv.forInStepEquivSum α).measurableEmbedding.wp_map]
  congr
  funext t
  cases t <;> rfl

@[spec low + 10] theorem loop_spec (f : α → Measure (ForInStep α)) (b : α)
    (inv : WhileInvariant α ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable f) (hpost : Measurable fun a ↦ (inv true a).lb)
    (hinv : Measurable fun a ↦ (inv false a).lb)
    (htail : Tendsto (fun n ↦ ∫⁻ a, (inv false a).lb ∂loopContinue f n b) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ loop f b ⦃ fun a ↦ inv true a; E ⦄ := by
  have : Nonempty α := ⟨b⟩
  refine mRepeatM_spec _ b inv.toRepeatInvariant E (measurable_mForIn_step hf) hpost hinv htail ?_
  simpa [Triple.iff, wp_mForIn_step] using step

@[spec low + 10] theorem mForIn_loop_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ()))
    (hpost : Measurable fun a ↦ (inv true a).lb) (hinv : Measurable fun a ↦ (inv false a).lb)
    (htail : Tendsto (fun n ↦ ∫⁻ a, (inv false a).lb ∂loopContinue (f ()) n b)
      atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ :=
  loop_spec (f ()) b inv E hf hpost hinv htail step

@[spec low + 10] theorem mForInLoopWithInvariant_spec (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ()))
    (hpost : Measurable fun a ↦ (inv true a).lb) (hinv : Measurable fun a ↦ (inv false a).lb)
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
    (hf : Measurable f) (hpost : Measurable fun a ↦ (inv true a).lb)
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ loop f b ⦃ fun a ↦ inv true a; E ⦄ := by
  have : Nonempty α := ⟨b⟩
  refine mRepeatM_spec_of_bounded _ b inv.toRepeatInvariant E (measurable_mForIn_step hf) hpost
    hbound htail ?_
  simpa [Triple.iff, wp_mForIn_step] using step

theorem mForIn_loop_spec_of_bounded (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ())) (hpost : Measurable fun a ↦ (inv true a).lb)
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue (f ()) n b Set.univ) atTop (𝓝 0))
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ :=
  loop_spec_of_bounded (f ()) b inv E hf hpost hbound htail step

theorem mForInLoopWithInvariant_spec_of_bounded (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : Bool → α → ExpectationBounds)
    (E : EStack⟨⟩) (hf : Measurable (f ())) (hpost : Measurable fun a ↦ (inv true a).lb)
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

open MeasurableSpaceMonadicWP (measurable_wp)

universe u

variable {ω δ σ : Type u} [MeasurableSpace ω] [MeasurableSpace δ] [MeasurableSpace σ]
  {l : Lean.Loop} {init : σ} {f : Unit → Option ω × σ → Measure (ForInStep (Option ω × σ))}
  {kRet : Option ω × σ → ω → Measure δ} {k : Option ω × σ → Measure δ}
  {post : δ → ExpectationBounds}

@[spec high] theorem mForIn_loop_earlyReturn_spec
    (inv : WhileInvariant σ ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable fun b ↦ (inv true b).lb)
    (hkRet : Measurable fun p : ω × σ ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (hlb : Measurable fun b ↦ (inv false b).lb)
    (htail : Tendsto (fun n ↦ ∫⁻ s, if s.1.isSome then 0 else (inv false s.2).lb
      ∂loopContinue (f ()) n (none, init)) atTop (𝓝 0))
    (step : ∀ b, ⦃ inv false b ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
        | .yield (none, b') => inv false b'
        | .done (none, b') => inv true b'
        | .done (some x, b') => wp (kRet (some x, b') x) post E
        | .yield (some _, _) => Lean.Order.bot; E ⦄)
    (exit : ∀ b, ⦃ inv true b ⦄ k (none, b) ⦃ post; E ⦄) :
    ⦃ inv false init ⦄
      (mForIn l (none, init) f >>=ₘ fun s ↦
        Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; E ⦄ := by
  apply Triple.mForIn_loop_earlyReturn inv hkRet hk hpost exit
  intro inv'
  refine mForIn_loop_spec l _ f inv' E hf ?_ ?_ ?_ ?_
  · exact measurable_fun_option_prod hinv (measurable_lb.comp ((measurable_wp hpost E).comp hkRet))
  · exact measurable_fun_option_prod hlb (by simp [inv'])
  · refine htail.congr' (Eventually.of_forall fun n ↦ lintegral_congr ?_)
    rintro ⟨_ | x, b⟩ <;> simp [inv']
  · rintro ⟨_ | x, b⟩
    · refine ⟨Triple.entails_wp_of_post (step b) ?_⟩
      rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> exact Lean.Order.PartialOrder.rel_refl
    · exact ⟨Lean.Order.bot_le _⟩

@[spec high] theorem mForInLoopWithInvariant_earlyReturn_spec
    (inv : Bool → Option ω × σ → ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable fun b ↦ (inv true (none, b)).lb)
    (hkRet : Measurable fun p : ω × σ ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (hlb : Measurable fun b ↦ (inv false (none, b)).lb)
    (htail : Tendsto (fun n ↦ ∫⁻ s, if s.1.isSome then 0 else (inv false (none, s.2)).lb
      ∂loopContinue (f ()) n (none, init)) atTop (𝓝 0))
    (step : ∀ b, ⦃ inv false (none, b) ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
        | .yield (none, b') => inv false (none, b')
        | .done (none, b') => inv true (none, b')
        | .done (some x, b') => wp (kRet (some x, b') x) post E
        | .yield (some _, _) => Lean.Order.bot; E ⦄)
    (exit : ∀ b, ⦃ inv true (none, b) ⦄ k (none, b) ⦃ post; E ⦄) :
    ⦃ inv false (none, init) ⦄
      (mForInLoopWithInvariant l (none, init) f (WhileInvariant.mk inv) >>=ₘ fun s ↦
        Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; E ⦄ :=
  mForIn_loop_earlyReturn_spec (WhileInvariant.mk fun exit b ↦ inv exit (none, b)) E
    hf hinv hkRet hk hpost hlb htail step exit

theorem mForIn_loop_earlyReturn_spec_of_bounded
    (inv : WhileInvariant σ ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable fun b ↦ (inv true b).lb)
    (hkRet : Measurable fun p : ω × σ ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (hbound : ∃ C : ℝ≥0, ∀ b, (inv false b).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue (f ()) n (none, init) Set.univ) atTop (𝓝 0))
    (step : ∀ b, ⦃ inv false b ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
        | .yield (none, b') => inv false b'
        | .done (none, b') => inv true b'
        | .done (some x, b') => wp (kRet (some x, b') x) post E
        | .yield (some _, _) => Lean.Order.bot; E ⦄)
    (exit : ∀ b, ⦃ inv true b ⦄ k (none, b) ⦃ post; E ⦄) :
    ⦃ inv false init ⦄
      (mForIn l (none, init) f >>=ₘ fun s ↦
        Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; E ⦄ := by
  apply Triple.mForIn_loop_earlyReturn inv hkRet hk hpost exit
  intro inv'
  refine mForIn_loop_spec_of_bounded l _ f inv' E hf ?_ ?_ htail ?_
  · exact measurable_fun_option_prod hinv (measurable_lb.comp ((measurable_wp hpost E).comp hkRet))
  · obtain ⟨C, hC⟩ := hbound
    refine ⟨C, ?_⟩
    rintro ⟨_ | x, b⟩
    · exact hC b
    · simp [inv']
  · rintro ⟨_ | x, b⟩
    · refine ⟨Triple.entails_wp_of_post (step b) ?_⟩
      rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> exact Lean.Order.PartialOrder.rel_refl
    · exact ⟨Lean.Order.bot_le _⟩

theorem mForInLoopWithInvariant_earlyReturn_spec_of_bounded
    (inv : Bool → Option ω × σ → ExpectationBounds) (E : EStack⟨⟩)
    (hf : Measurable (f ())) (hinv : Measurable fun b ↦ (inv true (none, b)).lb)
    (hkRet : Measurable fun p : ω × σ ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (hbound : ∃ C : ℝ≥0, ∀ b, (inv false (none, b)).lb ≤ C)
    (htail : Tendsto (fun n ↦ loopContinue (f ()) n (none, init) Set.univ) atTop (𝓝 0))
    (step : ∀ b, ⦃ inv false (none, b) ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
        | .yield (none, b') => inv false (none, b')
        | .done (none, b') => inv true (none, b')
        | .done (some x, b') => wp (kRet (some x, b') x) post E
        | .yield (some _, _) => Lean.Order.bot; E ⦄)
    (exit : ∀ b, ⦃ inv true (none, b) ⦄ k (none, b) ⦃ post; E ⦄) :
    ⦃ inv false (none, init) ⦄
      (mForInLoopWithInvariant l (none, init) f (WhileInvariant.mk inv) >>=ₘ fun s ↦
        Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; E ⦄ :=
  mForIn_loop_earlyReturn_spec_of_bounded (WhileInvariant.mk fun exit b ↦ inv exit (none, b)) E
    hf hinv hkRet hk hpost hbound htail step exit

end Loop

end MeasureTheory.Measure
