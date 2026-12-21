/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.Utils.MeasureTheory.Integral.Lebesgue.Basic
public import RandomDo.Utils.MeasureTheory.Measure.GiryMonad
public import RandomDo.MeasurableSpaceMonad.ForIn

import RandomDo.RDo.Core
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions

/-!
# The measurable space monad `Measure`

This file defines the `MeasurableSpaceMonad` instance for `Measure` based on the Giry monad
on the category of measurable spaces. It also provides its `LawfulMeasurableSpaceMonad` instance.
Most of the file is dedicated to defining its `MeasurableSpaceLoop` instance and surrounding API,
which gives a `Measure` interpretation for unbounded loops (`while` or `repeat` in `rdo` notation).

## Main definitions

* `Measure.repeatMExit f n`: the measure of the results returned after exactly `n` continuations.
* `Measure.repeatMUpTo f n`: the measure of the results returned within `n` steps.
* `Measure.repeatMContinue f n`: the measure of the states still in the loop after `n` steps.
* `Measure.loop`: the measure of the output of loop runs that terminate.
* `Measure.loopExit` and `Measure.loopContinue`: the measures of exiting and continuing runs
  for `while` and `repeat` loops with a `ForInStep` body.

## Implementation details

The `MeasurableSpaceLoop` instance for `Measure` defines `mRepeatM` by summing `Measure.repeatMExit`
over all possible exit times. For `while` and `repeat`, this gives `Measure.loop`, which is the
measure of the output of loop runs that terminate. This means that it is always defined, but
in a probabilistic interpretation (where each step is a probability measure) the total mass
of the resulting measure is the probability that the loop terminates, and the complement is the
probability that the loop does not terminate.

## References

* Dexter Kozen,
  [*Semantics of probabilistic programs*](https://doi.org/10.1016/0022-0000(81)90036-2),
  *Journal of Computer and System Sciences* **22** (3), 328–350 (1981).
-/

@[expose] public section

open Filter
open scoped ENNReal Topology

universe u

namespace MeasureTheory

@[simps]
noncomputable instance : MeasurableSpaceMonad Measure where
  mPure := Measure.dirac
  mBind := Measure.bind

instance : LawfulMeasurableSpaceMonad Measure where
  mMap_const := by simp [mMapConst, mMap]
  id_mMap μ := by simp [mMap]
  measurable_mPure := @Measure.measurable_dirac
  measurable_mBind := Measure.measurable_bind'
  mBind_mPure_comp _ _ := rfl
  mPure_mBind x _ hf := Measure.dirac_bind hf x
  mBind_assoc _ _ _ hf hg := Measure.bind_bind hf.aemeasurable hg.aemeasurable

theorem Measure.mMap_eq_map {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : Measure α) :
    f <$>ₘ μ = μ.map f :=
  Measure.bind_dirac_eq_map μ hf

instance {σ : Type*} [MeasurableSpace σ] [MeasurableSingletonClass σ] :
    LawfulBindProd Measure σ where
  mBind_mMap_prodMk _ s _ _ := by
    rw [Measure.mMap_eq_map (by fun_prop)]
    exact (measurableEmbedding_prod_mk_right s).bind_map

instance {α : Type*} [MeasurableSpace α] (a : α) : IsProbabilityMeasure (mPure a : Measure α) :=
  inferInstanceAs <| IsProbabilityMeasure (Measure.dirac a)

namespace Measure

section

variable {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- The measure of the results of `mRepeatM f` after exactly `n` continuations. -/
noncomputable def repeatMExit (f : α → Measure (α ⊕ β)) : ℕ → α → Measure β
  | 0 => fun a ↦ f a >>=ₘ Sum.elim 0 mPure
  | n + 1 => fun a ↦ f a >>=ₘ Sum.elim (repeatMExit f n) 0

@[fun_prop] theorem measurable_repeatMExit {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) : Measurable (repeatMExit f n) := by
  induction n <;> unfold repeatMExit <;> fun_prop

noncomputable instance : MeasurableSpaceLoop Measure where
  mRepeatM f a := sum fun n ↦ repeatMExit f n a

theorem mRepeatM_eq_sum [Nonempty β] (f : α → Measure (α ⊕ β)) (a : α) :
    mRepeatM f a = sum fun n ↦ repeatMExit f n a := rfl

@[fun_prop] theorem measurable_mRepeatM [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    Measurable (mRepeatM f) :=
  measurable_sum.comp (Measurable.of_eval fun n ↦ measurable_repeatMExit hf n)

theorem monotoneOn_mRepeatM_body (f : α → Measure (α ⊕ β)) :
    MonotoneOn (mRepeatM.body f) {g | Measurable g} := by
  intro g (hg : Measurable g) g' (hg' : Measurable g') h a
  refine le_iff.mpr fun s hs ↦ ?_
  simp (disch := apply Measurable.aemeasurable; fun_prop) only
    [mRepeatM.body, mBind, mPure, bind_apply hs]
  exact lintegral_mono fun t ↦ by cases t <;> simp [h _ s]

theorem mRepeatM_body_mRepeatM [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    mRepeatM.body f (mRepeatM f) = mRepeatM f := by
  ext a s hs
  rw [mRepeatM_eq_sum, Measure.sum_apply _ hs, tsum_eq_zero_add' CompleteLattice.summable]
  simp (disch := apply Measurable.aemeasurable; fun_prop) only
    [mRepeatM.body, repeatMExit, mBind_def, bind_apply hs]
  rw [← lintegral_tsum (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [mRepeatM_eq_sum, hs]

instance : LawfulMeasurableSpaceLoop Measure where
  mRepeatM_eq hf _ a := (congrFun (mRepeatM_body_mRepeatM hf) a).symm

theorem lintegral_mRepeatM_body {f : α → Measure (α ⊕ β)} {g : α → Measure β}
    (hg : Measurable g) (a : α) {Q : β → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ b, Q b ∂mRepeatM.body f g a =
      ∫⁻ t, Sum.elim (fun a' ↦ ∫⁻ b, Q b ∂g a') Q t ∂f a := by
  rw [mRepeatM.body, mBind_def,
    lintegral_bind (Measurable.aemeasurable (by fun_prop)) hQ.aemeasurable]
  exact lintegral_congr fun t ↦ by cases t <;> simp [mPure, lintegral_dirac' _ hQ]

theorem lintegral_mRepeatM [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (a : α) {Q : β → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ b, Q b ∂mRepeatM f a =
      ∫⁻ t, Sum.elim (fun a' ↦ ∫⁻ b, Q b ∂mRepeatM f a') Q t ∂f a := by
  rw [LawfulMeasurableSpaceLoop.mRepeatM_eq hf (measurable_mRepeatM hf) a,
    lintegral_mRepeatM_body (measurable_mRepeatM hf) a hQ]

/-- The measure of the results returned by `mRepeatM f` within the first `n` steps. -/
noncomputable def repeatMUpTo (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) : Measure β :=
  ∑ k ∈ Finset.range n, repeatMExit f k a

@[simp] theorem repeatMUpTo_zero (f : α → Measure (α ⊕ β)) (a : α) :
    repeatMUpTo f 0 a = 0 := by
  simp [repeatMUpTo]

theorem repeatMUpTo_succ_eq_add (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) :
    repeatMUpTo f (n + 1) a = repeatMUpTo f n a + repeatMExit f n a := by
  simp [repeatMUpTo, Finset.sum_range_succ]

theorem repeatMUpTo_apply (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) (s : Set β) :
    repeatMUpTo f n a s = ∑ k ∈ Finset.range n, repeatMExit f k a s := by
  simp [repeatMUpTo]

theorem lintegral_repeatMUpTo (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) (Q : β → ℝ≥0∞) :
    ∫⁻ b, Q b ∂repeatMUpTo f n a = ∑ k ∈ Finset.range n, ∫⁻ b, Q b ∂repeatMExit f k a :=
  lintegral_finsetSum_measure _ _ _

theorem monotone_repeatMUpTo (f : α → Measure (α ⊕ β)) (a : α) :
    Monotone (fun n ↦ repeatMUpTo f n a) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [repeatMUpTo_succ_eq_add]
    exact Measure.le_add_right le_rfl

@[fun_prop] theorem measurable_repeatMUpTo {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) : Measurable (repeatMUpTo f n) := by
  fun_prop [repeatMUpTo]

theorem repeatMUpTo_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f) (n : ℕ) (a : α) :
    repeatMUpTo f (n + 1) a = mRepeatM.body f (repeatMUpTo f n) a := by
  ext s hs
  simp only [repeatMUpTo_apply, Finset.sum_range_succ', repeatMExit, mRepeatM.body, mBind, mPure]
  simp (disch := apply Measurable.aemeasurable; fun_prop) only [bind_apply hs]
  rw [← lintegral_finsetSum _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [repeatMUpTo_apply, hs]

theorem lintegral_repeatMUpTo_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) {Q : β → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ b, Q b ∂repeatMUpTo f (n + 1) a =
      ∫⁻ t, Sum.elim (fun a' ↦ ∫⁻ b, Q b ∂repeatMUpTo f n a') Q t ∂f a := by
  rw [repeatMUpTo_succ hf, lintegral_mRepeatM_body (measurable_repeatMUpTo hf n) a hQ]

theorem repeatMUpTo_eq_iterate {f : α → Measure (α ⊕ β)} (hf : Measurable f) (n : ℕ) :
    repeatMUpTo f n = (mRepeatM.body f)^[n] 0 := by
  induction n with
  | zero => exact funext (repeatMUpTo_zero f)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    exact funext (repeatMUpTo_succ hf n)

section

variable [Nonempty β]

theorem repeatMUpTo_le_mRepeatM (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) :
    repeatMUpTo f n a ≤ mRepeatM f a := by
  refine le_iff.mpr fun s hs ↦ ?_
  rw [repeatMUpTo_apply, mRepeatM_eq_sum, Measure.sum_apply _ hs]
  exact sum_le_tsum _

theorem mRepeatM_eq_iSup_repeatMUpTo (f : α → Measure (α ⊕ β)) (a : α) :
    mRepeatM f a = ⨆ n, repeatMUpTo f n a := by
  refine le_antisymm (fun s ↦ ?_) (iSup_le fun n ↦ repeatMUpTo_le_mRepeatM f n a)
  simp only [mRepeatM_eq_sum, sum_apply_of_countable, ENNReal.tsum_eq_iSup_nat,
    ← repeatMUpTo_apply]
  grw [le_iSup (repeatMUpTo f · a), iSup_const]

theorem mRepeatM_eq_iSup_iterate {f : α → Measure (α ⊕ β)} (hf : Measurable f) (a : α) :
    mRepeatM f a = ⨆ n : ℕ, (mRepeatM.body f)^[n] 0 a := by
  simp_rw [mRepeatM_eq_iSup_repeatMUpTo, repeatMUpTo_eq_iterate hf]

theorem tendsto_repeatMUpTo_apply (f : α → Measure (α ⊕ β)) (a : α) (s : Set β) :
    Tendsto (fun n ↦ repeatMUpTo f n a s) atTop (𝓝 (mRepeatM f a s)) := by
  simp [repeatMUpTo_apply, mRepeatM_eq_sum, sum_apply_of_countable, ENNReal.tendsto_nat_tsum]

theorem tendsto_lintegral_repeatMUpTo (f : α → Measure (α ⊕ β)) (a : α) (Q : β → ℝ≥0∞) :
    Tendsto (fun n ↦ ∫⁻ b, Q b ∂repeatMUpTo f n a) atTop (𝓝 (∫⁻ b, Q b ∂mRepeatM f a)) := by
  simp [lintegral_repeatMUpTo, mRepeatM_eq_sum, lintegral_sum_measure, ENNReal.tendsto_nat_tsum]

end

theorem lintegral_mRepeatM_le {f : α → Measure (α ⊕ β)} [Nonempty β]
    (V : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (hf : Measurable f)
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

theorem mRepeatM_le_of_prefixed [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    {g : α → Measure β} (hg : Measurable g) (h : mRepeatM.body f g ≤ g) : mRepeatM f ≤ g := by
  intro a
  refine le_iff_lintegral.mpr fun Q hQ ↦ ?_
  refine lintegral_mRepeatM_le (fun x ↦ ∫⁻ b, Q b ∂g x) _ hf ?_ a
  intro x
  rw [← lintegral_mRepeatM_body hg x hQ]
  exact lintegral_mono' (h x) le_rfl

theorem mRepeatM_isLeast [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    IsLeast {g : α → Measure β | Measurable g ∧ mRepeatM.body f g = g} (mRepeatM f) :=
  ⟨⟨measurable_mRepeatM hf, mRepeatM_body_mRepeatM hf⟩,
    fun _ h ↦ mRepeatM_le_of_prefixed hf h.1 h.2.le⟩

/-- The measure of the states reached by runs that continue for at least `n` steps. -/
noncomputable def repeatMContinue (f : α → Measure (α ⊕ β)) : ℕ → α → Measure α
  | 0 => dirac
  | n + 1 => fun a ↦ f a >>=ₘ Sum.elim (repeatMContinue f n) 0

@[simp] theorem repeatMContinue_zero (f : α → Measure (α ⊕ β)) (a : α) :
    repeatMContinue f 0 a = dirac a := rfl

theorem repeatMContinue_succ (f : α → Measure (α ⊕ β)) (n : ℕ) (a : α) :
    repeatMContinue f (n + 1) a = (f a).bind (Sum.elim (repeatMContinue f n) 0) := rfl

@[fun_prop] theorem measurable_repeatMContinue {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) : Measurable (repeatMContinue f n) := by
  induction n <;> unfold repeatMContinue <;> fun_prop

theorem repeatMContinue_succ_apply {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) {s : Set α} (hs : MeasurableSet s) :
    repeatMContinue f (n + 1) a s =
      ∫⁻ t, Sum.elim (fun a' ↦ repeatMContinue f n a' s) 0 t ∂f a := by
  rw [repeatMContinue_succ, bind_apply hs (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp

theorem lintegral_repeatMContinue_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ x, Q x ∂repeatMContinue f (n + 1) a =
      ∫⁻ t, Sum.elim (fun a' ↦ ∫⁻ x, Q x ∂repeatMContinue f n a') 0 t ∂f a := by
  rw [repeatMContinue_succ, lintegral_bind (by fun_prop) hQ.aemeasurable]
  exact lintegral_congr fun t ↦ by cases t <;> simp

theorem le_lintegral_repeatMUpTo_add_repeatMContinue {f : α → Measure (α ⊕ β)}
    (I : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (R : α → ℝ≥0∞) (hf : Measurable f)
    (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ a, I a ≤ R a)
    (step : ∀ a, I a ≤ ∫⁻ t, Sum.elim I Q t ∂f a) (n : ℕ) (a : α) :
    I a ≤ (∫⁻ b, Q b ∂repeatMUpTo f n a) + ∫⁻ x, R x ∂repeatMContinue f n a := by
  induction n generalizing a with
  | zero => simp [lintegral_dirac' _ hR, hIR]
  | succ n ih =>
    grw [step a, lintegral_repeatMUpTo_succ hf n a hQ, lintegral_repeatMContinue_succ hf n a hR,
      ← lintegral_add_left (by fun_prop)]
    gcongr with t
    cases t <;> simp [ih]

theorem le_lintegral_mRepeatM_of_tendsto {f : α → Measure (α ⊕ β)} [Nonempty β]
    (I : α → ℝ≥0∞) (Q : β → ℝ≥0∞) (R : α → ℝ≥0∞) (hf : Measurable f)
    (hQ : Measurable Q) (hR : Measurable R) (hIR : ∀ a, I a ≤ R a)
    (step : ∀ a, I a ≤ ∫⁻ t, Sum.elim I Q t ∂f a) (a : α)
    (htail : Tendsto (fun n ↦ ∫⁻ x, R x ∂repeatMContinue f n a) atTop (𝓝 0)) :
    I a ≤ ∫⁻ b, Q b ∂mRepeatM f a := by
  have hlim := (tendsto_lintegral_repeatMUpTo f a Q).add htail
  simp only [add_zero] at hlim
  exact ge_of_tendsto' hlim
    (fun n ↦ le_lintegral_repeatMUpTo_add_repeatMContinue I Q R hf hQ hR hIR step n a)

theorem repeatMContinue_bind {f : α → Measure (α ⊕ β)} (hf : Measurable f) (n : ℕ) (a : α) :
    (repeatMContinue f n a).bind f =
      (repeatMExit f n a).map Sum.inr + (repeatMContinue f (n + 1) a).map Sum.inl := by
  induction n generalizing a <;>
    simp (disch := fun_prop) only [repeatMExit, mBind_def, repeatMContinue_succ,
      map_bind, ← bind_add_right]
  case zero =>
    rw [repeatMContinue_zero, dirac_bind hf]
    refine bind_dirac.symm.trans ?_
    congr 1 with (a' | b) <;> simp (disch := fun_prop) [mPure]
  case succ n ih =>
    rw [bind_bind (by fun_prop) hf.aemeasurable]
    congr 1 with (a' | b) <;> simp [ih]

theorem repeatMExit_add_repeatMContinue_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) :
    repeatMExit f n a Set.univ + repeatMContinue f (n + 1) a Set.univ =
      ∫⁻ x, f x Set.univ ∂repeatMContinue f n a := by
  simp [← bind_apply .univ hf.aemeasurable, repeatMContinue_bind hf,
    map_apply measurable_inr, map_apply measurable_inl]

theorem repeatMExit_add_repeatMContinue_succ_le {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) (hsub : ∀ᵐ x ∂repeatMContinue f n a, f x Set.univ ≤ 1) :
    repeatMExit f n a Set.univ + repeatMContinue f (n + 1) a Set.univ ≤
      repeatMContinue f n a Set.univ := by
  rw [repeatMExit_add_repeatMContinue_succ hf, ← lintegral_one]
  exact lintegral_mono_ae hsub

theorem repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) (hprob : ∀ᵐ x ∂repeatMContinue f n a, f x Set.univ = 1) :
    repeatMContinue f n a Set.univ =
      repeatMExit f n a Set.univ + repeatMContinue f (n + 1) a Set.univ := by
  rw [repeatMExit_add_repeatMContinue_succ hf, ← lintegral_one]
  exact (lintegral_congr_ae hprob).symm

theorem antitone_repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (a : α) :
    Antitone fun n ↦ repeatMContinue f n a Set.univ :=
  antitone_nat_of_succ_le fun n ↦
    le_add_self.trans (repeatMExit_add_repeatMContinue_succ_le hf n a (.of_forall hsub))

theorem repeatMUpTo_add_repeatMContinue_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) :
    repeatMUpTo f n a Set.univ + repeatMContinue f n a Set.univ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [repeatMUpTo_succ_eq_add, add_apply, add_assoc]
    grw [repeatMExit_add_repeatMContinue_succ_le hf n a (.of_forall hsub), ih]

theorem repeatMUpTo_add_repeatMContinue {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (a : α) :
    repeatMUpTo f n a Set.univ + repeatMContinue f n a Set.univ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [repeatMUpTo_succ_eq_add, add_apply, add_assoc,
      ← repeatMContinue_apply_univ hf n a (.of_forall hprob), ih]

theorem repeatMUpTo_apply_univ_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) : repeatMUpTo f n a Set.univ ≤ 1 :=
  le_self_add.trans (repeatMUpTo_add_repeatMContinue_le_one hf hsub n a)

theorem repeatMContinue_apply_univ_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) : repeatMContinue f n a Set.univ ≤ 1 :=
  le_add_self.trans (repeatMUpTo_add_repeatMContinue_le_one hf hsub n a)

theorem repeatMContinue_apply_univ_eq_sub {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (a : α) :
    repeatMContinue f n a Set.univ = 1 - repeatMUpTo f n a Set.univ := by
  apply ENNReal.eq_sub_of_add_eq
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top
      (repeatMUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n a)
  rw [add_comm, repeatMUpTo_add_repeatMContinue hf hprob]

variable [Nonempty β]

theorem mRepeatM_apply_univ_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (a : α) : mRepeatM f a Set.univ ≤ 1 := by
  apply le_of_tendsto (tendsto_repeatMUpTo_apply f a Set.univ)
  filter_upwards with n using repeatMUpTo_apply_univ_le_one hf hsub n a

theorem isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMUpTo (f : α → Measure (α ⊕ β))
    (a : α) : IsProbabilityMeasure (mRepeatM f a) ↔
      Tendsto (fun n ↦ repeatMUpTo f n a Set.univ) atTop (𝓝 1) := by
  rw [isProbabilityMeasure_iff]
  constructor
  · intro h
    simp [← h, tendsto_repeatMUpTo_apply]
  · exact tendsto_nhds_unique (tendsto_repeatMUpTo_apply f a Set.univ)

theorem tendsto_repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (a : α) :
    Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 (1 - mRepeatM f a Set.univ)) := by
  simp_rw [repeatMContinue_apply_univ_eq_sub hf hprob]
  apply ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_repeatMUpTo_apply f a Set.univ)
  exact Or.inl ENNReal.one_ne_top

theorem tendsto_repeatMContinue_apply_univ_of_isProbabilityMeasure {f : α → Measure (α ⊕ β)}
    (hf : Measurable f) (hsub : ∀ a, f a Set.univ ≤ 1) (a : α)
    [hprob : IsProbabilityMeasure (mRepeatM f a)] :
    Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 0) := by
  have hlim := (isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMUpTo f a).mp hprob
  have h n := repeatMUpTo_apply_univ_le_one hf hsub n a
  have hrem : Tendsto (fun n ↦ 1 - repeatMUpTo f n a Set.univ) atTop (𝓝 0) :=
    (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top h).mpr hlim
  refine tendsto_const_nhds.squeeze hrem (fun _ ↦ zero_le) fun n ↦ ?_
  exact ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (h n))
    (repeatMUpTo_add_repeatMContinue_le_one hf hsub n a)

theorem isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMContinue {f : α → Measure (α ⊕ β)}
    (hf : Measurable f) (hprob : ∀ a, f a Set.univ = 1) (a : α) :
    IsProbabilityMeasure (mRepeatM f a) ↔
      Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 0) := by
  simp_rw [isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMUpTo,
    repeatMContinue_apply_univ_eq_sub hf hprob]
  refine (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun n ↦ ?_)).symm
  exact repeatMUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n a

end

variable {α : Type*} [MeasurableSpace α]

theorem mForIn_step_eq_map (f : α → Measure (ForInStep α)) (a : α) :
    Lean.Loop.mForIn.step f a = (f a).map (MeasurableEquiv.forInStepEquivSum α) := by
  rw [← bind_dirac_eq_map _ (MeasurableEquiv.forInStepEquivSum α).measurable]
  exact MeasurableSpaceBind.mBind_congr fun t ↦ by cases t <;> rfl

theorem mForIn_step_bind {β : Type*} [MeasurableSpace β] (f : α → Measure (ForInStep α))
    (a : α) (g : α ⊕ α → Measure β) :
    (Lean.Loop.mForIn.step f a).bind g = (f a).bind (fun t ↦ match t with
      | .done x => g (.inr x)
      | .yield x => g (.inl x)) := by
  rw [mForIn_step_eq_map, (MeasurableEquiv.forInStepEquivSum α).measurableEmbedding.bind_map]
  congr
  funext t
  cases t <;> rfl

theorem mForIn_step_apply_univ (f : α → Measure (ForInStep α)) (a : α) :
    Lean.Loop.mForIn.step f a Set.univ = f a Set.univ := by
  rw [mForIn_step_eq_map, MeasurableEquiv.map_apply, Set.preimage_univ]

/-- The measure of the output of loop runs exiting at step `n + 1`. -/
noncomputable def loopExit (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) : Measure α :=
  repeatMExit (Lean.Loop.mForIn.step f) n b

theorem loopExit_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopExit f 0 b = f b >>=ₘ fun
      | .done b' => mPure b'
      | .yield _ => 0 := by
  simp [loopExit, repeatMExit, mBind_def, mForIn_step_bind]

theorem loopExit_succ (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopExit f (n + 1) b = f b >>=ₘ fun
      | .done _ => 0
      | .yield b' => loopExit f n b' := by
  simp [loopExit, repeatMExit, mBind_def, mForIn_step_bind]

@[fun_prop] theorem measurable_loopExit {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopExit f n) :=
  measurable_repeatMExit (measurable_mForIn_step hf) n

/-- Run a measure-valued loop, summing the contributions of all finite exit times. -/
noncomputable def loop (f : α → Measure (ForInStep α)) (b : α) : Measure α :=
  sum fun n ↦ loopExit f n b

theorem mForIn_eq_loop (l : Lean.Loop) (b : α) (f : Unit → α → Measure (ForInStep α)) :
    mForIn l b f = loop (f ()) b := rfl

@[fun_prop] theorem measurable_loop {f : α → Measure (ForInStep α)} (hf : Measurable f) :
    Measurable (loop f) := by
  fun_prop [loop]

theorem loop_eq {f : α → Measure (ForInStep α)} (hf : Measurable f) (b : α) :
    loop f b = (rdo
      match ← f b with
      | .done b' => return b'
      | .yield b' => loop f b') :=
  LawfulMeasurableSpaceLoop.mForIn_eq Lean.Loop.mk b f hf (measurable_loop hf)

theorem lintegral_loop {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loop f b =
      ∫⁻ t, ForInStep.elim Q (fun a ↦ ∫⁻ x, Q x ∂loop f a) t ∂f b := by
  have : Nonempty α := ⟨b⟩
  have h := lintegral_mRepeatM (measurable_mForIn_step hf) b hQ
  rw [mForIn_step_eq_map, lintegral_map_equiv] at h
  exact h.trans (lintegral_congr fun t ↦ by cases t <;> rfl)

/-- The measure of loop states reached by runs which have not exited after `n` steps. -/
noncomputable def loopContinue (f : α → Measure (ForInStep α)) : ℕ → α → Measure α :=
  repeatMContinue (Lean.Loop.mForIn.step f)

@[simp] theorem loopContinue_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopContinue f 0 b = dirac b := rfl

theorem loopContinue_succ (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopContinue f (n + 1) b = (f b).bind (fun t ↦ match t with
      | .done _ => 0
      | .yield a => loopContinue f n a) := by
  simp [loopContinue, repeatMContinue_succ, mForIn_step_bind]

@[fun_prop] theorem measurable_loopContinue {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopContinue f n) :=
  measurable_repeatMContinue (measurable_mForIn_step hf) n

theorem loopContinue_succ_apply {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {s : Set α} (hs : MeasurableSet s) :
    loopContinue f (n + 1) b s =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ loopContinue f n a s) t ∂f b := by
  rw [loopContinue, repeatMContinue_succ_apply (measurable_mForIn_step hf) n b hs,
    mForIn_step_eq_map, lintegral_map_equiv]
  exact lintegral_congr fun t ↦ by cases t <;> rfl

theorem loopContinue_succ_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) :
    loopContinue f (n + 1) b Set.univ =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ loopContinue f n a Set.univ) t ∂f b :=
  loopContinue_succ_apply hf n b MeasurableSet.univ

theorem lintegral_loopContinue_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopContinue f (n + 1) b =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ ∫⁻ x, Q x ∂loopContinue f n a) t ∂f b := by
  rw [loopContinue, lintegral_repeatMContinue_succ (measurable_mForIn_step hf) n b hQ,
    mForIn_step_eq_map, lintegral_map_equiv]
  exact lintegral_congr fun t ↦ by cases t <;> rfl

theorem tendsto_loopContinue_apply_univ_of_isProbabilityMeasure {f : α → Measure (ForInStep α)}
    (hf : Measurable f) (hsub : ∀ a, f a Set.univ ≤ 1) (b : α)
    [hprob : IsProbabilityMeasure (loop f b)] :
    Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) := by
  have : Nonempty α := ⟨b⟩
  have : IsProbabilityMeasure (mRepeatM (Lean.Loop.mForIn.step f) b) := hprob
  refine tendsto_repeatMContinue_apply_univ_of_isProbabilityMeasure (by fun_prop) ?_ b
  simp [mForIn_step_apply_univ, hsub]

theorem isProbabilityMeasure_loop_iff_tendsto_loopContinue {f : α → Measure (ForInStep α)}
    (hf : Measurable f) (hprob : ∀ a, f a Set.univ = 1) (b : α) :
    IsProbabilityMeasure (loop f b) ↔
      Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) := by
  have : Nonempty α := ⟨b⟩
  exact isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMContinue (measurable_mForIn_step hf)
    (by simp [mForIn_step_apply_univ, hprob]) b

end Measure

end MeasureTheory
