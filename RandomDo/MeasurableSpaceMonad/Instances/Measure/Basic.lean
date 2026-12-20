/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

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

* `Measure.repeatMBody f g`: run one step of `f`, using `g` to continue the loop.
* `Measure.repeatMExit f n`: the measure of the results returned after exactly `n` continuations.
* `Measure.repeatMUpTo f n`: the measure of the results returned within `n` steps.
* `Measure.repeatMContinue f n`: the measure of the states still in the loop after `n` steps.
* `Measure.loop`: the measure of the output of loop runs that terminate.
* `Measure.loopExit`, `Measure.loopUpTo` and `Measure.loopContinue`: the corresponding measures
  for `while` and `repeat` loops with a `ForInStep` body.

## Implementation details

The `MeasurableSpaceLoop` instance for `Measure` defines `mRepeatM` by summing the measures
of the results at each possible exit time. For `while` and `repeat` this gives `Measure.loop`.

For a measurable body `f`, iterating `repeatMBody f` from the zero function gives `repeatMUpTo f n`
after `n` steps. The supremum of these approximations is `mRepeatM f`, the least measurable
solution of the loop equation (`mRepeatM_isLeast`).

When each step is a probability measure, the total mass of the resulting measure is the
probability that the loop terminates, and the complement is the probability that it does not.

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
  mBind_mMap_prodMk x s k hk := by
    rw [Measure.mMap_eq_map (by fun_prop)]
    apply Measure.bind_map (by fun_prop)
    exact (measurableEmbedding_prod_mk_right s).aemeasurable_map_iff.mpr (hk s).aemeasurable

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

/-- One step of `mRepeatM f`, using `g` for the rest of the loop on `.inl`. -/
noncomputable def repeatMBody (f : α → Measure (α ⊕ β)) (g : α → Measure β) (a : α) : Measure β :=
  f a >>=ₘ Sum.elim g mPure

@[fun_prop] theorem measurable_repeatMBody {f : α → Measure (α ⊕ β)} {g : α → Measure β}
    (hf : Measurable f) (hg : Measurable g) : Measurable (repeatMBody f g) := by
  fun_prop [repeatMBody]

theorem monotoneOn_repeatMBody (f : α → Measure (α ⊕ β)) :
    MonotoneOn (repeatMBody f) {g | Measurable g} := by
  intro g (hg : Measurable g) g' (hg' : Measurable g') h a
  refine le_iff.mpr fun s hs ↦ ?_
  simp (disch := fun_prop) only [repeatMBody, mBind, mPure, bind_apply hs]
  exact lintegral_mono fun t ↦ by cases t <;> simp [h _ s]

theorem repeatMBody_mRepeatM [Nonempty β] {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    repeatMBody f (mRepeatM f) = mRepeatM f := by
  funext a
  ext s hs
  symm
  rw [mRepeatM_eq_sum, Measure.sum_apply _ hs, tsum_eq_zero_add' CompleteLattice.summable]
  simp only [repeatMExit, repeatMBody, mBind, mPure]
  simp (disch := fun_prop) only [bind_apply hs]
  rw [← lintegral_tsum (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [mRepeatM_eq_sum, hs]

instance : LawfulMeasurableSpaceLoop Measure where
  mRepeatM_eq hf a := by
    refine (congrFun (repeatMBody_mRepeatM hf) a).symm.trans ?_
    exact MeasurableSpaceBind.mBind_congr fun t ↦ by cases t <;> rfl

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
    repeatMUpTo f (n + 1) a = repeatMBody f (repeatMUpTo f n) a := by
  ext s hs
  simp only [repeatMUpTo_apply, Finset.sum_range_succ', repeatMExit, repeatMBody, mBind, mPure]
  simp (disch := fun_prop) only [bind_apply hs]
  rw [← lintegral_finsetSum _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [repeatMUpTo_apply, hs]

theorem lintegral_repeatMUpTo_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) {Q : β → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ b, Q b ∂repeatMUpTo f (n + 1) a =
      ∫⁻ t, Sum.elim (fun a' ↦ ∫⁻ b, Q b ∂repeatMUpTo f n a') Q t ∂f a := by
  rw [repeatMUpTo_succ hf, repeatMBody, mBind_def, lintegral_bind (by fun_prop) hQ.aemeasurable]
  exact lintegral_congr fun t ↦ by cases t <;> simp [mPure, lintegral_dirac' _ hQ]

theorem repeatMUpTo_eq_iterate {f : α → Measure (α ⊕ β)} (hf : Measurable f) (n : ℕ) :
    repeatMUpTo f n = (repeatMBody f)^[n] 0 := by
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
    mRepeatM f a = ⨆ n : ℕ, (repeatMBody f)^[n] 0 a := by
  simp_rw [mRepeatM_eq_iSup_repeatMUpTo, repeatMUpTo_eq_iterate hf]

theorem mRepeatM_le_of_prefixed {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    {g : α → Measure β} (hg : Measurable g) (h : repeatMBody f g ≤ g) : mRepeatM f ≤ g := by
  intro a
  rw [mRepeatM_eq_iSup_repeatMUpTo]
  refine iSup_le fun n ↦ ?_
  induction n generalizing a with
  | zero => simp [Measure.zero_le]
  | succ n ih =>
    rw [repeatMUpTo_succ hf]
    exact (monotoneOn_repeatMBody f (measurable_repeatMUpTo hf n) hg ih a).trans (h a)

/-- `mRepeatM f` is the least measurable solution of the loop equation. -/
theorem mRepeatM_isLeast {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    IsLeast {g : α → Measure β | Measurable g ∧ repeatMBody f g = g} (mRepeatM f) :=
  ⟨⟨measurable_mRepeatM hf, repeatMBody_mRepeatM hf⟩,
    fun _ h ↦ mRepeatM_le_of_prefixed hf h.1 h.2.le⟩

theorem tendsto_repeatMUpTo_apply (f : α → Measure (α ⊕ β)) (a : α) (s : Set β) :
    Tendsto (fun n ↦ repeatMUpTo f n a s) atTop (𝓝 (mRepeatM f a s)) := by
  simp [repeatMUpTo_apply, mRepeatM_eq_sum, sum_apply_of_countable, ENNReal.tendsto_nat_tsum]

theorem tendsto_lintegral_repeatMUpTo (f : α → Measure (α ⊕ β)) (a : α) (Q : β → ℝ≥0∞) :
    Tendsto (fun n ↦ ∫⁻ b, Q b ∂repeatMUpTo f n a) atTop (𝓝 (∫⁻ b, Q b ∂mRepeatM f a)) := by
  simp [lintegral_repeatMUpTo, mRepeatM_eq_sum, lintegral_sum_measure, ENNReal.tendsto_nat_tsum]

end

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

theorem repeatMUpTo_succ_add_repeatMContinue_succ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) (a : α) :
    repeatMUpTo f (n + 1) a Set.univ + repeatMContinue f (n + 1) a Set.univ =
      ∫⁻ t, Sum.elim (fun a' ↦ repeatMUpTo f n a' Set.univ + repeatMContinue f n a' Set.univ)
        1 t ∂f a := by
  rw [repeatMUpTo_succ hf, repeatMBody, mBind_def, repeatMContinue_succ,
    bind_apply .univ (by fun_prop), bind_apply .univ (by fun_prop),
    ← lintegral_add_left (by fun_prop (disch := simp))]
  exact lintegral_congr fun t ↦ by cases t <;> simp

theorem repeatMUpTo_add_repeatMContinue_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) :
    repeatMUpTo f n a Set.univ + repeatMContinue f n a Set.univ ≤ 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [repeatMUpTo_succ_add_repeatMContinue_succ hf]
    grw [← hsub a, ← lintegral_one (μ := f a)]
    exact lintegral_mono fun t ↦ by cases t <;> simp [ih]

theorem repeatMUpTo_add_repeatMContinue {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (a : α) :
    repeatMUpTo f n a Set.univ + repeatMContinue f n a Set.univ = 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [repeatMUpTo_succ_add_repeatMContinue_succ hf, ← hprob a, ← lintegral_one (μ := f a)]
    exact lintegral_congr fun t ↦ by cases t <;> simp [ih]

theorem repeatMUpTo_apply_univ_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) : repeatMUpTo f n a Set.univ ≤ 1 :=
  le_self_add.trans (repeatMUpTo_add_repeatMContinue_le_one hf hsub n a)

theorem repeatMContinue_apply_univ_le_one {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (a : α) : repeatMContinue f n a Set.univ ≤ 1 :=
  le_add_self.trans (repeatMUpTo_add_repeatMContinue_le_one hf hsub n a)

theorem antitone_repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (a : α) :
    Antitone fun n ↦ repeatMContinue f n a Set.univ := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n generalizing a with
  | zero => simpa using repeatMContinue_apply_univ_le_one hf hsub 1 a
  | succ n ih =>
    rw [repeatMContinue_succ_apply hf _ _ .univ, repeatMContinue_succ_apply hf n _ .univ]
    exact lintegral_mono fun t ↦ by cases t <;> simp [ih]

theorem repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (a : α) :
    repeatMContinue f n a Set.univ =
      repeatMExit f n a Set.univ + repeatMContinue f (n + 1) a Set.univ := by
  rw [← ENNReal.add_right_inj, repeatMUpTo_add_repeatMContinue hf hprob, ← add_assoc, ← add_apply,
    ← repeatMUpTo_succ_eq_add, repeatMUpTo_add_repeatMContinue hf hprob]
  exact ne_top_of_le_ne_top ENNReal.one_ne_top
    (repeatMUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n a)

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
    rw [← h]
    exact tendsto_repeatMUpTo_apply f a Set.univ
  · exact tendsto_nhds_unique (tendsto_repeatMUpTo_apply f a Set.univ)

theorem tendsto_repeatMContinue_apply_univ {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (a : α) :
    Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 (1 - mRepeatM f a Set.univ)) := by
  simp_rw [repeatMContinue_apply_univ_eq_sub hf hprob]
  apply ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_repeatMUpTo_apply f a Set.univ)
  exact Or.inl ENNReal.one_ne_top

theorem isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMContinue {f : α → Measure (α ⊕ β)}
    (hf : Measurable f) (hprob : ∀ a, f a Set.univ = 1) (a : α) :
    IsProbabilityMeasure (mRepeatM f a) ↔
      Tendsto (fun n ↦ repeatMContinue f n a Set.univ) atTop (𝓝 0) := by
  simp_rw [isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMUpTo,
    repeatMContinue_apply_univ_eq_sub hf hprob]
  refine (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun n ↦ ?_)).symm
  exact repeatMUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n a

end

variable {α β : Type*} [MeasurableSpace α]

@[simp] theorem lintegral_forInStep_elim
    (Q : α → ℝ≥0∞) (done yield : β → Measure α) (t : ForInStep β) :
    ∫⁻ x, Q x ∂ForInStep.elim done yield t =
      ForInStep.elim (fun a ↦ ∫⁻ x, Q x ∂done a) (fun a ↦ ∫⁻ x, Q x ∂yield a) t := by
  cases t <;> rfl

/-- The measure of the output of loop runs exiting at step `n + 1`. -/
noncomputable def loopExit (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) : Measure α :=
  repeatMExit (Lean.Loop.mForIn.step f) n b

theorem loopExit_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopExit f 0 b = f b >>=ₘ fun
      | .done b' => mPure b'
      | .yield _ => 0 := by
  simp only [loopExit, repeatMExit]
  rw [Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]
  rfl

theorem loopExit_succ {f : α → Measure (ForInStep α)} (hf : Measurable f) (n : ℕ) (b : α) :
    loopExit f (n + 1) b = f b >>=ₘ fun
      | .done _ => 0
      | .yield b' => loopExit f n b' := by
  simp only [loopExit, repeatMExit]
  rw [Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]
  rfl

@[fun_prop] theorem measurable_loopExit {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopExit f n) :=
  measurable_repeatMExit (measurable_mForIn_step hf) n

theorem lintegral_loopExit_zero (f : α → Measure (ForInStep α)) (b : α)
    {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopExit f 0 b = ∫⁻ t, ForInStep.elim Q 0 t ∂f b := by
  simp only [loopExit_zero, mBind, mPure]
  rw [lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [lintegral_dirac' _ hQ]

theorem lintegral_loopExit_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopExit f (n + 1) b =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ ∫⁻ x, Q x ∂loopExit f n a) t ∂f b := by
  simp only [loopExit_succ hf, mBind]
  rw [lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp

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
  rw [loop_eq hf]
  simp only [mBind, mPure]
  rw [lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [lintegral_dirac' _ hQ]

/-- The measure of the output of loop runs exiting within the first `n` steps. -/
noncomputable def loopUpTo (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) : Measure α :=
  repeatMUpTo (Lean.Loop.mForIn.step f) n b

@[simp] theorem loopUpTo_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopUpTo f 0 b = 0 :=
  repeatMUpTo_zero (Lean.Loop.mForIn.step f) b

theorem loopUpTo_succ_eq_add (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopUpTo f (n + 1) b = loopUpTo f n b + loopExit f n b :=
  repeatMUpTo_succ_eq_add (Lean.Loop.mForIn.step f) n b

theorem loopUpTo_apply (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) (s : Set α) :
    loopUpTo f n b s = ∑ k ∈ Finset.range n, loopExit f k b s :=
  repeatMUpTo_apply (Lean.Loop.mForIn.step f) n b s

theorem lintegral_loopUpTo (f : α → Measure (ForInStep α)) (n : ℕ) (b : α)
    (Q : α → ℝ≥0∞) :
    ∫⁻ a, Q a ∂loopUpTo f n b = ∑ k ∈ Finset.range n, ∫⁻ a, Q a ∂loopExit f k b :=
  lintegral_repeatMUpTo (Lean.Loop.mForIn.step f) n b Q

theorem monotone_loopUpTo (f : α → Measure (ForInStep α)) (b : α) :
    Monotone (fun n ↦ loopUpTo f n b) :=
  monotone_repeatMUpTo (Lean.Loop.mForIn.step f) b

@[fun_prop] theorem measurable_loopUpTo {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopUpTo f n) :=
  measurable_repeatMUpTo (measurable_mForIn_step hf) n

theorem loopUpTo_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) :
    loopUpTo f (n + 1) b = (f b).bind (fun t ↦ match t with
      | .done a => dirac a
      | .yield a => loopUpTo f n a) := by
  rw [loopUpTo, repeatMUpTo_succ (measurable_mForIn_step hf), repeatMBody,
    Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]
  rfl

theorem lintegral_loopUpTo_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopUpTo f (n + 1) b =
      ∫⁻ t, ForInStep.elim Q (fun a ↦ ∫⁻ x, Q x ∂loopUpTo f n a) t ∂f b := by
  rw [loopUpTo_succ hf, lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [lintegral_dirac' _ hQ]

theorem loopUpTo_le_loop (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopUpTo f n b ≤ loop f b := by
  have : Nonempty α := ⟨b⟩
  exact repeatMUpTo_le_mRepeatM (Lean.Loop.mForIn.step f) n b

theorem loop_eq_iSup_loopUpTo (f : α → Measure (ForInStep α)) (b : α) :
    loop f b = ⨆ n, loopUpTo f n b := by
  have : Nonempty α := ⟨b⟩
  exact mRepeatM_eq_iSup_repeatMUpTo (Lean.Loop.mForIn.step f) b

theorem tendsto_loopUpTo_apply (f : α → Measure (ForInStep α)) (b : α) (s : Set α) :
    Tendsto (fun n ↦ loopUpTo f n b s) atTop (𝓝 (loop f b s)) := by
  have : Nonempty α := ⟨b⟩
  exact tendsto_repeatMUpTo_apply (Lean.Loop.mForIn.step f) b s

theorem tendsto_lintegral_loopUpTo (f : α → Measure (ForInStep α)) (b : α) (Q : α → ℝ≥0∞) :
    Tendsto (fun n ↦ ∫⁻ a, Q a ∂loopUpTo f n b) atTop (𝓝 (∫⁻ a, Q a ∂loop f b)) := by
  have : Nonempty α := ⟨b⟩
  exact tendsto_lintegral_repeatMUpTo (Lean.Loop.mForIn.step f) b Q

theorem loop_le_of_prefixed {f : α → Measure (ForInStep α)} (hf : Measurable f)
    {g : α → Measure α} (hg : Measurable g)
    (h : ∀ b, (f b).bind (fun t ↦ match t with
      | .done a => dirac a
      | .yield a => g a) ≤ g b) (b : α) : loop f b ≤ g b := by
  have : Nonempty α := ⟨b⟩
  refine mRepeatM_le_of_prefixed (measurable_mForIn_step hf) hg (fun a ↦ ?_) b
  rw [repeatMBody, Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]
  exact h a

-- Defining this directly keeps `loopContinue_succ` valid without assuming `Measurable f`.
/-- The measure of loop states reached by runs which have not exited after `n` steps. -/
noncomputable def loopContinue (f : α → Measure (ForInStep α)) : ℕ → α → Measure α
  | 0 => fun b ↦ dirac b
  | n + 1 => fun b ↦ rdo
      match ← f b with
      | .done _ => 0
      | .yield b' => loopContinue f n b'

@[simp] theorem loopContinue_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopContinue f 0 b = dirac b := rfl

theorem loopContinue_succ (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopContinue f (n + 1) b = (f b).bind (fun t ↦ match t with
      | .done _ => 0
      | .yield a => loopContinue f n a) :=
  rfl

theorem loopContinue_eq_repeatMContinue {f : α → Measure (ForInStep α)} (hf : Measurable f) :
    loopContinue f = repeatMContinue (Lean.Loop.mForIn.step f) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext b
    simp only [loopContinue_succ, ih, repeatMContinue]
    rw [Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]
    rfl

@[fun_prop] theorem measurable_loopContinue {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopContinue f n) := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact measurable_repeatMContinue (measurable_mForIn_step hf) n

theorem loopContinue_succ_apply {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {s : Set α} (hs : MeasurableSet s) :
    loopContinue f (n + 1) b s =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ loopContinue f n a s) t ∂f b := by
  rw [loopContinue_succ, bind_apply hs (by fun_prop (maxTransitionDepth := 2))]
  exact lintegral_congr fun t ↦ by cases t <;> simp

theorem loopContinue_succ_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) :
    loopContinue f (n + 1) b Set.univ =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ loopContinue f n a Set.univ) t ∂f b :=
  loopContinue_succ_apply hf n b MeasurableSet.univ

theorem lintegral_loopContinue_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopContinue f (n + 1) b =
      ∫⁻ t, ForInStep.elim 0 (fun a ↦ ∫⁻ x, Q x ∂loopContinue f n a) t ∂f b := by
  rw [loopContinue_succ, lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp

private theorem step_apply_univ (f : α → Measure (ForInStep α)) (b : α) :
    Lean.Loop.mForIn.step f b Set.univ = f b Set.univ := by
  simp only [Lean.Loop.mForIn.step, mBind, mPure]
  rw [bind_apply .univ (by fun_prop (maxTransitionDepth := 2)), ← lintegral_one (μ := f b)]
  exact lintegral_congr fun t ↦ by cases t <;> simp

theorem loopUpTo_add_loopContinue_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) :
    loopUpTo f n b Set.univ + loopContinue f n b Set.univ ≤ 1 := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact repeatMUpTo_add_repeatMContinue_le_one (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hsub]) n b

theorem loopUpTo_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) : loopUpTo f n b Set.univ ≤ 1 :=
  le_self_add.trans (loopUpTo_add_loopContinue_le_one hf hsub n b)

theorem loopContinue_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) : loopContinue f n b Set.univ ≤ 1 :=
  le_add_self.trans (loopUpTo_add_loopContinue_le_one hf hsub n b)

theorem loop_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (b : α) : loop f b Set.univ ≤ 1 := by
  have : Nonempty α := ⟨b⟩
  exact mRepeatM_apply_univ_le_one (measurable_mForIn_step hf) (by simp [step_apply_univ, hsub]) b

theorem antitone_loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (b : α) :
    Antitone fun n ↦ loopContinue f n b Set.univ := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact antitone_repeatMContinue_apply_univ (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hsub]) b

theorem loopUpTo_add_loopContinue {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopUpTo f n b Set.univ + loopContinue f n b Set.univ = 1 := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact repeatMUpTo_add_repeatMContinue (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hprob]) n b

theorem loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ = loopExit f n b Set.univ + loopContinue f (n + 1) b Set.univ := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact repeatMContinue_apply_univ (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hprob]) n b

theorem loopContinue_apply_univ_eq_sub {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ = 1 - loopUpTo f n b Set.univ := by
  rw [loopContinue_eq_repeatMContinue hf]
  exact repeatMContinue_apply_univ_eq_sub (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hprob]) n b

theorem isProbabilityMeasure_loop_iff_tendsto_loopUpTo (f : α → Measure (ForInStep α))
    (b : α) : IsProbabilityMeasure (loop f b) ↔
      Tendsto (fun n ↦ loopUpTo f n b Set.univ) atTop (𝓝 1) := by
  have : Nonempty α := ⟨b⟩
  exact isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMUpTo (Lean.Loop.mForIn.step f) b

theorem tendsto_loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (b : α) :
    Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 (1 - loop f b Set.univ)) := by
  have : Nonempty α := ⟨b⟩
  rw [loopContinue_eq_repeatMContinue hf]
  exact tendsto_repeatMContinue_apply_univ (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hprob]) b

theorem isProbabilityMeasure_loop_iff_tendsto_loopContinue {f : α → Measure (ForInStep α)}
    (hf : Measurable f) (hprob : ∀ a, f a Set.univ = 1) (b : α) :
    IsProbabilityMeasure (loop f b) ↔
      Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) := by
  have : Nonempty α := ⟨b⟩
  rw [loopContinue_eq_repeatMContinue hf]
  exact isProbabilityMeasure_mRepeatM_iff_tendsto_repeatMContinue (measurable_mForIn_step hf)
    (by simp [step_apply_univ, hprob]) b

theorem tendsto_loopContinue_apply_univ_done {g : α → α} (b : α) :
    Tendsto (fun n ↦ loopContinue (fun a ↦ dirac (.done (g a))) n b Set.univ) atTop (𝓝 0) := by
  have h (n : ℕ) (b : α) : loopContinue (fun a ↦ dirac (.done (g a))) (n + 1) b = 0 := by
    induction n generalizing b with
    | zero => simp (disch := fun_prop) [loopContinue_succ, loopContinue_zero]
    | succ n ih =>
      rw [loopContinue_succ]
      simp (disch := fun_prop) [ih, dirac_bind]
  rw [← tendsto_add_atTop_iff_nat 1]
  simp [h]

end Measure

end MeasureTheory
