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

* `Measure.repeatMExit`: the measure of the results of `mRepeatM` at a given step.
* `Measure.loop`: the measure of the output of loop runs that terminate.
* `Measure.loopExit`: the measure of the output of loop runs exiting at a given step.
* `Measure.loopUpTo`: the measure of the output of loop runs exiting within a given number of steps.
* `Measure.loopContinue`: the measure of loop states still continuing after a finite number of
steps.

## Implementation details

The `MeasurableSpaceLoop` instance for `Measure` defines `mRepeatM` by summing the measures
of the results at each possible exit time. For `while` and `repeat` this gives `Measure.loop`.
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
  | 0 => fun a ↦ rdo
      match ← f a with
      | .inl _ => 0
      | .inr b => return b
  | n + 1 => fun a ↦ rdo
      match ← f a with
      | .inl a' => repeatMExit f n a'
      | .inr _ => 0

@[fun_prop] theorem measurable_repeatMExit {f : α → Measure (α ⊕ β)} (hf : Measurable f)
    (n : ℕ) : Measurable (repeatMExit f n) := by
  induction n with
  | zero => unfold repeatMExit; fun_prop
  | succ n ih => unfold repeatMExit; fun_prop

noncomputable instance : MeasurableSpaceLoop Measure where
  mRepeatM f a := sum fun n ↦ repeatMExit f n a

variable [Nonempty β]

theorem mRepeatM_eq_sum (f : α → Measure (α ⊕ β)) (a : α) :
    mRepeatM f a = sum fun n ↦ repeatMExit f n a := rfl

@[fun_prop] theorem measurable_mRepeatM {f : α → Measure (α ⊕ β)} (hf : Measurable f) :
    Measurable (mRepeatM f) :=
  measurable_sum.comp (Measurable.of_eval fun n ↦ measurable_repeatMExit hf n)

instance : LawfulMeasurableSpaceLoop Measure where
  mRepeatM_eq hf a := by
    ext s hs
    rw [mRepeatM_eq_sum, Measure.sum_apply _ hs, tsum_eq_zero_add' CompleteLattice.summable]
    simp only [repeatMExit, mBind, mPure]
    simp (disch := fun_prop (maxTransitionDepth := 2)) only [bind_apply hs]
    rw [← lintegral_tsum (by fun_prop (maxTransitionDepth := 2)),
      ← lintegral_add_left (by fun_prop)]
    exact lintegral_congr fun t ↦ by cases t <;> simp [mRepeatM_eq_sum, hs]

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
  ∑ k ∈ Finset.range n, loopExit f k b

@[simp] theorem loopUpTo_zero (f : α → Measure (ForInStep α)) (b : α) :
    loopUpTo f 0 b = 0 := by
  simp [loopUpTo]

theorem loopUpTo_succ_eq_add (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopUpTo f (n + 1) b = loopUpTo f n b + loopExit f n b := by
  simp [loopUpTo, Finset.sum_range_succ]

theorem loopUpTo_apply (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) (s : Set α) :
    loopUpTo f n b s = ∑ k ∈ Finset.range n, loopExit f k b s := by
  simp [loopUpTo]

theorem lintegral_loopUpTo (f : α → Measure (ForInStep α)) (n : ℕ) (b : α)
    (Q : α → ℝ≥0∞) :
    ∫⁻ a, Q a ∂loopUpTo f n b = ∑ k ∈ Finset.range n, ∫⁻ a, Q a ∂loopExit f k b :=
  lintegral_finsetSum_measure _ _ _

theorem monotone_loopUpTo (f : α → Measure (ForInStep α)) (b : α) :
    Monotone (fun n ↦ loopUpTo f n b) :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [loopUpTo_succ_eq_add]
    exact Measure.le_add_right le_rfl

@[fun_prop] theorem measurable_loopUpTo {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopUpTo f n) := by
  fun_prop [loopUpTo]

theorem loopUpTo_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) :
    loopUpTo f (n + 1) b = (f b).bind (fun t ↦ match t with
      | .done a => dirac a
      | .yield a => loopUpTo f n a) := by
  ext s hs
  simp only [loopUpTo_apply, Finset.sum_range_succ', loopExit_zero, loopExit_succ hf, mBind, mPure]
  simp (disch := fun_prop (maxTransitionDepth := 2)) only [bind_apply hs]
  rw [← lintegral_finsetSum _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [loopUpTo_apply, hs]

theorem lintegral_loopUpTo_succ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) (b : α) {Q : α → ℝ≥0∞} (hQ : Measurable Q) :
    ∫⁻ a, Q a ∂loopUpTo f (n + 1) b =
      ∫⁻ t, ForInStep.elim Q (fun a ↦ ∫⁻ x, Q x ∂loopUpTo f n a) t ∂f b := by
  rw [loopUpTo_succ hf, lintegral_bind (by fun_prop (maxTransitionDepth := 2)) (by fun_prop)]
  exact lintegral_congr fun t ↦ by cases t <;> simp [lintegral_dirac' _ hQ]

theorem loopUpTo_le_loop (f : α → Measure (ForInStep α)) (n : ℕ) (b : α) :
    loopUpTo f n b ≤ loop f b := by
  refine le_iff.mpr fun s hs ↦ ?_
  rw [loopUpTo_apply, loop, Measure.sum_apply _ hs]
  exact sum_le_tsum _

theorem loop_eq_iSup_loopUpTo (f : α → Measure (ForInStep α)) (b : α) :
    loop f b = ⨆ n, loopUpTo f n b := by
  refine le_antisymm (fun s ↦ ?_) (iSup_le fun n ↦ loopUpTo_le_loop f n b)
  simp only [loop, sum_apply_of_countable, ENNReal.tsum_eq_iSup_nat, ← loopUpTo_apply]
  grw [le_iSup (loopUpTo f · b), iSup_const]

theorem tendsto_loopUpTo_apply (f : α → Measure (ForInStep α)) (b : α) (s : Set α) :
    Tendsto (fun n ↦ loopUpTo f n b s) atTop (𝓝 (loop f b s)) := by
  simp [loopUpTo_apply, loop, sum_apply_of_countable, ENNReal.tendsto_nat_tsum]

theorem tendsto_lintegral_loopUpTo (f : α → Measure (ForInStep α)) (b : α) (Q : α → ℝ≥0∞) :
    Tendsto (fun n ↦ ∫⁻ a, Q a ∂loopUpTo f n b) atTop (𝓝 (∫⁻ a, Q a ∂loop f b)) := by
  simp [lintegral_loopUpTo, loop, lintegral_sum_measure, ENNReal.tendsto_nat_tsum]

theorem loop_le_of_prefixed {f : α → Measure (ForInStep α)} (hf : Measurable f)
    {g : α → Measure α} (hg : Measurable g)
    (h : ∀ b, (f b).bind (fun t ↦ match t with
      | .done a => dirac a
      | .yield a => g a) ≤ g b) (b : α) : loop f b ≤ g b := by
  rw [loop_eq_iSup_loopUpTo]
  refine iSup_le fun n ↦ ?_
  induction n generalizing b with
  | zero => simp [Measure.zero_le]
  | succ n ih =>
    grw [loopUpTo_succ hf, ← h b]
    refine le_iff.mpr fun s hs ↦ ?_
    rw [bind_apply hs (by fun_prop (maxTransitionDepth := 2)),
      bind_apply hs (by fun_prop (maxTransitionDepth := 2))]
    exact lintegral_mono fun t ↦ by cases t <;> simp [ih _ s]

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

@[fun_prop] theorem measurable_loopContinue {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (n : ℕ) : Measurable (loopContinue f n) := by
  induction n with
  | zero => exact measurable_dirac
  | succ n ih => unfold loopContinue; fun_prop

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

theorem loopUpTo_add_loopContinue_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) :
    loopUpTo f n b Set.univ + loopContinue f n b Set.univ ≤ 1 := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [loopUpTo_succ hf, loopContinue_succ,
      bind_apply MeasurableSet.univ (by fun_prop (maxTransitionDepth := 2)),
      bind_apply MeasurableSet.univ (by fun_prop (maxTransitionDepth := 2)),
      ← lintegral_add_left (by fun_prop (disch := simp))]
    grw [← hsub b, ← lintegral_one (μ := f b)]
    exact lintegral_mono fun t ↦ by cases t <;> simp [ih]

theorem loopUpTo_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) : loopUpTo f n b Set.univ ≤ 1 :=
  le_self_add.trans (loopUpTo_add_loopContinue_le_one hf hsub n b)

theorem loopContinue_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (n : ℕ) (b : α) : loopContinue f n b Set.univ ≤ 1 :=
  le_add_self.trans (loopUpTo_add_loopContinue_le_one hf hsub n b)

theorem loop_apply_univ_le_one {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (b : α) : loop f b Set.univ ≤ 1 := by
  apply le_of_tendsto (tendsto_loopUpTo_apply f b Set.univ)
  filter_upwards with n using loopUpTo_apply_univ_le_one hf hsub n b

theorem antitone_loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hsub : ∀ a, f a Set.univ ≤ 1) (b : α) :
    Antitone fun n ↦ loopContinue f n b Set.univ := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n generalizing b with
  | zero => simpa using loopContinue_apply_univ_le_one hf hsub 1 b
  | succ n ih =>
    rw [loopContinue_succ_apply_univ hf, loopContinue_succ_apply_univ hf]
    apply lintegral_mono
    intro t
    cases t with
    | done a => simp
    | yield a => simpa using ih a

theorem loopUpTo_add_loopContinue {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopUpTo f n b Set.univ + loopContinue f n b Set.univ = 1 := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [loopUpTo_succ hf, loopContinue_succ,
      bind_apply MeasurableSet.univ (by fun_prop (maxTransitionDepth := 2)),
      bind_apply MeasurableSet.univ (by fun_prop (maxTransitionDepth := 2)),
      ← lintegral_add_left (by fun_prop (disch := simp))]
    rw [← hprob b, ← lintegral_one (μ := f b)]
    exact lintegral_congr fun t ↦ by cases t <;> simp [ih]

theorem loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ = loopExit f n b Set.univ + loopContinue f (n + 1) b Set.univ := by
  rw [← ENNReal.add_right_inj, loopUpTo_add_loopContinue hf hprob, ← add_assoc, ← add_apply,
    ← loopUpTo_succ_eq_add, loopUpTo_add_loopContinue hf hprob]
  apply ne_top_of_le_ne_top ENNReal.one_ne_top
  exact loopUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n b

theorem loopContinue_apply_univ_eq_sub {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ = 1 - loopUpTo f n b Set.univ := by
  apply ENNReal.eq_sub_of_add_eq
  · apply ne_top_of_le_ne_top ENNReal.one_ne_top
    exact loopUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n b
  rw [add_comm, loopUpTo_add_loopContinue hf hprob]

theorem isProbabilityMeasure_loop_iff_tendsto_loopUpTo (f : α → Measure (ForInStep α))
    (b : α) : IsProbabilityMeasure (loop f b) ↔
      Tendsto (fun n ↦ loopUpTo f n b Set.univ) atTop (𝓝 1) := by
  rw [isProbabilityMeasure_iff]
  constructor
  · intro h
    rw [← h]
    exact tendsto_loopUpTo_apply f b Set.univ
  · exact tendsto_nhds_unique (tendsto_loopUpTo_apply f b Set.univ)

theorem tendsto_loopContinue_apply_univ {f : α → Measure (ForInStep α)} (hf : Measurable f)
    (hprob : ∀ a, f a Set.univ = 1) (b : α) :
    Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 (1 - loop f b Set.univ)) := by
  simp_rw [loopContinue_apply_univ_eq_sub hf hprob]
  apply ENNReal.Tendsto.sub tendsto_const_nhds (tendsto_loopUpTo_apply f b Set.univ)
  exact Or.inl ENNReal.one_ne_top

theorem isProbabilityMeasure_loop_iff_tendsto_loopContinue {f : α → Measure (ForInStep α)}
    (hf : Measurable f) (hprob : ∀ a, f a Set.univ = 1) (b : α) :
    IsProbabilityMeasure (loop f b) ↔
      Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) := by
  simp_rw [isProbabilityMeasure_loop_iff_tendsto_loopUpTo, loopContinue_apply_univ_eq_sub hf hprob]
  refine (ENNReal.tendsto_const_sub_nhds_zero_iff ENNReal.one_ne_top (fun n ↦ ?_)).symm
  exact loopUpTo_apply_univ_le_one hf (fun a ↦ (hprob a).le) n b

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
