/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Geometric
public import RandomDo.MeasurableSpaceMonad.ForInInstances.List
public import RandomDo.RDo.Loop
public import RandomDo.Sampling.Measure
public import RandomDo.WP.Measure
import RandomDo.Tactic.IsMarkov.Elab
import Lean.Elab.Tactic.VCGen

/-!
# Bernoulli samplers interpreted as measures

These worked examples assess the readability of `rdo` programs and their correctness proofs.
Both samplers live directly in `Measure`: the geometric sampler counts failures before the first
success, and the binomial sampler counts successes in a fixed number of trials. A core `StateM`
counter immediately above the binomial sampler provides a model for the verification proof.

The `ForMathlib` section contains general measure and distribution lemmas, independent of RandomDo.
The remaining proofs use the current loop, list, and weakest-preexpectation APIs. The geometric
proof uses a bounded invariant and a separate almost-sure-termination argument. For the binomial
sampler, `vcgen` proves a lower bound using the expected final reward from the remaining trials,
and `is_markov` proves normalization. Domination between probability measures then gives equality.
An exact WP proof is retained as an alternative for review.

For the geometric sampler, correctness requires `p ≠ 0`. At `p = 0`, the sampler returns zero
measure because it never exits, whereas mathlib defines `geometricMeasure 0` as `dirac 0`.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli unitInterval Filter Std.WP
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ## ForMathlib

Bernoulli integration and composition, the binomial recurrence and its integral form, and
comparison of measures on a countable space by their singleton masses.
-/

section ForMathlib

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

namespace ProbabilityTheory

lemma lintegral_bernoulliMeasure [MeasurableSingletonClass α] (x y : α)
    (p : unitInterval) (f : α → ℝ≥0∞) :
    ∫⁻ a, f a ∂bernoulliMeasure x y p = toNNReal p * f x + toNNReal (σ p) * f y := by
  simp [bernoulliMeasure, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    ENNReal.smul_def, -coe_nnreal_smul]

lemma lintegral_bernoulliMeasure' (x y : α) (p : unitInterval)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂bernoulliMeasure x y p = toNNReal p * f x + toNNReal (σ p) * f y := by
  simp [bernoulliMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, ENNReal.smul_def, -coe_nnreal_smul]

lemma bernoulliMeasure_bind (x y : α) (p : unitInterval)
    {f : α → Measure β} (hf : Measurable f) :
    (bernoulliMeasure x y p).bind f = toNNReal p • f x + toNNReal (σ p) • f y := by
  ext s hs
  have hfs : Measurable (fun a => f a s) := (measurable_coe hs).comp hf
  simp (disch := fun_prop) [bernoulliMeasure, bind_apply hs, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac', ENNReal.smul_def, -coe_nnreal_smul]

lemma binomial_succ (n : ℕ) (p : unitInterval) :
    binomial (n + 1) p =
      toNNReal p • (binomial n p).map Nat.succ + toNNReal (σ p) • binomial n p := by
  apply ext_of_measureReal_singleton
  intro k
  rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply,
    map_measureReal_apply (by fun_prop : Measurable Nat.succ) (measurableSet_singleton k)]
  cases k with
  | zero =>
    simp [Set.preimage, binomial_real_singleton, coe_symm_eq, pow_succ, mul_comm]
  | succ k =>
    have hs : Nat.succ ⁻¹' ({k + 1} : Set ℕ) = {k} := by ext; simp
    rw [hs]
    simp only [binomial_real_singleton, coe_toNNReal, coe_symm_eq]
    by_cases h : k < n
    · rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [show n + 1 - (k + 1) = n - k by omega,
        show n - k = n - (k + 1) + 1 by omega, pow_succ, pow_succ]
      ring
    · obtain h | h := eq_or_lt_of_le (Nat.le_of_not_gt h)
      · subst k
        simp [pow_succ, mul_comm]
      · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

lemma lintegral_binomial_succ (n : ℕ) (p : unitInterval) (f : ℕ → ℝ≥0∞) :
    ∫⁻ k, f k ∂binomial (n + 1) p =
      toNNReal p * (∫⁻ k, f (k + 1) ∂binomial n p) +
        toNNReal (σ p) * ∫⁻ k, f k ∂binomial n p := by
  rw [binomial_succ, lintegral_add_measure]
  simp [lintegral_smul_measure, ENNReal.smul_def, -coe_nnreal_smul,
    lintegral_map measurable_from_nat measurable_from_nat]

end ProbabilityTheory

namespace MeasureTheory.Measure

lemma le_of_singleton_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {μ ν : Measure α} (h : ∀ a, μ {a} ≤ ν {a}) : μ ≤ ν := by
  rw [← sum_smul_dirac μ, ← sum_smul_dirac ν]
  refine Measure.le_iff.mpr fun s hs => ?_
  simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  exact tsum_le_tsum fun a => mul_le_mul' (h a) le_rfl

end MeasureTheory.Measure

end ForMathlib

namespace TestNext.MeasureSamplers

/-! ## Proposed API (pending review)

The exact loop rule below is an alternative to the existing generic `vcgen` specification.
It uses equality laws for Measure rather than the inequalities in `WPMeasurableSpaceMonad`.
TODO: Review whether this belongs in the library, and what its generality should be.
-/

-- Core's specification gives a lower bound. Exact pure and bind laws for `Measure` give an
-- equality rule, with explicit equations for the invariant at entry and exit.
#check Std.WP.Spec.forIn_list

/-- An invariant preserved exactly by every iteration computes the weakest preexpectation
of a finite list loop. The entry and exit conditions identify its initial value and postexpectation.
-/
theorem wp_mForIn_list {α β : Type*} [MeasurableSpace β]
    {xs : List α} {init : β} {f : α → β → Measure (ForInStep β)}
    {pre : ℝ≥0∞} {post : β → ℝ≥0∞} (inv : Invariant α β ℝ≥0∞)
    (hf : ∀ a ∈ xs, Measurable (f a)) (hpost : Measurable post)
    (hinit : inv [] xs init = pre) (hfinal : ∀ b, inv xs [] b = post b)
    (step : ∀ pref cur suff (_h : xs = pref ++ cur :: suff) b,
      wp (f cur b) (fun r => match r with
        | .yield b' => inv (pref ++ [cur]) suff b'
        | .done b' => post b') estack⟨⟩ = inv pref (cur :: suff) b) :
    wp (mForIn xs init f) post estack⟨⟩ = pre := by
  suffices h : ∀ pref suff (hxs : xs = pref ++ suff) b,
      wp (mForIn suff b f) post estack⟨⟩ = inv pref suff b from (h [] xs rfl init).trans hinit
  intro pref suff hxs b
  induction suff generalizing pref b with
  | nil => simp [mPure, hpost, ← hfinal b, hxs]
  | cons cur suff ih =>
    have hfs : ∀ a ∈ suff, Measurable (f a) := by
      intro a ha
      apply hf a
      simp [hxs, ha]
    rw [List.mForIn_cons]
    simp only [mBind, mPure]
    rw [wp_bind _ _ _ _ (by fun_prop (maxTransitionDepth := 2)) hpost,
      ← step pref cur suff hxs b]
    congr 1
    funext r
    cases r with
    | done b => exact wp_dirac b hpost estack⟨⟩
    | yield b => exact ih (pref ++ [cur]) (by simpa using hxs) b

lemma wp_bernoulli (p : unitInterval) (Q : Bool → ℝ≥0∞) :
    wp (bernoulli (m := Measure) p) Q estack⟨⟩ =
      toNNReal p * Q true + toNNReal (σ p) * Q false :=
  (wp_eq_lintegral _ _ _).trans (lintegral_bernoulliMeasure true false p Q)

-- Supplied explicitly to `vcgen` while the sampling specification API is under review.
lemma bernoulli_spec (p : unitInterval) (Q : Bool → ℝ≥0∞) :
    ⦃ toNNReal p * Q true + toNNReal (σ p) * Q false ⦄
      bernoulli (m := Measure) p ⦃ Q ⦄ :=
  ⟨(wp_bernoulli p Q).symm.le⟩

/-! ## Geometric sampler -/

/-- Count tails before the first head. -/
noncomputable def geometricSampler (p : unitInterval) : Measure ℕ := rdo
  let mut tails := 0
  while true rdo
    let heads ← bernoulli p
    if heads then break
    tails := tails + 1
  return tails

/-- The body of the geometric sampler, with its current count made explicit. -/
noncomputable def geometricStep (p : unitInterval) (tails : ℕ) : Measure (ForInStep ℕ) := rdo
  let heads ← bernoulli p
  if heads then return .done tails
  else return .yield (tails + 1)

lemma geometricSampler_eq_loop (p : unitInterval) :
    geometricSampler p = loop (geometricStep p) 0 := by
  simp only [geometricSampler, mBind_mPure, ite_true]
  rfl

lemma geometricStep_eq (p : unitInterval) (tails : ℕ) :
    geometricStep p tails = bernoulliMeasure (.done tails) (.yield (tails + 1)) p := by
  dsimp only [geometricStep, mBind, mPure, bernoulli]
  rw [bernoulliMeasure_bind _ _ _ (by fun_prop)]
  rfl

lemma geometricStep_continue (p : unitInterval) (n tails : ℕ) :
    loopContinue (geometricStep p) n tails Set.univ = (toNNReal (σ p) : ℝ≥0∞) ^ n := by
  induction n generalizing tails with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ measurable_from_nat]
    simp (disch := fun_prop) [geometricStep_eq, lintegral_bernoulliMeasure', ih,
      pow_succ, mul_comm]

lemma geometricStep_tendsto {p : unitInterval} (hp : p ≠ 0) (tails : ℕ) :
    Tendsto (fun n => loopContinue (geometricStep p) n tails Set.univ) atTop (𝓝 0) := by
  simp_rw [geometricStep_continue]
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  have hpos : (0 : ℝ) < p := by
    exact_mod_cast pos_iff_ne_zero.mpr hp
  exact_mod_cast (show (toNNReal (σ p) : ℝ) < 1 by simpa using sub_lt_self 1 hpos)

lemma geometricSampler_prob {p : unitInterval} (hp : p ≠ 0) :
    IsProbabilityMeasure (geometricSampler p) := by
  rw [geometricSampler_eq_loop]
  apply (isProbabilityMeasure_loop_iff_tendsto_loopContinue measurable_from_nat
    (fun a => by simp [geometricStep_eq]) 0).mpr
  exact geometricStep_tendsto hp 0

/-- Probability of finishing at `target`, given the current number of tails. -/
noncomputable def hitProbability (p : unitInterval) (target tails : ℕ) : ℝ≥0∞ :=
  if tails ≤ target then (toNNReal (σ p) : ℝ≥0∞) ^ (target - tails) * toNNReal p else 0

lemma hitProbability_le_one (p : unitInterval) (target tails : ℕ) :
    hitProbability p target tails ≤ 1 := by
  have hp : (toNNReal p : ℝ≥0∞) ≤ 1 := by exact_mod_cast p.property.2
  have hq : (toNNReal (σ p) : ℝ≥0∞) ≤ 1 := by exact_mod_cast (σ p).property.2
  simp only [hitProbability]
  split_ifs
  · exact mul_le_one' (pow_le_one₀ (by positivity) hq) hp
  · exact bot_le

lemma hitProbability_step (p : unitInterval) (target tails : ℕ) :
    hitProbability p target tails =
      toNNReal p * (if tails = target then 1 else 0) +
        toNNReal (σ p) * hitProbability p target (tails + 1) := by
  by_cases h : tails = target
  · subst tails
    simp [hitProbability]
  · by_cases hlt : tails < target
    · have he : target - tails = (target - (tails + 1)) + 1 := by omega
      simp [hitProbability, h, Nat.le_of_lt hlt, hlt, he, pow_succ, mul_left_comm, mul_comm]
    · simp [hitProbability, h, show ¬ tails ≤ target by omega,
        show ¬ tails + 1 ≤ target by omega]

lemma geometricSampler_singleton_lower_bound {p : unitInterval} (hp : p ≠ 0) (target : ℕ) :
    (toNNReal (σ p) : ℝ≥0∞) ^ target * toNNReal p ≤ geometricSampler p {target} := by
  have h := le_wp_loop_of_tendsto (hitProbability p target)
    (fun a => if a = target then 1 else 0) 1 estack⟨⟩
    measurable_from_nat measurable_from_nat (hitProbability_le_one p target)
    (fun a => ?_) 0 (geometricStep_tendsto hp 0)
  · rw [wp_eq_lintegral, ← geometricSampler_eq_loop] at h
    rw [← lintegral_indicator_one (measurableSet_singleton target)]
    simpa [hitProbability, Set.indicator_apply] using h
  · rw [wp_eq_lintegral, geometricStep_eq, lintegral_bernoulliMeasure' _ _ _
      (by fun_prop (maxTransitionDepth := 2))]
    exact (hitProbability_step p target a).le

-- Both measures have mass one, so the singleton lower bounds give equality.
lemma geometricSampler_eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    geometricSampler p = geometricMeasure p := by
  have := geometricSampler_prob hp
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  apply Measure.le_of_singleton_le
  intro n
  rw [geometricMeasure_singleton hp,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.property.2) _),
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
  rw [← coe_symm_eq p, ← coe_toNNReal (σ p), ← coe_toNNReal p,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  exact geometricSampler_singleton_lower_bound hp n

/-- With no chance of success, the sampler has no terminating outputs. -/
lemma geometricSampler_zero : geometricSampler 0 = 0 := by
  rw [geometricSampler_eq_loop]
  refine le_antisymm ?_ (Measure.zero_le _)
  apply loop_le_of_prefixed measurable_from_nat (g := fun _ => 0) measurable_const
  intro a
  simp (disch := (apply measurable_fun_forInStep <;> fun_prop)) [geometricStep_eq, dirac_bind]

lemma geometricSampler_singleton {p : unitInterval} (hp : p ≠ 0) (k : ℕ) :
    geometricSampler p {k} = ENNReal.ofReal ((1 - p) ^ k * p) := by
  rw [geometricSampler_eq_geometricMeasure hp, geometricMeasure_singleton hp]

/-! ## Core `StateM` model

The loop follows core's `sumIntoState` example in
[tests/elab/intrinsicVerification.lean](https://github.com/leanprover/lean4/blob/v4.35.0/tests/elab/intrinsicVerification.lean#L114-L126).
We supply the invariant to `vcgen` in a separate specification proof, as in the binomial example
below. It states that the state equals the number of elements already processed. This example
uses only core Lean's `StateM`, `do`, WP rules, and tactics.
-/

/-- Increment the state once per list element, then return the state. -/
def countState (n : Nat) : StateM Nat Nat := do
  for _ in List.range n do
    modify (· + 1)
  get

@[spec] theorem countState_spec (n : Nat) :
    ⦃ fun s => s = 0 ⦄ countState n ⦃ fun result _ => result = n ⦄ := by
  vcgen [countState] invariants
  | inv1 => fun pref _ _ s => s = pref.length
  all_goals grind

-- Apply the specification at initial state zero to obtain the returned value.
theorem countState_run' (n : Nat) : (countState n).run' 0 = n := by
  simpa [Std.WP.StateT.wp_apply_eq, Std.WP.Id.wp_apply_eq, Id.run, Functor.map] using
    (countState_spec n).le_wp 0 rfl

/-! ## Binomial sampler -/

/-- Count successes in `n` independent Bernoulli trials. -/
noncomputable def binomialSampler (n : ℕ) (p : unitInterval) : Measure ℕ := rdo
  let mut successes := 0
  for _ in List.range n rdo
    let success ← bernoulli p
    if success then successes := successes + 1
  return successes

lemma binomialSampler_spec (n : ℕ) (p : unitInterval) (Q : ℕ → ℝ≥0∞) :
    ⦃ ∫⁻ k, Q k ∂binomial n p ⦄ binomialSampler n p ⦃ Q ⦄ := by
  unfold binomialSampler
  vcgen [bernoulli_spec] invariants
  | inv1 => fun _ suff successes => ∫⁻ k, Q (successes + k) ∂binomial suff.length p
  all_goals first
    | exact measurable_from_nat
    | fun_prop (maxTransitionDepth := 2)
    | simp (disch := exact measurable_fun_forInStep measurable_from_nat measurable_from_nat)
        [wp_eq_lintegral, lintegral_dirac', binomial_zero]
  simp [lintegral_binomial_succ, Nat.add_comm, Nat.add_left_comm]

lemma binomialSampler_prob (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (binomialSampler n p) := by
  is_markov

lemma binomialSampler_eq_binomial (n : ℕ) (p : unitInterval) :
    binomialSampler n p = binomial n p := by
  have := binomialSampler_prob n p
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  refine Measure.le_iff.mpr fun s hs => ?_
  have h := (binomialSampler_spec n p (s.indicator 1)).le_wp
  simpa [wp_eq_lintegral, lintegral_indicator_one hs] using h

lemma binomialSampler_singleton (n k : ℕ) (p : unitInterval) :
    binomialSampler n p {k} = ENNReal.ofReal ((n.choose k) * p ^ k * (1 - p) ^ (n - k)) := by
  rw [binomialSampler_eq_binomial, ProbabilityTheory.binomial_singleton]

-- Alternative proof using the proposed exact loop rule above. The main correctness proof
-- uses `vcgen` and `is_markov` and does not depend on this rule.
lemma wp_binomialSampler (n : ℕ) (p : unitInterval) (Q : ℕ → ℝ≥0∞) :
    wp (binomialSampler n p) Q estack⟨⟩ = ∫⁻ k, Q k ∂ProbabilityTheory.binomial n p := by
  simp only [binomialSampler, mBind_mPure]
  refine wp_mForIn_list
    (fun _ suff successes => ∫⁻ k, Q (successes + k) ∂binomial suff.length p)
    (by intros; exact measurable_from_nat) measurable_from_nat
    (by simp) (by intro b; simp [binomial_zero]) ?_
  intro pref cur suff hxs successes
  simp only [mBind, mPure]
  rw [wp_bind _ _ _ _ (measurable_of_countable _) (by
    exact measurable_fun_forInStep measurable_from_nat measurable_from_nat)]
  simp (disch := exact measurable_fun_forInStep measurable_from_nat measurable_from_nat)
    [wp_bernoulli, lintegral_binomial_succ, Nat.add_comm, Nat.add_left_comm]

/-! ## API observations

* The geometric proof needs an explicit name for the loop body to state its continuation-mass
  estimate. Relating this body to the source program is short, but it still exposes elaboration.
* The bounded WP rule separates the invariant calculation from the termination argument. No
  artificial deterministic bound on the number of coin flips is needed.
* The core `StateM` model uses `vcgen` with a prefix-length invariant. Applying its specification
  at state zero immediately gives the return-value equality.
* The binomial proof uses the existing generic `vcgen` list-loop rule. The invariant is the
  expected final reward with the remaining trials; preservation uses the binomial recurrence.
* `is_markov` proves normalization directly. The lower bounds for all postexpectations give
  domination, and probability measures related by domination are equal. No exact loop rule is
  needed for this argument.
* The exact WP rule and its alternative proof remain in this test file pending an API decision.
* One generated `ForInStep` match needs `fun_prop (maxTransitionDepth := 2)`. No additional
  measurability hypothesis is needed.
* This example uses `List.range`. It does not assess the unfinished range-iterator proof API.
-/

end TestNext.MeasureSamplers
