/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import RandomDo.RDo.Loop
public import RandomDo.Sampling.Measure
public import RandomDo.Sampling.PCG64
public import RandomDo.Sampling.StdGen
public import RandomDo.WP.ForIn
public import RandomDo.WP.Measure
import Lean.Elab.Tactic.VCGen
meta import RandomDo.Sampling.PCG64
meta import RandomDo.Sampling.StdGen

/-!
# Sampling a geometric distribution

Count failures before the first successful Bernoulli trial. The same while loop can be run with
pseudorandom generators or interpreted as a measure. For a positive success probability, `vcgen`
and the vanishing probability of continuing the loop identify its law with `geometricMeasure`.

At probability zero the loop never exits and has zero measure. Mathlib instead defines
`geometricMeasure 0 = dirac 0`, so the distribution-equality theorem assumes `p ≠ 0`.
-/

set_option experimental.vcgen true
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli Std.WP unitInterval Filter
open scoped ENNReal Topology

namespace Examples

/-- Count failed Bernoulli trials before the first success. -/
def geometric {m : (α : Type) → [MeasurableSpace α] → Type*}
    [MeasurableSpaceMonad m] [MeasurableSpaceLoop m]
    {P : Type} [HasBernoulli m P] (p : P) : m ℕ := rdo
  let mut failures := 0
  while true rdo
    let success ← bernoulli p
    if success then break
    failures := failures + 1
  return failures

-- Run the same loop with different pseudorandom generators, each initialized with the same seed.
#eval PCG64M.runWithSeed 42 (geometric 0.25)
#eval StdGenM.runWithSeed 42 (geometric 0.25)

end Examples

/-! ## ForMathlib

Compare measures on a countable space by their singleton masses, and express geometric masses
using nonnegative probability parameters.
-/

section ForMathlib

namespace MeasureTheory.Measure

theorem le_of_singleton_le {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] {μ ν : Measure α} (h : ∀ a, μ {a} ≤ ν {a}) : μ ≤ ν := by
  rw [← sum_smul_dirac μ, ← sum_smul_dirac ν]
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  exact tsum_le_tsum fun a ↦ mul_le_mul' (h a) le_rfl

end MeasureTheory.Measure

namespace ProbabilityTheory

theorem geometricMeasure_singleton_nnreal {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n} = (toNNReal (σ p) : ℝ≥0∞) ^ n * toNNReal p := by
  rw [geometricMeasure_singleton hp,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.property.2) _),
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
  rw [← coe_symm_eq p, ← coe_toNNReal (σ p), ← coe_toNNReal p,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

end ProbabilityTheory

end ForMathlib

namespace Examples.Geometric

/-- Probability of finishing with `target` failures, given the current failure count. -/
noncomputable def hitProbability (p : unitInterval) (target failures : ℕ) : ℝ≥0∞ :=
  if failures ≤ target then (toNNReal (σ p) : ℝ≥0∞) ^ (target - failures) * toNNReal p else 0

/-- One trial, stopping on success or incrementing the failure count. -/
noncomputable def step (p : unitInterval) (failures : ℕ) : Measure (ForInStep ℕ) := rdo
  let success ← bernoulli p
  if success then return .done failures
  else return .yield (failures + 1)

lemma geometric_eq_loop (p : unitInterval) : geometric p = loop (step p) 0 := by
  simp only [geometric, mBind_mPure, ite_true]
  rfl

lemma step_eq (p : unitInterval) (failures : ℕ) :
    step p failures = toNNReal p • dirac (.done failures) +
      toNNReal (σ p) • dirac (.yield (failures + 1)) := by
  ext s hs
  simp only [step, mBind, mPure]
  rw [bind_apply hs (measurable_of_countable _).aemeasurable]
  simp [bernoulli, bernoulliMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac]

lemma step_prob (p : unitInterval) (failures : ℕ) : step p failures Set.univ = 1 := by
  simp [step_eq, ← ENNReal.coe_add]

lemma hitProbability_step (p : unitInterval) (target failures : ℕ) :
    hitProbability p target failures =
      toNNReal p * (if failures = target then 1 else 0) +
        toNNReal (σ p) * hitProbability p target (failures + 1) := by
  by_cases h : failures = target
  · subst failures
    simp [hitProbability]
  · by_cases hlt : failures < target
    · have he : target - failures = (target - (failures + 1)) + 1 := by omega
      simp [hitProbability, h, Nat.le_of_lt hlt, hlt, he, pow_succ, mul_left_comm, mul_comm]
    · simp [hitProbability, h, show ¬ failures ≤ target by omega,
        show ¬ failures + 1 ≤ target by omega]

private theorem bernoulli_spec (p : unitInterval) (Q : Bool → ℝ≥0∞) :
    ⦃ toNNReal p * Q true + toNNReal (σ p) * Q false ⦄
      bernoulli (m := Measure) p ⦃ Q ⦄ := by
  constructor
  simp [wp_eq_lintegral, bernoulli, bernoulliMeasure, lintegral_add_measure,
    lintegral_smul_measure, ENNReal.smul_def, -coe_nnreal_smul, lintegral_dirac]

-- Continuing for `n` iterations means that all `n` trials failed.
lemma loopContinue_univ (p : unitInterval) (n failures : ℕ) :
    loopContinue (step p) n failures Set.univ = (toNNReal (σ p) : ℝ≥0∞) ^ n := by
  induction n generalizing failures with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ measurable_from_nat]
    simp (disch := fun_prop) [step_eq, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac', ih, pow_succ, mul_comm, ENNReal.smul_def, -coe_nnreal_smul]

-- For a positive success probability, the probability of still looping tends to zero.
lemma tendsto_loopContinue {p : unitInterval} (hp : p ≠ 0) (failures : ℕ) :
    Tendsto (fun n ↦ loopContinue (step p) n failures Set.univ) atTop (𝓝 0) := by
  simp_rw [loopContinue_univ]
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  have hpos : (0 : ℝ) < p := by exact_mod_cast pos_iff_ne_zero.mpr hp
  exact_mod_cast (show (toNNReal (σ p) : ℝ) < 1 by simpa using sub_lt_self 1 hpos)

lemma hitProbability_le_one (p : unitInterval) (target failures : ℕ) :
    hitProbability p target failures ≤ 1 := by
  unfold hitProbability
  split
  · calc
      _ ≤ 1 * (toNNReal p : ℝ≥0∞) :=
        mul_le_mul' (pow_le_one₀ (by positivity) (by exact_mod_cast (σ p).property.2)) le_rfl
      _ ≤ 1 := by simpa using (show (toNNReal p : ℝ≥0∞) ≤ 1 by exact_mod_cast p.property.2)
  · simp

-- Fix a possible final count `target`. The invariant is its remaining probability of being
-- reached; on exit, it becomes the indicator of `failures = target`. `vcgen` checks the
-- one-step equation, boundedness, and the vanishing continuation probability.
theorem singleton_spec (p : unitInterval) (hp : p ≠ 0) (target : ℕ) :
    ⦃ hitProbability p target 0 ⦄
      Examples.geometric (m := Measure) p ⦃ fun n ↦ if n = target then 1 else 0 ⦄ := by
  unfold Examples.geometric
  vcgen [bernoulli_spec] invariants
  | inv1 => fun done failures ↦
      if done then (if failures = target then 1 else 0 : ℝ≥0∞)
      else hitProbability p target failures
  all_goals try first
    | fun_prop (maxTransitionDepth := 2)
    | exact measurable_from_nat
  · exact ⟨1, fun _ ↦ hitProbability_le_one _ _ _⟩
  · exact tendsto_loopContinue hp 0
  · simpa [mPure, wp_eq_lintegral, lintegral_dirac' _
      (measurable_fun_forInStep measurable_from_nat measurable_from_nat)] using
      (hitProbability_step p target _).le

theorem singleton_lower_bound {p : unitInterval} (hp : p ≠ 0) (target : ℕ) :
    (toNNReal (σ p) : ℝ≥0∞) ^ target * toNNReal p ≤
      Examples.geometric (m := Measure) p {target} := by
  have h := (singleton_spec p hp target).le_wp
  rw [wp_eq_lintegral] at h
  rw [← lintegral_indicator_one (measurableSet_singleton target)]
  simpa [hitProbability, Set.indicator_apply] using h

-- No probability mass is lost to nontermination when `p` is positive.
theorem isProbabilityMeasure {p : unitInterval} (hp : p ≠ 0) :
    IsProbabilityMeasure (Examples.geometric (m := Measure) p) := by
  rw [geometric_eq_loop]
  exact (isProbabilityMeasure_loop_iff_tendsto_loopContinue measurable_from_nat (step_prob p) 0).mpr
    (tendsto_loopContinue hp 0)

-- The singleton bounds from `vcgen` exhaust a probability measure, so they are equalities.
theorem eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    Examples.geometric p = geometricMeasure p := by
  have := isProbabilityMeasure hp
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  apply Measure.le_of_singleton_le
  intro n
  rw [geometricMeasure_singleton_nnreal hp]
  exact singleton_lower_bound hp n

-- With no chance of success, the loop never returns. This is why the theorem above needs
-- `p ≠ 0`, despite mathlib assigning a probability measure to `geometricMeasure 0`.
theorem zero : Examples.geometric (m := Measure) (0 : unitInterval) = 0 := by
  have h (n failures : ℕ) : loopExit (step 0) n failures = 0 := by
    induction n generalizing failures with
    | zero =>
      simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
        [loopExit, step_eq, dirac_bind]
    | succ n ih =>
      simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
        [loopExit, step_eq, dirac_bind, ih]
  simp [geometric_eq_loop, loop, h]

-- Mathlib's convention counts failures before the first success, so the support starts at 0.
theorem singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    Examples.geometric (m := Measure) p {n} = ENNReal.ofReal ((1 - p) ^ n * p) := by
  rw [eq_geometricMeasure hp, geometricMeasure_singleton hp]

end Examples.Geometric
