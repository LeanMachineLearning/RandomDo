/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import RandomDo.RDo.Loop
public import RandomDo.Polymorphic.Distributions.Measure
public import RandomDo.Polymorphic.Distributions.VariatesIO
public import RandomDo.WP.ForIn
public import RandomDo.WP.Measure.WP
import Lean.Elab.Tactic.VCGen
meta import RandomDo.Polymorphic.Distributions.VariatesIO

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

open MeasureTheory Measure MeasureTheory.WP ProbabilityTheory HasBernoulli Std.WP unitInterval
  Filter ExpectationBounds
open scoped ENNReal Topology MeasureTheory.Measure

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

-- Run the loop with a seeded pseudorandom generator.
#eval VariatesIO.runWith (geometric 0.25) 42

end Examples

/-! ## ForMathlib

Bernoulli integration and geometric masses using nonnegative probability parameters.
-/

section ForMathlib

namespace ProbabilityTheory

private theorem lintegral_bernoulli (p : unitInterval)
    (Q : Bool → ℝ≥0∞) :
    ∫⁻ b, Q b ∂bernoulliMeasure true false p =
      toNNReal p * Q true + toNNReal (σ p) * Q false := by
  simp [bernoulliMeasure_def, ENNReal.smul_def (M := ℝ≥0∞)]

theorem geometricMeasure_singleton_nnreal {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n} = (toNNReal (σ p) : ℝ≥0∞) ^ n * toNNReal p := by
  rw [geometricMeasure_singleton hp,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr p.property.2) _),
    ENNReal.ofReal_pow (sub_nonneg.mpr p.property.2)]
  rw [← coe_symm_eq p, ← coe_toNNReal (σ p), ← coe_toNNReal p,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

end ProbabilityTheory

end ForMathlib

attribute [local simp] ProbabilityTheory.lintegral_bernoulli
attribute [local vcgen_simp] ProbabilityTheory.lintegral_bernoulli

namespace Examples.Geometric

/-- Probability of finishing with `target` failures, given the current failure count. -/
noncomputable def hitProbability (p : unitInterval) (target failures : ℕ) : ℝ≥0∞ :=
  if failures ≤ target then (toNNReal (σ p) : ℝ≥0∞) ^ (target - failures) * toNNReal p else 0

/-- One trial, stopping on success or incrementing the failure count. -/
noncomputable def step (p : unitInterval) (failures : ℕ) : Measure (ForInStep ℕ) := rdo
  let success ← bernoulli (p : ℝ)
  if success then return .done failures
  else return .yield (failures + 1)

lemma geometric_eq_loop (p : unitInterval) : geometric (p : ℝ) = loop (step p) 0 := by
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

@[spec] private theorem bernoulli_eq (p : unitInterval) :
    bernoulli (m := Measure) (p : ℝ) = bernoulliMeasure true false p := by
  simp [bernoulli]

-- Continuing for `n` iterations means that all `n` trials failed.
lemma loopContinue_univ (p : unitInterval) (n failures : ℕ) :
    loopContinue (step p) n failures Set.univ = (toNNReal (σ p) : ℝ≥0∞) ^ n := by
  induction n generalizing failures with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ measurable_from_nat]
    simp [step_eq, lintegral_add_measure, lintegral_smul_measure,
      ih, pow_succ, mul_comm, ENNReal.smul_def, -coe_nnreal_smul]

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
-- reached; on exit, it becomes the indicator of `failures = target`. Both bounds are
-- proved in one `vcgen` call, using boundedness and the vanishing continuation probability.
theorem singleton_spec (p : unitInterval) (hp : p ≠ 0) (target : ℕ) :
    ⦃ 𝔼[if n = target then 1 else 0 | n ← geometric (p : ℝ)]
      is exactly (hitProbability p target 0) ⦄ := by
  unfold geometric
  vcgen [Measure.mForIn_loop_spec_of_bounded] invariants
  | inv1 => fun done failures ↦
      exactly (if done then (if failures = target then 1 else 0)
        else hitProbability p target failures)
  all_goals try first
    | fun_prop (maxTransitionDepth := 2)
    | exact measurable_from_nat
  · exact ⟨1, fun _ ↦ hitProbability_le_one _ _ _⟩
  · exact tendsto_loopContinue hp 0
  · simpa using hitProbability_step p target _

theorem singleton_nnreal {p : unitInterval} (hp : p ≠ 0) (target : ℕ) :
    geometric (m := Measure) (p : ℝ) {target} =
      (toNNReal (σ p) : ℝ≥0∞) ^ target * toNNReal p := by
  rw [← lintegral_indicator_one (measurableSet_singleton target)]
  symm
  simpa [Measure.triple_exactly_iff, hitProbability, Set.indicator_apply] using
    singleton_spec p hp target

-- The exact singleton probabilities identify the measure without a separate mass argument.
theorem eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    geometric (p : ℝ) = geometricMeasure p := by
  apply Measure.ext_of_singleton
  intro n
  rw [singleton_nnreal hp, geometricMeasure_singleton_nnreal hp]

-- No probability mass is lost to nontermination when `p` is positive.
theorem isProbabilityMeasure {p : unitInterval} (hp : p ≠ 0) :
    IsProbabilityMeasure (geometric (m := Measure) (p : ℝ)) := by
  rw [eq_geometricMeasure hp]
  infer_instance

-- With no chance of success, the loop never returns. This is why the theorem above needs
-- `p ≠ 0`, despite mathlib assigning a probability measure to `geometricMeasure 0`.
theorem zero : geometric (m := Measure) ((0 : unitInterval) : ℝ) = 0 := by
  have h (n failures : ℕ) : loopExit (step 0) n failures = 0 := by
    induction n generalizing failures with
    | zero =>
      simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
        [loopExit, step_eq, dirac_bind]
    | succ n ih =>
      simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
        [loopExit, step_eq, dirac_bind, ih]
  rw [geometric_eq_loop (0 : unitInterval)]
  simp [loop, h]

-- Mathlib's convention counts failures before the first success, so the support starts at 0.
theorem singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometric (m := Measure) (p : ℝ) {n} = ENNReal.ofReal ((1 - p) ^ n * p) := by
  rw [eq_geometricMeasure hp, geometricMeasure_singleton hp]

end Examples.Geometric
