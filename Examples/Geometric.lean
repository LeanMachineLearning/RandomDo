/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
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

-- Run the loop with a seeded pseudorandom generator.
#eval VariatesIO.runWith (geometric 0.25) 42

end Examples

/-! ## ForMathlib

Countability of loop steps, Bernoulli integration, and geometric masses using nonnegative
probability parameters.
-/

section ForMathlib

instance {α : Type*} [Countable α] : Countable (ForInStep α) :=
  (show Function.Injective (ForInStep.elim (Sum.inl (β := α)) Sum.inr) from by
    rintro (a | a) (b | b) <;> simp [ForInStep.elim]).countable

namespace ProbabilityTheory

lemma lintegral_bernoulliMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (a b : α) (p : unitInterval) (Q : α → ℝ≥0∞) :
    ∫⁻ x, Q x ∂bernoulliMeasure a b p = toNNReal p * Q a + toNNReal (σ p) * Q b := by
  simp [bernoulliMeasure_def, ENNReal.smul_def (M := ℝ≥0∞)]

theorem geometricMeasure_singleton_nnreal {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometricMeasure p {n} = ↑(toNNReal (σ p)) ^ n * toNNReal p := by
  rw [geometricMeasure_singleton hp, ← coe_symm_eq, ← coe_toNNReal (σ p), ← coe_toNNReal p]
  norm_cast
  exact ENNReal.ofReal_coe_nnreal

end ProbabilityTheory

end ForMathlib

/-! ## Geometric convergence for measure loops

A uniform bound `q < 1` on the mass of steps that continue gives geometric decay. The final lemma
exposes this criterion as a loop specification that can be selected explicitly in `vcgen`.
-/

namespace MeasureTheory.Measure

open Std.Internal
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] {f : α → Measure (ForInStep α)} {q : ℝ≥0∞}

theorem loopContinue_apply_univ_le_pow (hf : Measurable f)
    (hcontinue : ∀ a, ∫⁻ t, ForInStep.elim 0 1 t ∂f a ≤ q) (n : ℕ) (b : α) :
    loopContinue f n b Set.univ ≤ q ^ n := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ hf]
    calc
      _ ≤ ∫⁻ t, q ^ n * ForInStep.elim 0 1 t ∂f b :=
        lintegral_mono fun t ↦ by cases t <;> simp [ih]
      _ = q ^ n * ∫⁻ t, ForInStep.elim 0 1 t ∂f b :=
        lintegral_const_mul _ (by fun_prop)
      _ ≤ q ^ n * q := mul_le_mul' le_rfl (hcontinue b)
      _ = q ^ (n + 1) := (pow_succ _ _).symm

theorem tendsto_loopContinue_of_continue_le (hf : Measurable f) (hq : q < 1)
    (hcontinue : ∀ a, ∫⁻ t, ForInStep.elim 0 1 t ∂f a ≤ q) (b : α) :
    Tendsto (fun n ↦ loopContinue f n b Set.univ) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (fun _ ↦ bot_le)
    (fun n ↦ loopContinue_apply_univ_le_pow hf hcontinue n b)

/-- A loop specification for bounded lower invariants and a uniform continuation bound `q < 1`.
The postcondition in `hcontinue` assigns `0` to `.done` and `1` to `.yield`, bounding the mass of
another iteration. Select this rule explicitly in `vcgen`; it is not tagged `@[spec]`. -/
theorem mForIn_loop_spec_of_geometric (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hq : q < 1) (hf : Measurable (f ())) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (hcontinue : ∀ a, ⦃ atMost q ⦄ f () a
      ⦃ fun t ↦ exactly (ForInStep.elim 0 1 t); E ⦄)
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ := by
  refine mForIn_loop_spec_of_bounded l b f inv E hf hpost hbound ?_ step
  apply tendsto_loopContinue_of_continue_le hf hq
  intro a
  simpa using hcontinue a

end MeasureTheory.Measure

attribute [local simp, local vcgen_simp] ProbabilityTheory.lintegral_bernoulliMeasure

namespace Examples.Geometric

@[spec] private theorem bernoulli_eq (p : unitInterval) :
    bernoulli (p : ℝ) = bernoulliMeasure true false p := by simp [bernoulli]

/-- Probability of finishing with `target` failures, given the current failure count. -/
noncomputable def hitProbability (p : unitInterval) (target failures : ℕ) : ℝ≥0∞ :=
  if failures ≤ target then ↑(toNNReal (σ p)) ^ (target - failures) * toNNReal p else 0

/-- One trial, stopping on success or incrementing the failure count. -/
noncomputable def step (p : unitInterval) (failures : ℕ) : Measure (ForInStep ℕ) := rdo
  let success ← bernoulli (p : ℝ)
  if success then return .done failures
  else return .yield (failures + 1)

lemma geometric_eq_loop (p : unitInterval) : geometric (p : ℝ) = loop (step p) 0 := by
  simp only [geometric, mBind_mPure, ite_true]
  rfl

lemma step_eq (p : unitInterval) (failures : ℕ) :
    step p failures = bernoulliMeasure (.done failures) (.yield (failures + 1)) p := by
  simp only [step, mBind, mPure, ← apply_ite]
  rw [bind_dirac_eq_map _ (measurable_of_countable _), bernoulli_eq, map_bernoulliMeasure]
  rfl

lemma hitProbability_step (p : unitInterval) (target failures : ℕ) :
    hitProbability p target failures =
      toNNReal p * (if failures = target then 1 else 0) +
        toNNReal (σ p) * hitProbability p target (failures + 1) := by
  rcases lt_trichotomy failures target with h | rfl | h
  · have he : target - failures = target - (failures + 1) + 1 := by omega
    simp [hitProbability, h.le, h.ne, h, he, pow_succ, mul_comm, mul_left_comm]
  · simp [hitProbability]
  · simp [hitProbability, h.ne', h.not_ge, (Nat.lt_succ_of_lt h).not_ge]

lemma hitProbability_le_one (p : unitInterval) (target failures : ℕ) :
    hitProbability p target failures ≤ 1 := by
  unfold hitProbability
  split_ifs
  · exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (by positivity) (by exact_mod_cast (σ p).property.2))).trans
        (by exact_mod_cast p.property.2)
  · exact zero_le_one

-- Fix a possible final count `target`. The invariant is its remaining probability of being
-- reached; on exit, it becomes the indicator of `failures = target`. Both bounds are
-- proved in one `vcgen` call. The geometric rule reduces convergence to bounding the probability
-- of continuing for one iteration by `1 - p`.
theorem singleton_spec (p : unitInterval) (hp : p ≠ 0) (target : ℕ) :
    ⦃ exactly (hitProbability p target 0) ⦄
      geometric (m := Measure) (p : ℝ) ⦃ fun n ↦ exactly (if n = target then 1 else 0) ⦄ := by
  vcgen [geometric,
    Measure.mForIn_loop_spec_of_geometric (α := ℕ) (q := toNNReal (σ p))] invariants
  | inv1 => fun done failures ↦
      exactly (if done then (if failures = target then 1 else 0)
        else hitProbability p target failures)
  all_goals try exact measurable_of_countable _
  · exact_mod_cast (coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr
      (symm_eq_one.not.mpr hp)))
  · exact ⟨1, fun _ ↦ hitProbability_le_one _ _ _⟩
  · -- One iteration continues exactly when the Bernoulli trial fails.
    simp
  · simpa [measurable_of_countable] using hitProbability_step p target _

theorem singleton_nnreal {p : unitInterval} (hp : p ≠ 0) (target : ℕ) :
    geometric (m := Measure) (p : ℝ) {target} =
      ↑(toNNReal (σ p)) ^ target * toNNReal p := by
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
    IsProbabilityMeasure (geometric (p : ℝ)) := by
  rw [eq_geometricMeasure hp]
  infer_instance

-- With no chance of success, the loop never returns. This is why the theorem above needs
-- `p ≠ 0`, despite mathlib assigning a probability measure to `geometricMeasure 0`.
theorem zero : geometric (m := Measure) (0 : ℝ) = 0 := by
  have h (n failures : ℕ) : loopExit (step 0) n failures = 0 := by
    induction n generalizing failures <;>
      simp (disch := exact measurable_of_countable _) [loopExit, step_eq, *]
  simpa [loop, h] using geometric_eq_loop 0

-- Mathlib's convention counts failures before the first success, so the support starts at 0.
theorem singleton {p : unitInterval} (hp : p ≠ 0) (n : ℕ) :
    geometric (m := Measure) (p : ℝ) {n} = ENNReal.ofReal ((1 - p) ^ n * p) := by
  rw [eq_geometricMeasure hp, geometricMeasure_singleton hp]

end Examples.Geometric
