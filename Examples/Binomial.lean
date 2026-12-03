/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import RandomDo.MeasurableSpaceMonad.ForInInstances.List
public import RandomDo.MeasurableSpaceMonad.List
public import RandomDo.RDo.Loop
public import RandomDo.Sampling.Measure
public import RandomDo.Sampling.PCG64
public import RandomDo.Sampling.StdGen
public import RandomDo.WP.Measure
import RandomDo.Tactic.IsMarkov.Elab
import Lean.Elab.Tactic.VCGen
meta import RandomDo.Sampling.PCG64
meta import RandomDo.Sampling.StdGen
meta import RandomDo.MeasurableSpaceMonad.ForInInstances.List
meta import RandomDo.MeasurableSpaceMonad.List

/-!
# Sampling a binomial distribution

This file writes an example polymorphic `rdo` program which samples from a `Bin(n,p)` distribution
by summing `n` independent samples from a `Ber(p)` distribution.

-/

set_option experimental.vcgen true
set_option linter.hashCommand false

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli unitInterval Std.WP
open scoped ENNReal

namespace Examples

variable {m : (α : Type) → [MeasurableSpace α] → Type*} [MeasurableSpaceMonad m]
  {P : Type} [HasBernoulli m P]

/-- Count successes in `n` Bernoulli trials using a mutable counter and a list loop. -/
def imperativeBinomial (n : ℕ) (p : P) : m ℕ := rdo
  let mut successes := 0
  for _ in List.range n rdo
    let success ← bernoulli p
    if success then successes := successes + 1
  return successes

/-- Draw one Bernoulli trial and add its result to the successes in the remaining trials. -/
def recursiveBinomial (n : ℕ) (p : P) : m ℕ :=
  match n with
  | 0 => rdo return 0
  | n + 1 => rdo
    let success ← bernoulli p
    let successes ← recursiveBinomial n p
    return successes + if success then 1 else 0

/-- Draw a list of Bernoulli trials with `List.mMapM`, then count the successes. -/
def functionalBinomial (n : ℕ) (p : P) : m ℕ :=
  List.count true <$>ₘ (List.replicate n p).mMapM bernoulli

-- Examples of running with pseudorandom samplers
#eval PCG64M.runWithSeed 42 (imperativeBinomial 10 0.25)
#eval PCG64M.runWithSeed 42 (recursiveBinomial 10 0.25)
#eval PCG64M.runWithSeed 42 (functionalBinomial 10 0.25)
#eval StdGenM.runWithSeed 42 (imperativeBinomial 10 0.25)
#eval StdGenM.runWithSeed 42 (recursiveBinomial 10 0.25)
#eval StdGenM.runWithSeed 42 (functionalBinomial 10 0.25)

end Examples

/-! ## ForMathlib

Measurable singletons for lists and the binomial recurrence used in the proofs below.
-/

section ForMathlib

instance List.instMeasurableSingletonClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (List α) where
  measurableSet_singleton l := by
    simpa using (measurableEmbedding_ofFn l.length).measurableSet_image'
      (measurableSet_singleton l.get)

namespace ProbabilityTheory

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

end ForMathlib

namespace Examples.Binomial

@[spec] private theorem bernoulli_spec (p : unitInterval) (Q : Bool → ℝ≥0∞) :
    ⦃ toNNReal p * Q true + toNNReal (σ p) * Q false ⦄ bernoulli (m := Measure) p ⦃ Q ⦄ := by
  simp [Measure.triple_iff, bernoulli, bernoulliMeasure_def, ENNReal.smul_def (M := ℝ≥0∞)]

-- With `successes` already counted and `suff.length` trials left, the invariant averages
-- `Q (successes + k)` over the remaining binomial count `k`.
theorem imperative_spec (n : ℕ) (p : unitInterval) (Q : ℕ → ℝ≥0∞) :
    ⦃ ∫⁻ k, Q k ∂binomial n p ⦄
      imperativeBinomial (m := Measure) n p ⦃ Q ⦄ := by
  unfold imperativeBinomial
  vcgen invariants
  | inv1 => fun _ suff successes ↦ ∫⁻ k, Q (successes + k) ∂binomial suff.length p
  all_goals simp [measurable_of_countable, measurable_fun_forInStep, binomial_zero,
    lintegral_binomial_succ, Nat.add_comm, Nat.add_left_comm]

-- Every trial preserves total mass, which `is_markov` proves directly from the program.
instance (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (imperativeBinomial (m := Measure) n p) := by
  is_markov

-- The lower bounds hold for every postexpectation. Applying them to event indicators gives
-- domination of measures; equal total mass then gives equality.
theorem imperative_eq_binomial (n : ℕ) (p : unitInterval) :
    imperativeBinomial n p = binomial n p := by
  exact Measure.eq_of_forall_triple fun Q _ ↦ imperative_spec n p Q

-- The functional and recursive programs agree for every lawful measurable space monad,
-- so this also preserves the result and final state of a pseudorandom interpretation.
theorem functional_eq_recursive
    {m : (α : Type) → [MeasurableSpace α] → Type*} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m]
    {P : Type} [HasBernoulli m P] (n : ℕ) (p : P) :
    functionalBinomial (m := m) n p = recursiveBinomial n p := by
  induction n with
  | zero =>
    simp (disch := exact measurable_of_countable _) [functionalBinomial, recursiveBinomial]
  | succ n ih =>
    simp (disch := first | fun_prop | exact measurable_of_countable _)
      [recursiveBinomial, ← ih, functionalBinomial, List.replicate_succ, List.mMapM_cons,
        List.count_cons]

theorem recursive_spec (n : ℕ) (p : unitInterval) (Q : ℕ → ℝ≥0∞) :
    ⦃ ∫⁻ k, Q k ∂ProbabilityTheory.binomial n p ⦄
      recursiveBinomial (m := Measure) n p ⦃ Q ⦄ := by
  induction n generalizing Q with
  | zero =>
    unfold recursiveBinomial
    vcgen
    all_goals first | exact measurable_from_nat | simp [binomial_zero]
  | succ n ih =>
    unfold recursiveBinomial
    vcgen
    all_goals try exact measurable_of_countable _
    simp (disch := exact measurable_of_countable _) only [lintegral_binomial_succ,
      binderNameHint, mBind, mPure, wp_bind, wp_dirac, Nat.add_zero]
    gcongr <;> exact (ih _).le_wp

theorem recursive_isProbabilityMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (recursiveBinomial (m := Measure) n p) := by
  induction n <;> unfold recursiveBinomial <;> is_markov

theorem recursive_eq_binomial (n : ℕ) (p : unitInterval) :
    recursiveBinomial n p = ProbabilityTheory.binomial n p := by
  have := recursive_isProbabilityMeasure n p
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  have h := (recursive_spec n p (s.indicator 1)).le_wp
  simpa [wp_eq_lintegral, lintegral_indicator_one hs] using h

theorem functional_eq_binomial (n : ℕ) (p : unitInterval) :
    functionalBinomial n p = ProbabilityTheory.binomial n p := by
  rw [functional_eq_recursive, recursive_eq_binomial]

end Examples.Binomial
