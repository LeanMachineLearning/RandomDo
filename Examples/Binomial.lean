/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import RandomDo.MeasurableSpaceMonad.ForInInstances.List
public import RandomDo.MeasurableSpaceMonad.List
public import RandomDo.RDo.Loop
public import RandomDo.Polymorphic.Distributions.Measure
public import RandomDo.Polymorphic.Distributions.VariatesIO
public import RandomDo.WP.Measure.WP
import Lean.Elab.Tactic.VCGen
meta import RandomDo.Polymorphic.Distributions.VariatesIO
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

open MeasureTheory Measure MeasureTheory.WP ProbabilityTheory HasBernoulli unitInterval Std.WP
  ExpectationBounds
open scoped ENNReal MeasureTheory.Measure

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

-- Run each program with the same pseudorandom generator and seed.
#eval VariatesIO.runWith (imperativeBinomial 10 0.25) 42
#eval VariatesIO.runWith (recursiveBinomial 10 0.25) 42
#eval VariatesIO.runWith (functionalBinomial 10 0.25) 42

end Examples

/-! ## ForMathlib

Measurable singletons for lists, Bernoulli integration, and the binomial recurrence.
-/

section ForMathlib

instance List.instMeasurableSingletonClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (List α) where
  measurableSet_singleton l := by
    simpa using (measurableEmbedding_ofFn l.length).measurableSet_image'
      (measurableSet_singleton l.get)

namespace ProbabilityTheory

private theorem lintegral_bernoulli (p : unitInterval)
    (Q : Bool → ℝ≥0∞) :
    ∫⁻ b, Q b ∂bernoulliMeasure true false p =
      toNNReal p * Q true + toNNReal (σ p) * Q false := by
  simp [bernoulliMeasure_def, ENNReal.smul_def (M := ℝ≥0∞)]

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

attribute [local simp] ProbabilityTheory.lintegral_bernoulli
attribute [local vcgen_simp] ProbabilityTheory.lintegral_bernoulli

namespace Examples.Binomial

@[spec] private theorem bernoulli_eq (p : unitInterval) :
    bernoulli (p : ℝ) = bernoulliMeasure true false p := by
  simp [bernoulli]

-- Exact expectations determine the distribution without a separate proof of total mass.
theorem imperative_eq_binomial (n : ℕ) (p : unitInterval) :
    imperativeBinomial n (p : ℝ) = binomial n p := by
  refine Measure.eq_of_forall_triple fun Q _ ↦ ?_
  vcgen [imperativeBinomial] invariants
  | inv1 => fun _ suff successes ↦ exactly (∫⁻ k, Q (successes + k) ∂binomial suff.length p)
  all_goals simp [measurable_of_countable, measurable_fun_forInStep, binomial_zero,
    lintegral_binomial_succ, Nat.add_comm, Nat.add_left_comm]

instance (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (imperativeBinomial (m := Measure) n (p : ℝ)) := by
  rw [imperative_eq_binomial]
  infer_instance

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

theorem recursive_eq_binomial (n : ℕ) (p : unitInterval) :
    recursiveBinomial n (p : ℝ) = binomial n p := by
  induction n with
  | zero => simp [recursiveBinomial, binomial_zero, mPure]
  | succ n ih =>
    refine Measure.eq_of_forall_triple fun Q _ ↦ ?_
    vcgen [recursiveBinomial]
    all_goals simp [ih, measurable_of_countable, lintegral_binomial_succ,
      lintegral_map measurable_from_nat measurable_from_nat]

theorem recursive_isProbabilityMeasure (n : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (recursiveBinomial (m := Measure) n (p : ℝ)) := by
  rw [recursive_eq_binomial]
  infer_instance

theorem functional_eq_binomial (n : ℕ) (p : unitInterval) :
    functionalBinomial n (p : ℝ) = binomial n p := by
  induction n with
  | zero => simp [functionalBinomial, binomial_zero, measurable_of_countable]
  | succ n ih =>
    calc
      functionalBinomial (n + 1) (p : ℝ) = bernoulli (p : ℝ) >>=ₘ fun b ↦
          (fun k ↦ k + if b then 1 else 0) <$>ₘ functionalBinomial n (p : ℝ) := by
        simp (disch := simp [measurable_of_countable]) only
          [functionalBinomial, List.replicate_succ, List.mMapM_cons, mMap_mBind,
            mBind_mPure_comp, mMap_mMap]
        simp [List.count_cons]
      _ = binomial (n + 1) p := by
        rw [ih, bernoulli_eq]
        apply Measure.ext_of_lintegral
        intro Q hQ
        simp only [mBind]
        rw [lintegral_bind (measurable_of_countable _).aemeasurable hQ.aemeasurable]
        simp [mMap, Function.comp_def, measurable_of_countable,
          lintegral_map, lintegral_binomial_succ]

end Examples.Binomial
