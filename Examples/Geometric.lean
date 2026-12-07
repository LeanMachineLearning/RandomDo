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

Count failures before the first successful Bernoulli trial. The same loop can be run with
pseudorandom generators or interpreted as a measure. For a positive success probability, we first
prove almost-sure termination, then reuse that proof to identify its law with `geometricMeasure`.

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
  repeat rdo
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

lemma lintegral_geometricMeasure_eq {p : unitInterval} (hp : p ≠ 0) (Q : ℕ → ℝ≥0∞) :
    ∫⁻ k, Q k ∂geometricMeasure p =
      toNNReal p * Q 0 + toNNReal (σ p) * ∫⁻ k, Q (k + 1) ∂geometricMeasure p := by
  simp_rw [lintegral_countable', geometricMeasure_singleton_nnreal hp]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp [pow_succ, mul_left_comm, mul_comm, ← ENNReal.tsum_mul_left]

end ProbabilityTheory

end ForMathlib

/-! ## Supporting WP lemmas

These lemmas prove termination from a uniform bound on the probability of continuing.
Select the geometric loop rule explicitly in `vcgen`.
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

-- Prove termination independently of the output distribution, using the constant invariant `1`.
theorem isProbabilityMeasure {p : unitInterval} (hp : p ≠ 0) :
    IsProbabilityMeasure (geometric (p : ℝ)) := by
  apply (Measure.isProbabilityMeasure_iff_triple_one _ ⊥).2
  vcgen [geometric, Measure.mForIn_loop_spec_of_geometric (α := ℕ) (q := toNNReal (σ p))] invariants
  | inv1 => fun _ _ ↦ exactly 1
  case vc2 =>
    -- The failure probability `1 - p` is strictly less than `1`.
    exact_mod_cast (coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr
      (symm_eq_one.not.mpr hp)))
  case vc5 =>
    -- The constant invariant is bounded by `1`.
    exact ⟨1, fun _ ↦ le_rfl⟩
  case vc6 =>
    -- The probability of continuing for another iteration is at most `1 - p`.
    simp
  case vc9 =>
    -- One iteration preserves total mass: its success and failure probabilities sum to `1`.
    simp [← ENNReal.coe_add]
  case vc1 | vc3 | vc4 | vc7 | vc8 | vc10 | vc11 | vc12 | vc13 =>
    -- Measurability of the loop body, its branches, the final return and their postconditions.
    exact measurable_of_countable _

-- Both measures have total mass one, so an upper bound for every expected payoff proves equality.
-- The loop invariant gives this upper bound without another termination or mass-preservation proof.
theorem eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    geometric (p : ℝ) = geometricMeasure p := by
  have := isProbabilityMeasure hp
  refine Measure.eq_of_forall_triple_atMost fun Q _ ↦ ?_
  vcgen [geometric] invariants
  | inv1 => fun done failures ↦
      if done then exactly (Q failures)
      else atMost (∫⁻ k, Q (failures + k) ∂geometricMeasure p)
  case vc1 =>
    -- Initially, the upper invariant is the expected payoff under the reference distribution.
    simp
  case vc6 =>
    -- An upper invariant has zero lower component, so no tail estimate is needed.
    simp
  case vc7 failures =>
    -- The geometric recurrence shows that one iteration preserves the upper invariant.
    simpa [measurable_of_countable, Nat.add_assoc, Nat.add_comm 1] using
      (lintegral_geometricMeasure_eq hp (fun k ↦ Q (failures + k))).ge
  case vc2 | vc3 | vc4 | vc5 | vc8 | vc9 | vc10 | vc11 =>
    -- Measurability of the body, branches, final return and postconditions.
    exact measurable_of_countable _

end Examples.Geometric
