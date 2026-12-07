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

These lemmas reduce distribution equality to bounded expectations, prove termination from a bound
on continuing, and reuse termination in later proofs. Select the loop rules explicitly in `vcgen`.
-/

namespace MeasureTheory.Measure

open Std.Internal
open scoped NNReal

variable {α : Type*} [MeasurableSpace α] {f : α → Measure (ForInStep α)} {q : ℝ≥0∞}

/-- Exact specifications for measurable payoffs bounded by `1` determine a measure. -/
theorem eq_of_forall_triple_bounded {μ ν : Measure α}
    (h : ∀ Q : α → ℝ≥0∞, Measurable Q → (∀ a, Q a ≤ 1) →
      ⦃ exactly (∫⁻ a, Q a ∂ν) ⦄ μ ⦃ fun a ↦ exactly (Q a) ⦄) : μ = ν := by
  ext s hs
  simpa [hs, eq_comm] using
    h (s.indicator 1) (measurable_const.indicator hs) (Set.indicator_le_self _ _)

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

/-- A loop specification for bounded lower invariants after termination has been proved.
The body and loop must have total mass one. Select this rule explicitly in `vcgen`. -/
-- The mass-one assumptions are equations so `vcgen` generates proof goals instead of requiring
-- typeclass synthesis when selecting this rule.
theorem mForIn_loop_spec_of_probability (l : Lean.Loop) (b : α)
    (f : Unit → α → Measure (ForInStep α)) (inv : WhileInvariant α ExpectationBounds)
    (E : EStack⟨⟩) (hbody : ∀ a, f () a Set.univ = 1)
    (hterminates : (mForIn l b f) Set.univ = 1)
    (hf : Measurable (f ())) (hpost : Measurable (inv true))
    (hbound : ∃ C : ℝ≥0, ∀ a, (inv false a).lb ≤ C)
    (step : ∀ a, ⦃ inv false a ⦄ f () a
      ⦃ fun t ↦ match t with
        | .done a => inv true a
        | .yield a => inv false a; E ⦄) :
    ⦃ inv false b ⦄ mForIn l b f ⦃ fun a ↦ inv true a; E ⦄ := by
  refine mForIn_loop_spec_of_bounded l b f inv E hf hpost hbound ?_ step
  exact (isProbabilityMeasure_loop_iff_tendsto_loopContinue hf hbody b).mp
    (isProbabilityMeasure_iff.mpr hterminates)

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

-- It suffices to compare payoffs bounded by `1`. After `failures` failures, the invariant
-- averages the payoff over the remaining geometric count and is also bounded by `1`.
theorem eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    geometric (p : ℝ) = geometricMeasure p := by
  refine Measure.eq_of_forall_triple_bounded fun Q _ hQ_le_one ↦ ?_
  vcgen [geometric, Measure.mForIn_loop_spec_of_probability (α := ℕ)] invariants
  | inv1 => fun done failures ↦
      exactly (if done then Q failures else ∫⁻ k, Q (failures + k) ∂geometricMeasure p)
  case vc1 =>
    -- With no failures yet, the invariant is the expected payoff under `geometricMeasure p`.
    simp
  case vc3 =>
    -- Each iteration preserves total mass.
    simp [mBind, mPure, bernoulli,
      bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  case vc4 =>
    -- Reuse the termination theorem; the final `return` does not change the loop's measure.
    simpa [geometric, mBind_mPure] using (isProbabilityMeasure hp).measure_univ
  case vc7 =>
    -- The continuing invariant is bounded by `1`, since `Q ≤ 1` and the reference measure
    -- is a probability measure.
    exact ⟨1, fun a ↦ lintegral_le_const (Eventually.of_forall fun k ↦ hQ_le_one (a + k))⟩
  case vc8 failures =>
    -- One iteration preserves the invariant: `I(failures) = p * Q(failures) +
    -- (1 - p) * I(failures + 1)`, where `I(a)` is the expected payoff after `a` failures.
    simpa [measurable_of_countable, Nat.add_assoc, Nat.add_comm 1] using
      lintegral_geometricMeasure_eq hp (fun k ↦ Q (failures + k))
  case vc2 | vc5 | vc6 | vc9 | vc10 | vc11 | vc12 =>
    -- Measurability of the loop body, its branches, the final return and their postconditions.
    exact measurable_of_countable _

end Examples.Geometric
