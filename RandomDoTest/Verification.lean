/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
import RandomDo.RDo.Loop
import RandomDo.WP.ForIn
import RandomDo.WP.Measure.WP
import Lean.Elab.Tactic.VCGen
meta import RandomDo.MeasurableSpaceMonad.ForInInstances.List
meta import RandomDo.WP.ForIn

/-!
# Verification annotations in `rdo`

These tests check how `vcgen` verifies assertions, loop invariants, and decreasing clauses in `rdo`.
Loop invariants can be written in the program or supplied to `vcgen`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false
set_option experimental.intrinsic true
set_option experimental.vcgen true

open MeasureTheory Measure Std.WP Filter
open MeasureTheory.WP ExpectationBounds
open scoped ENNReal Lean.Order Topology

namespace Test.Verification

-- This checks that `assert` can refer to a local variable and that `vcgen` generates goals
-- for both the assertion and the postcondition.
example (n : Nat) : Triple
    (rdo
      let k := n + 1
      assert k > 0
      return k : MId Nat)
    True (fun k ↦ k > 0) estack⟨⟩ := by
  vcgen
  all_goals first | fun_prop | omega

-- This checks that `vcgen` requires us to prove `False` for `assert False`, even when the
-- postcondition is just `True`.
/-- error: unsolved goals
case vc1
⊢ False -/
#guard_msgs in
example : Triple (rdo assert False : MId PUnit) True (fun _ ↦ True) estack⟨⟩ := by
  vcgen

-- This checks that importing `rdo` preserves the translation of `assert` in ordinary `do`.
example {m : Type → Type} [Monad m] [WPMonad m Prop EStack⟨⟩] (P : Prop) :
    (do assert P : m PUnit) = Gadget.assertGadget P := rfl

-- `bound` lets the same invariant use `True` for propositional assertions or
-- `atLeast 1` for `Measure`.
private noncomputable def sumWithInvariant {m : (α : Type) → [MeasurableSpace α] → Type}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    {Pred : Type} [Assertion Pred] [MeasurableSpace Pred]
    [WPMeasurableSpaceMonad m Pred EStack⟨⟩] (bound : Pred) (xs : List Nat) : m Nat := rdo
  let mut total := 0
  for x in xs invariant pref _ => bound ⊓ ⌜total = pref.sum⌝ rdo
    total := total + x
  assert ⌜total = xs.sum⌝
  return total

-- This checks that `vcgen` uses assertions and loop invariants while the monad is still abstract.
-- The invariant tracks the mutable total, and the final assertion follows from it.
example {m : (α : Type) → [MeasurableSpace α] → Type}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [WPMeasurableSpaceMonad m Prop EStack⟨⟩]
    (xs : List Nat) : Triple (sumWithInvariant (m := m) True xs)
      True (fun r ↦ r = xs.sum) estack⟨⟩ := by
  unfold sumWithInvariant
  vcgen
  all_goals first | fun_prop | exact measurable_from_nat | grind

-- This checks that the same annotated program also verifies with `Measure`'s expectation bounds.
-- The postcondition gives a probability lower bound of 1 for returning `xs.sum`.
example (xs : List Nat) : Triple (sumWithInvariant (m := Measure) (atLeast 1) xs)
    (atLeast 1) (fun r ↦ atLeast (if r = xs.sum then 1 else 0)) estack⟨⟩ := by
  unfold sumWithInvariant
  vcgen
  all_goals first
    | fun_prop
    | exact measurable_from_nat
    | exact measurable_fun_forInStep measurable_from_nat measurable_from_nat
    | simp_all +zetaDelta

section

variable {m : (α : Type) → [MeasurableSpace α] → Type}
  [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [WPMeasurableSpaceMonad m Prop EStack⟨⟩]

private def cappedCount {α : Type} (xs : List α) : m Nat := rdo
  let mut n := 0
  for _ in xs invariant pref _ => n ≤ pref.length ∧ n ≤ 2 rdo
    if n = 2 then break
    n := n + 1
  return n

-- This checks that `vcgen` verifies an invariant through both continuing and breaking
-- out of a loop. The returned count must satisfy the bound even when `break` skips the rest.
example {α : Type} (xs : List α) :
    Triple (cappedCount (m := m) xs) True (fun n ↦ n ≤ xs.length ∧ n ≤ 2) estack⟨⟩ := by
  simp only [cappedCount, mBind_mPure]
  vcgen
  all_goals first
    | fun_prop
    | grind [List.length_append, List.length_cons]

private def weightedCount {α : Type} (xs : List α) (weight : (a : α) → a ∈ xs → Nat) : m Nat := rdo
  let mut n := 0
  for h : a in xs invariant pref _ => n = pref.length rdo
    n := n + weight a h
  return n

-- This checks that `vcgen` uses the membership-aware loop rule: the body needs `h : a ∈ xs`
-- to call `weight`, and the invariant proves that weights of 1 count the whole list.
example {α : Type} (xs : List α) (weight : (a : α) → a ∈ xs → Nat)
    (hweight : ∀ a h, weight a h = 1) :
    Triple (weightedCount (m := m) xs weight) True (fun n ↦ n = xs.length) estack⟨⟩ := by
  simp only [weightedCount, mBind_mPure]
  vcgen
  all_goals first | fun_prop | grind [List.length_append, List.length_cons]

private def sumArray (xs : Array Nat) : m Nat := rdo
  let mut total := 0
  for x in xs invariant _ suff => total + suff.sum = xs.sum rdo
    total := total + x
  return total

-- This checks that the suffix in an inline array invariant contains exactly the entries
-- still to be added to the running sum.
example (xs : Array Nat) :
    Triple (sumArray (m := m) xs) True (fun r ↦ r = xs.sum) estack⟨⟩ := by
  simp only [sumArray, mBind_mPure]
  vcgen
  all_goals first | fun_prop | grind

private def lastMember {n : Nat} (xs : Vector Nat n) : m (Option {x // x ∈ xs}) := rdo
  let mut last : Option {x // x ∈ xs} := none
  for h : x in xs invariant pref _ => last.unattach = pref.getLast? rdo
    last := some ⟨x, h⟩
  return last

-- This checks that the loop returns the last element together with a proof that it belongs
-- to the original vector, and returns `none` for an empty vector.
example {n : Nat} (xs : Vector Nat n) :
    Triple (lastMember (m := m) xs) True
      (fun r ↦ r.unattach = xs.toList.getLast?) estack⟨⟩ := by
  simp only [lastMember, mBind_mPure]
  vcgen
  all_goals first
    | fun_prop
    | apply measurable_fun_forInStep <;> exact measurable_of_countable _
    | simp_all

private def sumAtIndices (xs indices : Array Nat)
    (valid : ∀ i ∈ indices, i < xs.size) : m Nat := rdo
  let mut total := 0
  for h : i in indices rdo
    total := total + xs[i]'(valid i h)
  return total

-- This checks that `vcgen` can verify a loop with a membership proof and no inline invariant.
-- The body uses `h : i ∈ indices` to prove that `xs[i]` is in bounds.
example (xs indices : Array Nat) (valid : ∀ i ∈ indices, i < xs.size) :
    Triple (sumAtIndices (m := m) xs indices valid) True
      (fun r ↦ r = (indices.toList.map (xs[·]!)).sum) estack⟨⟩ := by
  simp only [sumAtIndices, mBind_mPure]
  vcgen invariants
  | inv1 => fun pref _ total ↦ total = (pref.map (xs[·]!)).sum
  all_goals first | fun_prop | grind

private def countVector {α : Type} {n : Nat} (xs : Vector α n) : m Nat := rdo
  let mut count := 0
  for _ in xs rdo
    count := count + 1
  return count

-- This checks that an invariant supplied to `vcgen` proves the vector loop returns
-- its length `n` with probability one.
example {α : Type} {n : Nat} (xs : Vector α n) :
    Triple (countVector (m := Measure) xs) (exactly 1)
      (fun r ↦ exactly (if r = n then 1 else 0)) estack⟨⟩ := by
  simp only [countVector, mBind_mPure]
  vcgen invariants
  | inv1 => fun pref _ count ↦ exactly (if count = pref.length then 1 else 0)
  all_goals first
    | fun_prop
    | exact measurable_fun_forInStep measurable_from_nat measurable_from_nat
    | simp_all

end

private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem fairCoin_spec (Q : Bool → ExpectationBounds) :
    Triple fairCoin
      (between ((1 / 2) * (Q true).lb + (1 / 2) * (Q false).lb)
        ((1 / 2) * (Q true).ub + (1 / 2) * (Q false).ub)) Q estack⟨⟩ := by
  simp [Measure.triple_iff, fairCoin, lintegral_add_measure, lintegral_smul_measure]

private noncomputable def coinWithCounter (n : Nat) : Measure (Bool × Nat) := rdo
  let mut count := n
  count := count + 1
  assert atLeast (1 / 2)
  assert ⌜count = n + 1⌝
  let heads ← fairCoin
  return (heads, count)

-- This checks that a `Measure` program can combine a numerical assertion with a fact about an
-- updated mutable variable. `vcgen` proves a probability lower bound of 1/2 for heads and the
-- correct counter value.
example (n : Nat) : Triple (coinWithCounter n) (atLeast (1 / 2))
    (fun (heads, count) ↦ atLeast (if heads ∧ count = n + 1 then 1 else 0)) estack⟨⟩ := by
  unfold coinWithCounter
  vcgen [fairCoin_spec]
  all_goals first | fun_prop | simp_all [Measure.wp_eq_between_lintegrals, mPure]

private noncomputable def repeatFairCoin : Measure Unit := rdo
  while true invariant _ => atLeast 1 rdo
    if ← fairCoin then break
  return ()

-- This checks that `vcgen` verifies a fair-coin loop using its invariant and the fact that
-- the probability of continuing for n steps tends to zero. No `decreasing` clause is used.
example : Triple repeatFairCoin (atLeast 1) (fun _ ↦ atLeast 1) estack⟨⟩ := by
  let step : Unit → Measure (ForInStep Unit) := fun _ ↦
    (2 : ℝ≥0∞)⁻¹ • dirac (.done ⟨⟩) + (2 : ℝ≥0∞)⁻¹ • dirac (.yield ⟨⟩)
  have hstep : (fun _ : Unit ↦ fairCoin.bind (fun b ↦
      if b then dirac (ForInStep.done Unit.unit) else dirac (.yield Unit.unit))) = step := by
    funext u
    ext s hs
    rw [bind_apply hs (by fun_prop)]
    simp [step, fairCoin, lintegral_add_measure, lintegral_smul_measure]
  have htail (n : Nat) (u : Unit) : loopContinue step n u Set.univ = (2 : ℝ≥0∞)⁻¹ ^ n := by
    induction n generalizing u with
    | zero => simp
    | succ n ih =>
      rw [loopContinue_succ_apply_univ measurable_const]
      simp only [lintegral_add_measure, lintegral_smul_measure]
      rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
      rw [ForInStep.elim_done, ForInStep.elim_yield, ih]
      simp [pow_succ, mul_comm]
  unfold repeatFairCoin
  vcgen [mForInLoop_invariant_spec_of_bounded, fairCoin_spec]
  all_goals try (first | fun_prop | exact ⟨1, by simp⟩)
  · simp only [mBind, mPure]
    rw [hstep]
    simp_rw [htail]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  · simp (disch := apply measurable_fun_forInStep <;> fun_prop) only
      [Measure.wp_eq_between_lintegrals, mPure, lintegral_dirac']
    norm_num [← two_mul, ENNReal.mul_inv_cancel]

private def countdown (n : Nat) : MId Nat := rdo
  let mut remaining := n
  while remaining > 0
    invariant done => remaining ≤ n ∧ (done → remaining = 0)
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

-- This checks that `vcgen` uses the written invariant and decreasing clause to prove that
-- the countdown returns 0, including when it starts at 0.
example (n : Nat) : Triple (countdown n) True (fun r ↦ r = 0) estack⟨⟩ := by
  simp only [countdown, mBind_mPure]
  vcgen
  all_goals first
    | fun_prop
    | exact measurable_fun_forInStep (by fun_prop) (by fun_prop)
    | grind

private noncomputable def measureCountdown (n : Nat) : Measure Nat := rdo
  let mut remaining := n
  while remaining > 0
    invariant _ => atLeast 1
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

-- This checks that loop annotations also work with `Measure`'s expectation bounds.
-- Using the invariant and decreasing clause, `vcgen` lets us prove total mass at least 1.
example (n : Nat) : Triple (measureCountdown n) (atLeast 1) (fun _ ↦ atLeast 1) estack⟨⟩ := by
  simp only [measureCountdown, mBind_mPure]
  vcgen
  all_goals try fun_prop
  all_goals try (solve | simp_all)
  all_goals try exact measurable_fun_forInStep measurable_from_nat measurable_from_nat
  rename_i remaining bound h
  by_cases heq : remaining = bound
  · subst bound
    simp_all [Nat.sub_lt h Nat.zero_lt_one]
  · simp [heq]

-- This checks that `grind` can use an ordinary ENNReal inequality to prove a WP lattice
-- inequality for lower bounds, including translating the lattice meet into `min`.
example (a b c : ℝ≥0∞) (h : min a b ≤ c) :
    Lean.Order.PartialOrder.rel (Lean.Order.meet (atLeast a) (atLeast b)) (atLeast c) := by
  grind

-- This checks that `vcgen` and `simp` reduce a meet of lower bounds to the minimum.
example (a b : ℝ≥0∞) :
    Triple (rdo return ⟨⟩ : Measure PUnit) (Lean.Order.meet (atLeast a) (atLeast b))
      (fun _ ↦ atLeast (min a b)) estack⟨⟩ := by
  vcgen
  all_goals first
    | guard_target = Measurable (fun _ : PUnit ↦ atLeast (min a b)); fun_prop
    | simp

private def erasedSum (xs : List Nat) : MId Nat := rdo
  erased mut visited := 0
  erased mut ok : True := True.intro
  let mut total := 0
  for x in xs
    invariant pref _ => visited = pref.length ∧ total = pref.sum ∧ ok = True.intro
  rdo
    visited := visited + 1
    ok := True.intro
    total := total + x
    if total ≥ 4 then return total
  return total

-- This checks that an invariant can refer to erased mutable values and proofs alongside an
-- ordinary mutable variable, and that early return still works when the program is executed.
#guard (erasedSum [1, 3, 8]).run == 4

private def annotatedRepeat (x : Nat) : MId Nat := rdo
  let mut y := x
  repeat rdo
    invariant _ => True
    do
      y := y + 1
      break
  return y + 10

-- This checks that the parser keeps the final `return` outside the annotated `repeat` body.
-- After the increment and `break`, execution must continue and add 10.
#guard (annotatedRepeat 4).run == 15

private abbrev PairAssertions := (Nat × Nat) → Prop
private abbrev Assertions := Nat → PairAssertions

-- This checks that invariant binders `n` and `(lo, hi)` get their types from the assertion
-- language, even when two nested abbreviations hide its function type.
example {m : (α : Type) → [MeasurableSpace α] → Type}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [WPMeasurableSpaceMonad m Assertions EStack⟨⟩]
    (xs : List Nat) : m Unit := rdo
  for _ in xs invariant _ _ n (lo, hi) => n ≤ lo ∧ lo ≤ hi rdo
    mPure ()

end Test.Verification
