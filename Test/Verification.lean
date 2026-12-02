/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.RDo.Loop
import RandomDo.WP.ForIn
import RandomDo.WP.Measure
import Lean.Elab.Tactic.VCGen

/-!
# Verification annotations in `rdo`

These tests check that `vcgen` uses assertions, loop invariants, and decreasing clauses written
in `rdo` programs.
-/

set_option linter.privateModule false
set_option experimental.intrinsic true
set_option experimental.vcgen true

open MeasureTheory Std.WP
open scoped ENNReal Lean.Order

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

-- `bound` lets the same invariant use `True` for propositional assertions or `1` for `Measure`.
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

-- This checks that the same annotated program also verifies with `Measure`'s ENNReal assertions.
-- The postcondition is 1 exactly when the returned total is `xs.sum`.
example (xs : List Nat) : Triple (sumWithInvariant (m := Measure) 1 xs)
    1 (fun r ↦ if r = xs.sum then 1 else 0) estack⟨⟩ := by
  unfold sumWithInvariant
  vcgen
  all_goals first
    | fun_prop
    | exact measurable_from_nat
    | exact measurable_fun_forInStep measurable_from_nat measurable_from_nat
    | simp_all +zetaDelta [Lean.Order.ofProp_ennreal_eq_ite]

private noncomputable def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem fairCoin_spec (Q : Bool → ℝ≥0∞) :
    Triple fairCoin ((1 / 2) * Q true + (1 / 2) * Q false) Q estack⟨⟩ := by
  constructor
  simp [fairCoin, Measure.wp_eq_lintegral, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac]

private noncomputable def coinWithCounter (n : Nat) : Measure (Bool × Nat) := rdo
  let mut count := n
  count := count + 1
  assert (1 / 2 : ℝ≥0∞)
  assert ⌜count = n + 1⌝
  let heads ← fairCoin
  return (heads, count)

-- This checks that a `Measure` program can combine a numerical assertion with a fact about an
-- updated mutable variable. `vcgen` proves a probability lower bound of 1/2 for heads and the
-- correct counter value.
example (n : Nat) : Triple (coinWithCounter n) (1 / 2)
    (fun (heads, count) ↦ if heads ∧ count = n + 1 then 1 else 0) estack⟨⟩ := by
  unfold coinWithCounter
  vcgen [fairCoin_spec]
  all_goals first | fun_prop | simp_all [Measure.wp_eq_lintegral, mPure]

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
    invariant _ => (1 : ℝ≥0∞)
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

-- This checks that loop annotations also work with `Measure`'s ENNReal assertions.
-- Using the invariant and decreasing clause, `vcgen` lets us prove total mass at least 1.
example (n : Nat) : Triple (measureCountdown n) 1 (fun _ ↦ 1) estack⟨⟩ := by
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
-- inequality, including translating the lattice meet into `min`.
example (a b c : ℝ≥0∞) (h : min a b ≤ c) :
    Lean.Order.PartialOrder.rel (Lean.Order.meet a b) c := by
  grind

-- This checks that `vcgen` simplifies the ENNReal lattice inequality automatically,
-- leaving only measurability of the postcondition to prove.
example (a b : ℝ≥0∞) :
    Triple (rdo return ⟨⟩ : Measure PUnit) (Lean.Order.meet a b)
      (fun _ ↦ min a b) estack⟨⟩ := by
  vcgen
  guard_target = Measurable (fun _ : PUnit ↦ min a b)
  fun_prop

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
