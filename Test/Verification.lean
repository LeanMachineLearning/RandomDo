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
in `rdo` programs. They are inspired by Lean v4.35.0's `tests/elab/intrinsicVerification.lean`.
-/

set_option linter.privateModule false
set_option experimental.intrinsic true
set_option experimental.vcgen true

open MeasureTheory Std.WP
open scoped ENNReal

namespace Test.Verification

private def positiveSucc (n : Nat) : MId Nat := rdo
  let k := n + 1
  assert k > 0
  return k

-- This checks that `assert` can refer to a local variable and that `vcgen` generates goals
-- for both the assertion and the postcondition.
example (n : Nat) : Triple (positiveSucc n) True (fun k ↦ k > 0) estack⟨⟩ := by
  unfold positiveSucc
  vcgen
  all_goals first | fun_prop | omega

private def falseAssertion : MId PUnit := rdo
  assert False

-- This checks that `vcgen` requires us to prove `False` for `assert False`, even when the
-- postcondition is just `True`.
/-- error: unsolved goals
case vc1
⊢ False -/
#guard_msgs in
example : Triple falseAssertion True (fun _ ↦ True) estack⟨⟩ := by
  unfold falseAssertion
  vcgen

private def coreAssertion {m : Type → Type} [Monad m] [WPMonad m Prop EStack⟨⟩]
    (P : Prop) : m PUnit := do
  assert P

-- This checks that importing `rdo` preserves the translation of `assert` in ordinary `do`.
example {m : Type → Type} [Monad m] [WPMonad m Prop EStack⟨⟩] (P : Prop) :
    coreAssertion (m := m) P = Gadget.assertGadget P := rfl

private def sumWithInvariant (xs : List Nat) : MId Nat := rdo
  let mut total := 0
  for x in xs invariant pref _ => total = pref.sum rdo
    total := total + x
  return total

-- This checks that `vcgen` uses the written invariant to prove that the loop returns `xs.sum`.
-- The invariant refers to both the mutable total and the prefix already visited.
example (xs : List Nat) : Triple (sumWithInvariant xs) True (fun r ↦ r = xs.sum) estack⟨⟩ := by
  unfold sumWithInvariant
  vcgen
  all_goals first | fun_prop | grind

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

private noncomputable def returnUnit : Measure PUnit := rdo
  return ⟨⟩

-- This checks that `vcgen` simplifies the ENNReal lattice inequality automatically,
-- leaving only measurability of the postcondition to prove.
example (a b : ℝ≥0∞) :
    Triple returnUnit (Lean.Order.meet a b) (fun _ ↦ min a b) estack⟨⟩ := by
  vcgen [returnUnit]
  guard_target = Measurable (fun _ : PUnit ↦ min a b)
  fun_prop

private abbrev PairAssertions := (Nat × Nat) → Prop
private abbrev Assertions := Nat → PairAssertions

-- This checks that invariant binders `n` and `(lo, hi)` get their types from the assertion
-- language, even when two nested aliases hide its function type.
-- The WP instance is used only while elaborating the annotation, hence the linter exception.
@[nolint unusedArguments]
private def inferredAssertion {m : (α : Type) → [MeasurableSpace α] → Type}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [WPMeasurableSpaceMonad m Assertions EStack⟨⟩]
    (xs : List Nat) : m Unit := rdo
  for _ in xs invariant _ _ n (lo, hi) => n ≤ lo ∧ lo ≤ hi rdo
    mPure ()

end Test.Verification
