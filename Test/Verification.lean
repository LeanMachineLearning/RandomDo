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
# Verification annotations must reach `vcgen`

Inspired by Lean v4.35.0's `tests/elab/intrinsicVerification.lean`. Running an annotated program
cannot establish that its annotations were retained: the verification gadgets have no runtime
effect. These tests instead prove specifications through `vcgen`, and check that an unprovable
assertion still produces an obligation. Both Prop and quantitative Measure assertions are used.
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

-- The assertion refers to the local value after the assignment, not the input n. vcgen must
-- expose the obligation n+1>0 and the postcondition about the returned value; arithmetic and
-- measurability tactics should finish both without manually unfolding the assertion gadget.
example (n : Nat) : Triple (positiveSucc n) True (fun k ↦ k > 0) estack⟨⟩ := by
  unfold positiveSucc
  vcgen
  all_goals first | fun_prop | omega

private def falseAssertion : MId PUnit := rdo
  assert False

-- True is an intentionally trivial final postcondition, but vcgen must still leave the goal
-- False from the assertion. If the annotation is dropped, only ordinary measurability goals
-- remain and this diagnostic check fails. This tests verification, not a runtime failure.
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

-- The rdo assertion handler shares core's syntax node. With only a core Monad/WPMonad
-- instance, it must defer to core and leave the ordinary assertion gadget in the generated term.
example {m : Type → Type} [Monad m] [WPMonad m Prop EStack⟨⟩] (P : Prop) :
    coreAssertion (m := m) P = Gadget.assertGadget P := rfl

private def sumWithInvariant (xs : List Nat) : MId Nat := rdo
  let mut total := 0
  for x in xs invariant pref _ => total = pref.sum rdo
    total := total + x
  return total

-- The invariant relates the mutable total to the consumed prefix. After vcgen, only
-- measurability and the empty/append sum identities should remain: no manually supplied
-- invariant or explicit Spec lemma. This catches losing the source annotation or confusing
-- the prefix and suffix when constructing its function over the loop state.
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

-- The exit flag must be true precisely when the loop finishes; the mutable `remaining` must
-- be the current value in both clauses. The supplied invariant and decrease must let vcgen
-- prove return=0 for every n, including zero, without asking us to invent either annotation.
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

-- The same annotation machinery must accept ENNReal assertions, not assume Prop or core's
-- loop semantics. With constant postcondition 1, this triple asks for total mass at least one.
-- vcgen must use the registered measurable-loop rule and the written decrease to prove it;
-- the remaining obligations are measurability and strict decrease on a continuing step.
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

private abbrev PairAssertions := (Nat × Nat) → Prop
private abbrev Assertions := Nat → PairAssertions

-- This is an elaboration test: the annotation's untyped n and pair pattern must get their
-- types from WPMeasurableSpaceMonad. Unfolding only the outer alias is insufficient, because
-- another function type is hidden behind PairAssertions. Core 4.35.0 rejects such aliases;
-- our normalized assertion-language lookup must accept them without explicit binder types.
-- The WP instance is used to infer those binders but is absent from the resulting program.
@[nolint unusedArguments]
private def inferredAssertion {m : (α : Type) → [MeasurableSpace α] → Type}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [MeasurableSpace Assertions] [WPMeasurableSpaceMonad m Assertions EStack⟨⟩]
    (xs : List Nat) : m Unit := rdo
  for _ in xs invariant _ _ n (lo, hi) => n ≤ lo ∧ lo ≤ hi rdo
    mPure ()

end Test.Verification
