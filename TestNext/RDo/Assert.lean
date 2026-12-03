/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.RDo.Core
import TestNext.WP.State
import TestNext.WP.PseudoRand
import Lean.Elab.Tactic.VCGen

/-!
# Verification-assertion regressions

Check that assertions survive elaboration for `vcgen`, do not affect execution, infer state
binders, and leave ordinary `do` assertions to core's elaborator.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true
set_option linter.privateModule false

open MeasureTheory Std.WP

namespace TestNext.RDo.Assert

private inductive TestTag

-- The wrapper must remain in the elaborated program, rather than being replaced with `skip`.
example {m : (α : Type) → [MeasurableSpace α] → Type*} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    {EPred : Type*} [Assertion EPred] [WPMeasurableSpaceMonad m Prop EPred]
    (P : Prop) (next : m Nat) :
    (rdo assert P; next) = WP.assertGadget P >>=ₘ fun _ => next := rfl

-- Proof annotations do not impose measurability obligations on their contents.
example {m : (α : Type) → [MeasurableSpace α] → Type*} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    {EPred : Type*} [Assertion EPred] [WPMeasurableSpaceMonad m Prop EPred]
    {α : Type*} [MeasurableSpace α] (P : α → Prop) :
    Measurable (fun x => WP.assertGadget (m := m) (P x)) := by fun_prop

-- Unlike `assert!`, even an unprovable verification assertion does nothing when run.
example : (rdo assert False; return 7 : MId Nat) = (7 : Nat) := rfl

-- vcgen must check the assertion even when the final postcondition is trivial.
/-- error: unsolved goals
case vc1
⊢ False -/
#guard_msgs in
example : Triple (rdo assert False : MId PUnit) True (fun _ => True) estack⟨⟩ := by
  vcgen

private def positiveSucc (n : Nat) : MId Nat := rdo
  let n := n + 1
  assert 0 < n
  return n

example (n : Nat) : Triple (positiveSucc n) True (fun a => 0 < a) estack⟨⟩ := by
  unfold positiveSucc
  vcgen
  all_goals first | fun_prop | omega

-- The assertion language supplies the type of the unannotated state binder.
example (seed : Nat) :
    Triple (rdo assert s => s = seed : PseudoRandM TestTag Nat PUnit)
      (fun s => s = seed) (fun _ s => s = seed) estack⟨⟩ := by
  vcgen

example {n : Type → Type*} [Monad n] [WPMonad n Prop EStack⟨⟩] (P : Prop) :
    (do assert P : n PUnit) = Gadget.assertGadget P := rfl

end TestNext.RDo.Assert
