/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.RDo.Loop
import RandomDo.WP.ForIn
import Lean.Elab.Tactic.VCGen

/-!
# Generic unbounded-loop verification

The repeat-equation rule allows different state and result types without a loop instance.
The registered invariant-and-variant rule for `mForIn` works with stock `vcgen` while the loop
and WP implementations remain abstract. Countable discrete states discharge measurability
without imposing extra axioms on the loop implementation.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true
set_option linter.privateModule false

open MeasureTheory Std.WP

namespace TestNext.WP.Loop

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  {EPred : Type} [Assertion EPred] [WPMeasurableSpaceMonad m Prop EPred]

-- Different state/result types and no loop instance: only the recursive equation is needed.
example (run : Nat → m Bool)
    (run_eq : ∀ n, run n = if n = 0 then mPure true else run (n - 1))
    (n : Nat) (epost : EPred) : Triple (run n) True (fun b => b = true) epost := by
  refine MeasureTheory.WP.Spec.repeatM_of_eq (m := m) (run := run) (init := n)
    (f := fun a => mPure (if a = 0 then Sum.inr true else Sum.inl (a - 1))) ?_
    (Variant.ofMeasure (id : Nat → Nat))
    (RepeatInvariant.mk fun | .inl _ => True | .inr b => b = true) epost
      (by fun_prop) (by simp only [RepeatInvariant.mk_apply]; fun_prop) ?_
  · intro a
    rw [run_eq, mPure_mBind _ (measurable_fun_sum (by fun_prop) (by fun_prop))]
    split <;> rfl
  · intro a ma
    apply Triple.mPure _ ?_
      (measurable_fun_sum (measurable_of_countable _) (measurable_of_countable _))
    grind

variable [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m]

-- A nontrivial invariant/variant example for the registered generic rule.
def countdown (n : Nat) : m Nat := rdo
  let mut remaining := n
  while remaining > 0
    invariant done => remaining ≤ n ∧ (done → remaining = 0)
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

example (n : Nat) (epost : EPred) :
    Triple (countdown (m := m) n) True (fun r => r = 0) epost := by
  simp only [countdown, mBind_mPure]
  vcgen
  all_goals first
    | fun_prop
    | exact measurable_fun_forInStep (by fun_prop) (by fun_prop)
    | grind

end TestNext.WP.Loop
