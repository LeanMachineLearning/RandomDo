/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.RDo.Loop
import RandomDo.WP.ForIn
import TestNext.WP.State
import TestNext.WP.PseudoRand
import RandomDo.Sampling.PCG64
import RandomDo.Sampling.StdGen
import Lean.Elab.Tactic.VCGen

/-!
# Stateful loop verification

The measurable state WP interpretation agrees definitionally with core's state interpretation,
including through named sampling wrappers. Stock `vcgen` verifies a loop that changes the
state at every iteration, proving both its return value and the final state.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true
set_option linter.privateModule false

open MeasureTheory Std.WP

namespace TestNext.WP.PseudoRandomLoop

private inductive TestTag

example {σ : Type} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {α : Type} [MeasurableSpace α] (x : PseudoRandM TestTag σ α)
    (post : α → σ → Prop) :
    wp x post estack⟨⟩ =
      @wp (StateM σ α) α (σ → Prop) EStack⟨⟩ _ _ inferInstance
        x.toState post estack⟨⟩ := rfl

example : WPMeasurableSpaceMonad PCG64M (NumLean.PCG64 → Prop) EStack⟨⟩ := inferInstance
example : WPMeasurableSpaceMonad StdGenM (StdGen → Prop) EStack⟨⟩ := inferInstance

def tick : PseudoRandM TestTag Nat PUnit := PseudoRandT.ofState fun s => (⟨⟩, s + 1)

theorem tick_spec (Q : PUnit → Nat → Prop) :
    Triple tick (fun s => Q ⟨⟩ (s + 1)) Q estack⟨⟩ := by
  constructor
  intro s h
  simpa [WP.wp, WP.trans, Lean.Order.PredTrans.apply_pushArg,
    Lean.Order.PredTrans.apply_mk, tick, PseudoRandT.run] using h

def ticks (n initial : Nat) : PseudoRandM TestTag Nat Nat := rdo
  let mut remaining := n
  while remaining > 0
    invariant done => fun (s : Nat) =>
      s + remaining = initial + n ∧ (done → remaining = 0)
    decreasing remaining
  rdo
    tick
    remaining := remaining - 1
  return remaining

example (n initial : Nat) :
    Triple (ticks n initial) (fun s => s = initial)
      (fun r s => r = 0 ∧ s = initial + n) estack⟨⟩ := by
  simp only [ticks, mBind_mPure]
  vcgen [tick_spec]
  all_goals first
    | fun_prop
    | exact measurable_fun_forInStep (measurable_of_countable _) (measurable_of_countable _)
    | grind

end TestNext.WP.PseudoRandomLoop
