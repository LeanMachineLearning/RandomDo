/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.State
public import RandomDo.WP.MeasurableSpaceMonad

/-!
# Weakest preconditions of stateful computations

`MStateT σ m` lifts the weakest-precondition interpretation of its base monad to predicates
on the state. It follows core's `StateT` interpretation: the postcondition receives
both the returned value and the final state. For `MStateM`, this is definitionally core's
interpretation of `StateM σ`.

The state is countable with measurable singletons, as in the lawful measurable monad instance.
These assumptions ensure that a measurable state-indexed postcondition can be evaluated at
the state returned by the computation. They do not change execution or the logical loop model.
-/

@[expose] public section

open Lean.Order Std.WP

namespace MeasureTheory

universe u v w w'

-- These combine core's state interpretation and its monad laws. The adapted base monad
-- supplies the WP interpretation and measurable spaces on its outputs. Countable state with
-- measurable singletons makes evaluation at a varying state measurable, just as in the
-- existing lawful instance for `MStateT`.
#check Std.WP.StateT.wpInst
#check Std.WP.StateT.instWPMonad

instance MStateT.instWPMeasurableSpaceMonad
    {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    {Pred : Type w} {EPred : Type w'} [Assertion Pred] [MeasurableSpace Pred] [Assertion EPred]
    [WPMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m) Pred EPred] :
    WPMeasurableSpaceMonad (MStateT σ m) (σ → Pred) EPred where
  toWP α :=
    { trans := fun x => PredTrans.pushArg (fun s =>
        WP.trans (Prog := Monad.toMeasurableSpaceMonad m (α × σ)) (x s)) }
  measurable_wp {α} _ {_} hpost epost := by
    refine Measurable.of_eval fun s => ?_
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact (WPMeasurableSpaceMonad.measurable_wp (m := Monad.toMeasurableSpaceMonad m)
        hpost.uncurry epost).comp
          (measurable_pi_apply (X := fun _ : σ =>
            Monad.toMeasurableSpaceMonad m (α × σ)) s)
  mPure_le_wp_mPure a post epost hpost s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact WPMeasurableSpaceMonad.mPure_le_wp_mPure (m := Monad.toMeasurableSpaceMonad m)
      (a, s) (fun p => post p.1 p.2) epost hpost.uncurry
  mBind_le_wp_mBind x f post epost hf hpost s := by
    have := hf.uncurry (γ := Monad.toMeasurableSpaceMonad m _)
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact WPMeasurableSpaceMonad.mBind_le_wp_mBind (m := Monad.toMeasurableSpaceMonad m)
      (x s) (fun p => f p.1 p.2) (fun p => post p.1 p.2) epost
        (by fun_prop) hpost.uncurry

end MeasureTheory
