/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
public import TestNext.WP.State

/-!
# Weakest preconditions of named sampling interpretations

A sampling tag selects primitive instances, while the base monad supplies the weakest-precondition
interpretation. Assertions use ordinary state values; the internal `ULift` does not appear in
the assertion language.
-/

@[expose] public section

open Lean.Order Std.WP

namespace MeasureTheory

universe u v w w' z

-- Adapted from the state interpretation, using the shared runner to keep `ULift` internal.
#check Std.WP.StateT.instWPMonad

instance PseudoRandT.instWPMeasurableSpaceMonad
    {tag : Type} {σ : Type z} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type (max u z) → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    {Pred : Type w} {EPred : Type w'} [Assertion Pred] [MeasurableSpace Pred] [Assertion EPred]
    [WPMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m) Pred EPred] :
    WPMeasurableSpaceMonad (PseudoRandT tag σ m) (σ → Pred) EPred where
  toWP α :=
    { trans := fun x => PredTrans.pushArg (fun s =>
        WP.trans (Prog := Monad.toMeasurableSpaceMonad m (α × σ)) (x.run s)) }
  measurable_wp {α} _ {_} hpost epost := by
    refine Measurable.of_eval fun s => ?_
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact (WPMeasurableSpaceMonad.measurable_wp (m := Monad.toMeasurableSpaceMonad m)
      hpost.uncurry epost).comp (PseudoRandT.measurable_run_apply s)
  mPure_le_wp_mPure a post epost hpost s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg, PseudoRandT.run_mPure]
    exact WPMeasurableSpaceMonad.mPure_le_wp_mPure (m := Monad.toMeasurableSpaceMonad m)
      (a, s) (fun p => post p.1 p.2) epost hpost.uncurry
  mBind_le_wp_mBind x f post epost hf hpost s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg, PseudoRandT.run_mBind]
    exact WPMeasurableSpaceMonad.mBind_le_wp_mBind (m := Monad.toMeasurableSpaceMonad m)
      (x.run s) (fun p => (f p.1).run p.2) (fun p => post p.1 p.2) epost
        (by fun_prop) hpost.uncurry

theorem PseudoRandT.wp_eq_toState
    {tag : Type} {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    {Pred : Type w} {EPred : Type w'} [Assertion Pred] [MeasurableSpace Pred] [Assertion EPred]
    [WPMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m) Pred EPred]
    {α : Type u} [MeasurableSpace α] (x : PseudoRandT tag σ m α)
    (post : α → σ → Pred) (epost : EPred) :
    wp x post epost = wp (Prog := MStateT σ m α) x.toState post epost := rfl

end MeasureTheory
