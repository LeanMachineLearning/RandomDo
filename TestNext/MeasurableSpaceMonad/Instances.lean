/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.MeasurableSpaceMonad.Instances.Measure
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import RandomDo.RDo.Core

/-!
# Integration of the supported monads with `rdo`

These tests check the meaning of a measure program, state threading in a sampler, and
measurability automation through the sampler's lawful instance.
-/

set_option linter.privateModule false

open MeasureTheory

universe u v

private inductive TestTag

-- Returning a measurable function of a draw denotes its pushforward measure.
example {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (f : α → β) (hf : Measurable f) :
    (rdo
      let a ← μ
      return f a : Measure β) = μ.map f :=
  Measure.bind_dirac_eq_map μ hf

-- Evaluation through a measure's function coercion must compose with a measurable family.
example {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {μ : ι → α → Measure β} (hμ : ∀ i, Measurable (μ i))
    {s : Set β} (hs : MeasurableSet s) : Measurable (fun a => ∑' i, μ i a s) := by
  fun_prop

-- The countable-sum rule must also work before evaluating the resulting measure.
example {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {μ : ι → α → Measure β} (hμ : ∀ i, Measurable (μ i)) :
    Measurable (fun a => Measure.sum fun i => μ i a) := by
  fun_prop

-- The transformer preserves both results, the final state, and the base monad's effects.
-- No measurable space or countability assumption is needed on the state for execution.
example {σ : Type} {m : Type → Type v} [Monad m] [LawfulMonad m] (draw : StateT σ m Nat) (s : σ) :
    (rdo
      let a ← PseudoRandT.ofState draw
      let b ← PseudoRandT.ofState draw
      return (a, b) : PseudoRandT TestTag σ m (Nat × Nat)).run s = (do
      let a ← draw
      let b ← draw
      return (a, b) : StateT σ m (Nat × Nat)).run s := by
  simp only [PseudoRandT.run_mBind, PseudoRandT.run_mPure, PseudoRandT.run_ofState,
    StateT.run_bind, StateT.run_pure]
  rfl

-- This checks that `fun_prop` proves measurability of the public runner at a fixed state,
-- without assuming countable state.
example {σ : Type u} [MeasurableSpace σ] {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)]
    {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (f : β → PseudoRandT TestTag σ m α) (hf : Measurable f) (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun b ↦ (f b).run s) := by
  fun_prop

-- Measurability automation works for any countable state type with measurable singletons.
example {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → PseudoRandM TestTag σ β) (g : β → γ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : PseudoRandM TestTag σ α => (rdo
      let a ← x
      let b ← f a
      return g b : PseudoRandM TestTag σ γ)) := by
  fun_prop

-- The transformer combines the core monad laws with measurability from its base.
example {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)]
    {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (f : α → PseudoRandT TestTag σ m β) (g : β → γ) (hf : Measurable f)
    (hg : Measurable g) :
    Measurable (fun x : PseudoRandT TestTag σ m α => (rdo
      let a ← x
      let b ← f a
      return g b : PseudoRandT TestTag σ m γ)) := by
  fun_prop

-- Instance inference also works with a non-Id base: another state transformer.
example : LawfulMeasurableSpaceMonad (PseudoRandT TestTag Nat (StateM Bool)) :=
  inferInstance

-- The workaround must preserve effects and agree with ordinary `do` for an adapted core monad.
example (x : Option Nat) :
    (rdo
      let start ← PseudoRandT.ofState (get : StateM Nat Nat)
      match (dependent := true) x with
      | none =>
        PseudoRandT.ofState (set (start + 1) : StateM Nat Unit)
        return start
      | some k =>
        PseudoRandT.ofState (set (start + k) : StateM Nat Unit)
        return k : PseudoRandM TestTag Nat Nat).toState =
    (do
      let start ← get
      match (dependent := true) x with
      | none =>
        set (start + 1)
        return start
      | some k =>
        set (start + k)
        return k : StateM Nat Nat) := by
  cases x <;> rfl
