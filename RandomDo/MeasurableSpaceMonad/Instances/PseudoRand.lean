/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.StdGen
public import RandomDo.MeasurableSpaceMonad.Lift
public import Mathlib.Control.Random

/-!
# Measurable space monads for pseudorandom sampling

This file defines a `MeasurableSpaceMonad` for pseudorandom sampling called `PseudoRand`
and a monad transformer version called `PseudoRandT`. They are essentially equivalent to
`StateM` and `StateT` respectively. The main use case of `PseudoRand` is to write `rdo`
code polymorphic in the measurable space monad, and use `Measure` to give it mathematical
semantics and `PseudoRand` to make it executable.

## Main definitions

* `PseudoRandT σ m`: a measurable space monad transformer for pseudorandom sampling with state `σ`
and base monad `m`.
* `PseudoRand σ`: a measurable space monad for pseudorandom sampling with state `σ`.

-/

@[expose] public section

universe u v

namespace MeasureTheory

/-- A measurable space monad transformer for pseudorandom sampling with state `σ`
and base monad `m`. -/
abbrev PseudoRandT (σ : Type) (m : Type u → Type v) :=
  Monad.toMeasurableSpaceMonad (RandGT σ m)

/-- A measurable space monad for pseudorandom sampling with state `σ`. -/
abbrev PseudoRand (σ : Type) := PseudoRandT σ Id

instance {σ : Type} [MeasurableSpace σ] {m : Type u → Type v}
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    {α : Type u} [MeasurableSpace α] : MeasurableSpace (PseudoRandT σ m α) :=
  inferInstanceAs (MeasurableSpace (ULift σ → Monad.toMeasurableSpaceMonad m (α × ULift σ)))

namespace PseudoRandT

variable {σ : Type} {m : Type u → Type v} {α β : Type u}
  [MeasurableSpace α] [MeasurableSpace β]

@[simp, grind =] theorem run_mPure [Monad m] (a : α) (s : ULift σ) :
    (mPure a : PseudoRandT σ m α).run s = pure (a, s) := rfl

@[simp, grind =] theorem run_mBind [Monad m] (x : PseudoRandT σ m α) (f : α → PseudoRandT σ m β)
    (s : ULift σ) : (x >>=ₘ f).run s = x.run s >>= fun p ↦ (f p.1).run p.2 := rfl

@[simp, grind =] theorem run_mMonadLift {n : Type u → Type*} [Monad m] [MonadLiftT n m]
    (x : Monad.toMeasurableSpaceMonad n α) (s : ULift σ) :
    (mMonadLift x : PseudoRandT σ m α).run s =
      (monadLift x : m α) >>= fun a ↦ pure (a, s) := rfl

variable [MeasurableSpace σ]

theorem mPure_def [Monad m] : (mPure : α → PseudoRandT σ m α) =
    fun a s ↦ (mPure (a, s) : Monad.toMeasurableSpaceMonad m (α × ULift σ)) := rfl

theorem mBind_def [Monad m] :
    (mBind : PseudoRandT σ m α → (α → PseudoRandT σ m β) → PseudoRandT σ m β) =
      fun x f s ↦ (x.run s : Monad.toMeasurableSpaceMonad m (α × ULift σ)) >>=ₘ
        fun p ↦ (f p.1).run p.2 := rfl

theorem mMonadLift_def [Monad m] :
    (mMonadLift : Monad.toMeasurableSpaceMonad m α → PseudoRandT σ m α) =
      fun x s ↦ x >>=ₘ fun a ↦
        (mPure (a, s) : Monad.toMeasurableSpaceMonad m (α × ULift σ)) := rfl

@[fun_prop] theorem measurable_mMonadLift [Monad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    Measurable (mMonadLift : Monad.toMeasurableSpaceMonad m α → PseudoRandT σ m α) := by
  rw [mMonadLift_def]
  fun_prop

@[fun_prop] theorem measurable_run_apply
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    (s : ULift σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × ULift σ))
      (fun x : PseudoRandT σ m α ↦ x.run s) :=
  measurable_pi_apply (X := fun _ : ULift σ ↦ Monad.toMeasurableSpaceMonad m (α × ULift σ)) s

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)] :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × ULift σ))
      (fun p : PseudoRandT σ m α × ULift σ ↦ p.1.run p.2) :=
  measurable_id.uncurry

instance {σ : Type} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonad (PseudoRandT σ m) := by
  apply LawfulMeasurableSpaceMonad.ofLawfulMonad (RandGT σ m)
  · intro α _
    rw [PseudoRandT.mPure_def]
    fun_prop
  · intro α β _ _ f hf
    rw [PseudoRandT.mBind_def]
    fun_prop

instance {σ : Type} [MeasurableSpace σ] {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m) (PseudoRandT σ m) :=
  .ofLawfulMonadLiftT m (RandGT σ m) (by fun_prop)

end PseudoRandT

end MeasureTheory
