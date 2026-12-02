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
* `PseudoRandT.run`, `PseudoRand.run`: run a pseudorandom generator from an initial state,
returning its result and final state.
* `PseudoRandT.run'`, `PseudoRand.run'`: run a pseudorandom generator from an initial state,
returning only its result.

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

/-- Run a pseudorandom generator from an initial state, returning its result and final state. -/
@[inline] def run [Functor m] (x : PseudoRandT σ m α) (s : σ) : m (α × σ) :=
  (fun p ↦ (p.1, p.2.down)) <$> StateT.run x ⟨s⟩

/-- Run a pseudorandom generator from an initial state, returning only its result. -/
@[inline] def run' [Functor m] (x : PseudoRandT σ m α) (s : σ) : m α :=
  StateT.run' x ⟨s⟩

@[simp, grind =] theorem run'_eq [Functor m] [LawfulFunctor m]
    (x : PseudoRandT σ m α) (s : σ) : x.run' s = (·.1) <$> x.run s := by
  simp [run', StateT.run', run, StateT.run, Functor.map_map]

@[simp, grind =] theorem run_mPure [Monad m] [LawfulMonad m] (a : α) (s : σ) :
    (mPure a : PseudoRandT σ m α).run s = pure (a, s) := by
  simp [run, mPure]

@[simp, grind =] theorem run_mBind [Monad m] [LawfulMonad m]
    (x : PseudoRandT σ m α) (f : α → PseudoRandT σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>= fun p ↦ (f p.1).run p.2 := by
  simp [run, mBind, Bind.bind, StateT.run, StateT.bind, map_bind, bind_map_left]

@[simp, grind =] theorem run_mMonadLift {n : Type u → Type*} [Monad m] [LawfulMonad m]
    [MonadLiftT n m] (x : Monad.toMeasurableSpaceMonad n α) (s : σ) :
    (mMonadLift x : PseudoRandT σ m α).run s =
      (monadLift x : m α) >>= fun a ↦ pure (a, s) := by
  simp [run, mMonadLift, monadLift, MonadLift.monadLift, StateT.run, StateT.lift]

variable [MeasurableSpace σ]

theorem run_def [Monad m] [LawfulMonad m] :
    (run : PseudoRandT σ m α → σ → m (α × σ)) =
      fun x s ↦ (x ⟨s⟩ : Monad.toMeasurableSpaceMonad m (α × ULift σ)) >>=ₘ
        fun p ↦ (mPure (p.1, p.2.down) : Monad.toMeasurableSpaceMonad m (α × σ)) := by
  funext x s
  exact map_eq_pure_bind _ _

theorem run'_def [Monad m] [LawfulMonad m] :
    (run' : PseudoRandT σ m α → σ → m α) =
      fun x s ↦ (x ⟨s⟩ : Monad.toMeasurableSpaceMonad m (α × ULift σ)) >>=ₘ
        fun p ↦ (mPure p.1 : Monad.toMeasurableSpaceMonad m α) := by
  funext x s
  exact map_eq_pure_bind _ _

theorem mPure_def [Monad m] : (mPure : α → PseudoRandT σ m α) =
    fun a s ↦ (mPure (a, s) : Monad.toMeasurableSpaceMonad m (α × ULift σ)) := rfl

theorem mBind_def [Monad m] :
    (mBind : PseudoRandT σ m α → (α → PseudoRandT σ m β) → PseudoRandT σ m β) =
      fun x f s ↦ (x s : Monad.toMeasurableSpaceMonad m (α × ULift σ)) >>=ₘ
        fun p ↦ f p.1 p.2 := rfl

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

@[fun_prop] theorem measurable_run_apply [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun x : PseudoRandT σ m α ↦ x.run s) := by
  rw [run_def]
  fun_prop

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ]
    [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun p : PseudoRandT σ m α × σ ↦ p.1.run p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run_apply s

@[fun_prop] theorem measurable_run'_apply [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun x : PseudoRandT σ m α ↦ x.run' s) := by
  rw [run'_def]
  fun_prop

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ]
    [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun p : PseudoRandT σ m α × σ ↦ p.1.run' p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run'_apply s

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
    have := hf.uncurry (γ := Monad.toMeasurableSpaceMonad m (β × ULift σ))
    fun_prop

instance {σ : Type} [MeasurableSpace σ] {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m) (PseudoRandT σ m) :=
  .ofLawfulMonadLiftT m (RandGT σ m) (by fun_prop)

end PseudoRandT

/-- Run a pseudorandom generator from an initial state, returning its result and final state. -/
abbrev PseudoRand.run {σ : Type} {α : Type u} [MeasurableSpace α]
    (x : PseudoRand σ α) (s : σ) : α × σ :=
  (PseudoRandT.run x s).run

/-- Run a pseudorandom generator from an initial state, returning only its result. -/
abbrev PseudoRand.run' {σ : Type} {α : Type u} [MeasurableSpace α]
    (x : PseudoRand σ α) (s : σ) : α :=
  (PseudoRandT.run' x s).run

end MeasureTheory
