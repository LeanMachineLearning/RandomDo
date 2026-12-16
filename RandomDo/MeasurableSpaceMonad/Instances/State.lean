/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Control/Lawful/Instances.lean`

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro
-/
module

public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.MeasurableSpaceMonad.Lift

/-!
# Measurable space state monads

This file defines the measurable space monads `MStateT` and `MStateM` which are the
measurable space analogues of `StateT` and `StateM`.

## Main definitions

* `MStateT σ m`: a measurable space state monad transformer with state `σ` and base monad `m`.
* `MStateM σ`: a measurable space state monad with state `σ`.
* `MStateT.run`, `MStateM.run`: run from an initial state, returning the result and final state.
* `MStateT.run'`, `MStateM.run'`: run from an initial state, returning only the result.
-/

@[expose] public section

universe u v

namespace MeasureTheory

/-- A measurable space monad transformer with state `σ` and base monad `m`. -/
abbrev MStateT (σ : Type u) (m : Type u → Type v) :=
  Monad.toMeasurableSpaceMonad (StateT σ m)

/-- A measurable space monad with state `σ`. -/
abbrev MStateM (σ : Type u) := Monad.toMeasurableSpaceMonad (StateM σ)

-- No core analogue: use the function space's measurable space on stateful computations.
instance {σ : Type u} [MeasurableSpace σ] {m : Type u → Type v}
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    {α : Type u} [MeasurableSpace α] : MeasurableSpace (MStateT σ m α) :=
  inferInstanceAs (MeasurableSpace (σ → Monad.toMeasurableSpaceMonad m (α × σ)))

namespace MStateT

variable {σ : Type u} {m : Type u → Type v} {α β : Type u}
  [MeasurableSpace α] [MeasurableSpace β]

/-- Run from an initial state, returning the result and final state. -/
@[inline] def run (x : MStateT σ m α) (s : σ) : m (α × σ) := StateT.run x s

/-- Run from an initial state, returning only the result. -/
@[inline] def run' [Functor m] (x : MStateT σ m α) (s : σ) : m α := StateT.run' x s

@[simp, grind =] theorem run'_eq [Functor m]
    (x : MStateT σ m α) (s : σ) : x.run' s = (·.1) <$> x.run s := rfl

@[simp, grind =] theorem run_mPure [Monad m] (a : α) (s : σ) :
    (mPure a : MStateT σ m α).run s = pure (a, s) := rfl

@[simp, grind =] theorem run_mBind [Monad m]
    (x : MStateT σ m α) (f : α → MStateT σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>= fun p ↦ (f p.1).run p.2 := rfl

@[simp, grind =] theorem run_mMonadLift {n : Type u → Type*} [Monad m]
    [MonadLiftT n m] (x : Monad.toMeasurableSpaceMonad n α) (s : σ) :
    (mMonadLift x : MStateT σ m α).run s =
      (monadLift x : m α) >>= fun a ↦ pure (a, s) := rfl

theorem run_def : (run : MStateT σ m α → σ → m (α × σ)) = fun x s ↦ x s := rfl

variable [MeasurableSpace σ]

theorem run'_def [Monad m] [LawfulMonad m] :
    (run' : MStateT σ m α → σ → m α) =
      fun x s ↦ (x s : Monad.toMeasurableSpaceMonad m (α × σ)) >>=ₘ
        fun p ↦ (mPure p.1 : Monad.toMeasurableSpaceMonad m α) := by
  funext x s
  exact map_eq_pure_bind _ _

theorem mPure_def [Monad m] : (mPure : α → MStateT σ m α) =
    fun a s ↦ (mPure (a, s) : Monad.toMeasurableSpaceMonad m (α × σ)) := rfl

theorem mBind_def [Monad m] :
    (mBind : MStateT σ m α → (α → MStateT σ m β) → MStateT σ m β) =
      fun x f s ↦ (x s : Monad.toMeasurableSpaceMonad m (α × σ)) >>=ₘ
        fun p ↦ f p.1 p.2 := rfl

theorem mMonadLift_def [Monad m] :
    (mMonadLift : Monad.toMeasurableSpaceMonad m α → MStateT σ m α) =
      fun x s ↦ x >>=ₘ fun a ↦ (mPure (a, s) : Monad.toMeasurableSpaceMonad m (α × σ)) := rfl

-- Core has no measurability lemmas; the underlying operations are the ones checked above.
@[fun_prop] theorem measurable_mMonadLift [Monad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    Measurable (mMonadLift : Monad.toMeasurableSpaceMonad m α → MStateT σ m α) := by
  rw [mMonadLift_def]
  fun_prop

@[fun_prop] theorem measurable_run_apply
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)] (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun x : MStateT σ m α ↦ x.run s) := by
  rw [run_def]
  fun_prop

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)] :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun p : MStateT σ m α × σ ↦ p.1.run p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run_apply s

@[fun_prop] theorem measurable_run'_apply [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun x : MStateT σ m α ↦ x.run' s) := by
  rw [run'_def]
  fun_prop

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ]
    [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun p : MStateT σ m α × σ ↦ p.1.run' p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run'_apply s

instance {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonad (MStateT σ m) := by
  apply LawfulMeasurableSpaceMonad.ofLawfulMonad (StateT σ m)
  · intro α _
    rw [MStateT.mPure_def]
    fun_prop
  · intro α β _ _ f hf
    rw [MStateT.mBind_def]
    have := hf.uncurry (γ := Monad.toMeasurableSpaceMonad m (β × σ))
    fun_prop

instance {σ : Type u} [MeasurableSpace σ] {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m) (MStateT σ m) :=
  .ofLawfulMonadLiftT m (StateT σ m) (by fun_prop)

end MStateT

/-- Run from an initial state, returning the result and final state. -/
abbrev MStateM.run {σ α : Type u} [MeasurableSpace α] (x : MStateM σ α) (s : σ) : α × σ :=
  (MStateT.run x s).run

/-- Run from an initial state, returning only the result. -/
abbrev MStateM.run' {σ α : Type u} [MeasurableSpace α] (x : MStateM σ α) (s : σ) : α :=
  (MStateT.run' x s).run

end MeasureTheory
