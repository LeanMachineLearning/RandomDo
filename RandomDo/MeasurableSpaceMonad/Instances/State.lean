/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Control/State.lean`
* `Init/Control/Lawful/Instances.lean`

Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro
-/
module

public import RandomDo.MeasurableSpaceMonad.ForIn
public import RandomDo.MeasurableSpaceMonad.Lift

/-!
# Measurable space state monads

This file defines the measurable space monads `MStateT` and `MStateM` which are the
measurable space analogues of `StateT` and `StateM`.

## Main definitions

* `MStateT σ m`: a measurable space state monad transformer with state `σ` and base
  measurable space monad `m`.
* `MStateM σ`: a measurable space state monad with state `σ`.
* `MStateT.run`, `MStateM.run`: run from an initial state, returning the result and final state.
* `MStateT.run'`, `MStateM.run'`: run from an initial state, returning only the result.

## Implementation details

The base monad needs a measurable space on `α × σ`, so `MStateT σ m` requires a measurable space
on the state. For a core monad, `MStateT.ofMonad σ m` lets us run the same programs even when
the state has no measurable space.

We give `MStateT σ m α` the product measurable space on `σ → m (α × σ)`.
Thus a function `f : α → MStateT σ m β` is measurable if it is measurable in its first argument
for each fixed state. To prove the monad laws we need `(a, s) ↦ f a s` to be jointly measurable.
This follows when `σ` is countable and its singletons are measurable.
-/

@[expose] public section

universe u v w

namespace MeasureTheory

/-- A measurable space monad transformer with state `σ` and base measurable space monad `m`. -/
@[implicit_reducible] def MStateT (σ : Type u) [MeasurableSpace σ]
    (m : (α : Type u) → [MeasurableSpace α] → Type v) (α : Type u) [MeasurableSpace α] :
    Type (max u v) :=
  σ → m (α × σ)

/-- A measurable space monad with state `σ`. -/
abbrev MStateM (σ : Type u) [MeasurableSpace σ] := MStateT σ MId

namespace MStateT

variable {σ : Type u} [MeasurableSpace σ]
  {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- Analogue of core's `StateT.mk`. -/
@[always_inline, inline] def mk (x : σ → m (α × σ)) : MStateT σ m α := x

/-- Run from an initial state, returning the result and final state.
Analogue of core's `StateT.run`. -/
@[always_inline, inline] def run (x : MStateT σ m α) (s : σ) : m (α × σ) := x s

/-- Run from an initial state, returning only the result. Analogue of core's `StateT.run'`. -/
@[always_inline, inline] def run' [MeasurableSpaceFunctor m] (x : MStateT σ m α) (s : σ) : m α :=
  (·.1) <$>ₘ x s

@[ext, grind ext] theorem ext {x y : MStateT σ m α} (h : ∀ s, x.run s = y.run s) : x = y :=
  funext h

@[simp, grind =] theorem run_mk (x : σ → m (α × σ)) (s : σ) : (mk x).run s = x s := rfl

@[simp, grind =] theorem run'_eq [MeasurableSpaceFunctor m] (x : MStateT σ m α) (s : σ) :
    x.run' s = (·.1) <$>ₘ x.run s := rfl

theorem run_def : (run : MStateT σ m α → σ → m (α × σ)) = fun x s ↦ x s := rfl

theorem run'_def [MeasurableSpaceFunctor m] :
    (run' : MStateT σ m α → σ → m α) = fun x s ↦ (·.1) <$>ₘ x s := rfl

section

variable [MeasurableSpaceMonad m]

/-- Returns the given value without modifying the state. Typically used via `mPure`.
Analogue of core's `StateT.pure`. -/
@[always_inline, inline] protected def pure (a : α) : MStateT σ m α :=
  fun s ↦ mPure (a, s)

/-- Sequences two actions. Typically used via the `>>=ₘ` operator.
Analogue of core's `StateT.bind`. -/
@[always_inline, inline] protected def bind (x : MStateT σ m α) (f : α → MStateT σ m β) :
    MStateT σ m β :=
  fun s ↦ x s >>=ₘ fun (a, s) ↦ f a s

/-- Modifies the value returned by a computation. Typically used via the `<$>ₘ` operator.
Analogue of core's `StateT.map`. -/
@[always_inline, inline] protected def map (f : α → β) (x : MStateT σ m α) : MStateT σ m β :=
  fun s ↦ x s >>=ₘ fun (a, s) ↦ mPure (f a, s)

@[always_inline] instance : MeasurableSpaceMonad (MStateT σ m) where
  mPure := MStateT.pure
  mBind := MStateT.bind
  mMap := MStateT.map

/--
Retrieves the current value of the monad's mutable state.

This increments the reference count of the state, which may inhibit in-place updates.
Analogue of core's `StateT.get`.
-/
@[always_inline, inline] protected def get : MStateT σ m σ :=
  fun s ↦ mPure (s, s)

/-- Replaces the mutable state with a new value. Analogue of core's `StateT.set`. -/
@[always_inline, inline] protected def set (s : σ) : MStateT σ m PUnit :=
  fun _ ↦ mPure (⟨⟩, s)

/--
Applies a function to the current state that both computes a new state and a value. The new state
replaces the current state, and the value is returned.

Combining the read and write can avoid an extra reference to the state, which can inhibit
in-place updates. Analogue of core's `StateT.modifyGet`.
-/
@[always_inline, inline] protected def modifyGet (f : σ → α × σ) : MStateT σ m α :=
  fun s ↦ mPure (f s)

/-- Modify the current state by applying `f`. Analogue of core's `modify`. -/
@[always_inline, inline] protected def modify (f : σ → σ) : MStateT σ m PUnit :=
  MStateT.modifyGet fun s ↦ (⟨⟩, f s)

/-- Runs an action from the underlying monad without modifying the state.
Analogue of core's `StateT.lift`. -/
@[always_inline, inline] protected def lift (x : m α) : MStateT σ m α :=
  fun s ↦ x >>=ₘ fun a ↦ mPure (a, s)

instance : MeasurableSpaceMonadLift m (MStateT σ m) := ⟨MStateT.lift⟩

@[simp, grind =] theorem run_mPure (a : α) (s : σ) :
    (mPure a : MStateT σ m α).run s = mPure (a, s) := rfl

@[simp, grind =] theorem run_mBind (x : MStateT σ m α) (f : α → MStateT σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>=ₘ fun p ↦ (f p.1).run p.2 := rfl

@[simp, grind =] theorem run_get (s : σ) :
    (MStateT.get : MStateT σ m σ).run s = mPure (s, s) := rfl

@[simp, grind =] theorem run_set (s s' : σ) :
    (MStateT.set s' : MStateT σ m PUnit).run s = mPure (⟨⟩, s') := rfl

@[simp, grind =] theorem run_modify (f : σ → σ) (s : σ) :
    (MStateT.modify f : MStateT σ m PUnit).run s = mPure (⟨⟩, f s) := rfl

@[simp, grind =] theorem run_modifyGet (f : σ → α × σ) (s : σ) :
    (MStateT.modifyGet f : MStateT σ m α).run s = mPure (f s) := rfl

@[simp, grind =] theorem run_lift (x : m α) (s : σ) :
    (MStateT.lift x).run s = x >>=ₘ fun a ↦ mPure (a, s) := rfl

@[simp, grind =] theorem run_mMonadLift
    {n : (γ : Type u) → [MeasurableSpace γ] → Type w} [MeasurableSpaceMonadLiftT n m]
    (x : n α) (s : σ) :
    (mMonadLift x : MStateT σ m α).run s =
      (mMonadLift x : m α) >>=ₘ fun a ↦ mPure (a, s) := rfl

theorem mPure_def : (mPure : α → MStateT σ m α) = fun a s ↦ mPure (a, s) := rfl

theorem mBind_def :
    (mBind : MStateT σ m α → (α → MStateT σ m β) → MStateT σ m β) =
      fun x f s ↦ x s >>=ₘ fun p ↦ f p.1 p.2 := rfl

theorem mMonadLift_def :
    (mMonadLift : m α → MStateT σ m α) = fun x s ↦ x >>=ₘ fun a ↦ mPure (a, s) := rfl

end

section

variable [MeasurableSpace (m (α × σ))]

instance : MeasurableSpace (MStateT σ m α) :=
  inferInstanceAs (MeasurableSpace (σ → m (α × σ)))

theorem measurable_iff {δ : Type*} [MeasurableSpace δ] {f : δ → MStateT σ m α} :
    Measurable f ↔ ∀ s, Measurable fun x ↦ (f x).run s :=
  measurable_pi_iff

@[fun_prop] theorem measurable_mk :
    Measurable (mk : (σ → m (α × σ)) → MStateT σ m α) := measurable_id

@[fun_prop] theorem measurable_run_apply (s : σ) :
    Measurable (fun x : MStateT σ m α ↦ x.run s) :=
  measurable_pi_apply s

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : MStateT σ m α × σ ↦ p.1.run p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run_apply s

end

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]

section

variable [MeasurableSpaceFunctor m] [LawfulMeasurableSpaceFunctor m]

@[fun_prop] theorem measurable_run'_apply (s : σ) :
    Measurable (fun x : MStateT σ m α ↦ x.run' s) :=
  (measurable_mMap measurable_fst).comp (measurable_run_apply s)

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : MStateT σ m α × σ ↦ p.1.run' p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run'_apply s

end

variable [MeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad m]

@[simp, grind =] theorem run_mMap (f : α → β) (x : MStateT σ m α) (s : σ)
    (hf : Measurable f) :
    (f <$>ₘ x).run s = (fun p ↦ (f p.1, p.2)) <$>ₘ x.run s := by
  rw [← mBind_mPure_comp (m := m) (by fun_prop)]
  rfl

@[fun_prop] theorem measurable_set : Measurable (MStateT.set : σ → MStateT σ m PUnit) := by
  unfold MStateT.set
  fun_prop

@[fun_prop] theorem measurable_modifyGet :
    Measurable (MStateT.modifyGet : (σ → α × σ) → MStateT σ m α) := by
  unfold MStateT.modifyGet
  fun_prop

@[fun_prop] theorem measurable_modify :
    Measurable (MStateT.modify : (σ → σ) → MStateT σ m PUnit) := by
  unfold MStateT.modify
  fun_prop

@[fun_prop] theorem measurable_lift : Measurable (MStateT.lift : m α → MStateT σ m α) := by
  unfold MStateT.lift
  fun_prop

@[fun_prop] theorem measurable_mMonadLift :
    Measurable (mMonadLift : m α → MStateT σ m α) :=
  measurable_lift

instance [Countable σ] [MeasurableSingletonClass σ] :
    LawfulMeasurableSpaceMonad (MStateT σ m) where
  mMap_const := rfl
  id_mMap x := by
    funext s
    exact mBind_mPure (x s)
  measurable_mPure := by
    intro α _
    rw [mPure_def]
    fun_prop
  measurable_mBind := by
    intro α β _ _ f hf
    simp only [measurable_iff, run_mBind]
    intro s
    fun_prop
  mBind_mPure_comp _ _ := rfl
  mPure_mBind a f hf := by
    ext s
    rw [run_mBind, run_mPure, mPure_mBind _ (by fun_prop)]
  mBind_assoc x f g hf hg := by
    ext s
    simp (disch := fun_prop)

-- The direct lift from `MId` uses `mPure`, even when the base monad is itself `MId`.
instance : LawfulMeasurableSpaceMonadLiftT MId (MStateT σ m) where
  measurable_mMonadLift {_} _ :=
    measurable_iff.mpr fun _ ↦ measurable_mPure.comp measurable_prodMk_right
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind x f hf := by
    ext s
    simp only [mMonadLift, run_mBind, run_mPure, MId.run_mBind]
    rw [mPure_mBind _ (by fun_prop)]

variable [LawfulBindProd m σ]

@[grind =] theorem run_mBind_lift (x : m α) (f : α → MStateT σ m β) (s : σ)
    (hf : Measurable f) :
    (MStateT.lift x >>=ₘ f).run s = x >>=ₘ fun a ↦ (f a).run s := by
  rw [run_mBind, run_lift, mBind_mPure_comp measurable_prodMk_right]
  exact mBind_mMap_prodMk x s (fun p ↦ (f p.1).run p.2) (measurable_iff.mp hf)

instance : LawfulMeasurableSpaceMonadLift m (MStateT σ m) where
  measurable_mMonadLift {_} _ := measurable_lift
  mMonadLift_mPure a := by
    ext s
    simp (disch := fun_prop) [MeasurableSpaceMonadLift.mMonadLift]
  mMonadLift_mBind x f hf := by
    ext s
    simp (disch := fun_prop) only [MeasurableSpaceMonadLift.mMonadLift, run_mBind_lift,
      run_lift, mBind_assoc]

end MStateT

/-- Run from an initial state, returning the result and final state. -/
@[simp] abbrev MStateM.run {σ α : Type u} [MeasurableSpace σ] [MeasurableSpace α]
    (x : MStateM σ α) (s : σ) : α × σ :=
  (MStateT.run x s).run

/-- Run from an initial state, returning only the result. -/
@[simp] abbrev MStateM.run' {σ α : Type u} [MeasurableSpace σ] [MeasurableSpace α]
    (x : MStateM σ α) (s : σ) : α :=
  (MStateT.run' x s).run

namespace MStateT

/-- Wrap core's `StateT σ m` as a measurable space monad. When `σ` has a measurable space
this is definitionally equal to `MStateT σ (Monad.toMeasurableSpaceMonad m)`. Wrapping the
whole transformer also lets us run programs with no measurable space on the state. -/
abbrev ofMonad (σ : Type u) (m : Type u → Type v) :=
  Monad.toMeasurableSpaceMonad (StateT σ m)

namespace ofMonad

variable {σ : Type u} {m : Type u → Type v} {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/-- Run a wrapped core state action, returning its result and final state. -/
abbrev run (x : ofMonad σ m α) (s : σ) : m (α × σ) := StateT.run x s

/-- Run a wrapped core state action, returning only its result. -/
abbrev run' [Functor m] (x : ofMonad σ m α) (s : σ) : m α := StateT.run' x s

@[simp, grind =] theorem run'_eq [Functor m] (x : ofMonad σ m α) (s : σ) :
    x.run' s = (·.1) <$> x.run s := rfl

@[simp, grind =] theorem run_mPure [Monad m] (a : α) (s : σ) :
    (mPure a : ofMonad σ m α).run s = pure (a, s) := rfl

@[simp, grind =] theorem run_mBind [Monad m] (x : ofMonad σ m α) (f : α → ofMonad σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>= fun p ↦ (f p.1).run p.2 := rfl

@[simp, grind =] theorem run_mMonadLift {n : Type u → Type*} [Monad m] [MonadLiftT n m]
    (x : Monad.toMeasurableSpaceMonad n α) (s : σ) :
    (mMonadLift x : ofMonad σ m α).run s =
      (monadLift x : m α) >>= fun a ↦ pure (a, s) := rfl

end ofMonad

variable {σ : Type u} {m : Type u → Type v} {α : Type u} [MeasurableSpace α] [MeasurableSpace σ]

instance [MeasurableSpace (Monad.toMeasurableSpaceMonad m (α × σ))] :
    MeasurableSpace (ofMonad σ m α) :=
  inferInstanceAs (MeasurableSpace (MStateT σ (Monad.toMeasurableSpaceMonad m) α))

-- This is the identity between two presentations of the same state monad. Register it
-- directly as a `LiftT` so it cannot divert lifts from other core monads through `MStateT`.
instance :
    MeasurableSpaceMonadLiftT (MStateT σ (Monad.toMeasurableSpaceMonad m)) (ofMonad σ m) where
  mMonadLift x := x

-- Preserve core's interpretation of unbounded loops when the base is a core monad.
instance [Monad m] : MeasurableSpaceLoop (MStateT σ (Monad.toMeasurableSpaceMonad m)) :=
  inferInstanceAs (MeasurableSpaceLoop (MStateT.ofMonad σ m))

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (Monad.toMeasurableSpaceMonad m γ)]

@[fun_prop] theorem ofMonad.measurable_run_apply (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun x : ofMonad σ m α ↦ x.run s) :=
  MStateT.measurable_run_apply s

instance [Monad m] [LawfulMonad m] [Lean.Order.MonadTail m] :
    LawfulMeasurableSpaceLoop (MStateT σ (Monad.toMeasurableSpaceMonad m)) :=
  inferInstanceAs (LawfulMeasurableSpaceLoop (MStateT.ofMonad σ m))

instance [Monad m] :
    LawfulMeasurableSpaceMonadLiftT (MStateT σ (Monad.toMeasurableSpaceMonad m)) (ofMonad σ m) where
  measurable_mMonadLift {_} _ := measurable_id
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind _ _ _ := rfl

variable [Monad m] [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)]

instance [Countable σ] [MeasurableSingletonClass σ] :
    LawfulMeasurableSpaceMonad (MStateT.ofMonad σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonad (MStateT σ (Monad.toMeasurableSpaceMonad m)))

@[fun_prop] theorem ofMonad.measurable_run'_apply [LawfulMonad m] (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α) (fun x : ofMonad σ m α ↦ x.run' s) := by
  simp only [ofMonad.run'_eq, map_eq_pure_bind]
  exact (measurable_mBind (measurable_mPure.comp measurable_fst)).comp
    (ofMonad.measurable_run_apply s)

instance : LawfulMeasurableSpaceMonadLiftT MId (MStateT.ofMonad σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonadLiftT MId (MStateT σ (Monad.toMeasurableSpaceMonad m)))

instance [LawfulBindProd (Monad.toMeasurableSpaceMonad m) σ] :
    LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m) (MStateT.ofMonad σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m)
    (MStateT σ (Monad.toMeasurableSpaceMonad m)))

end MStateT

end MeasureTheory
