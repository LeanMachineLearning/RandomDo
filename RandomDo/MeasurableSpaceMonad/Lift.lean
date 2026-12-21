/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1
and v4.37.0) and modified to work with measurable space monads. The original code is in the
following files of the `src` directory of Lean 4, with the notices below:
* `Init/Prelude.lean`
* `Init/Control/Basic.lean`
* `Init/Control/Lawful/Basic.lean`
* `Init/Control/Lawful/Instances.lean`
* `Init/Control/Lawful/MonadLift/Basic.lean`
* `Init/Control/Lawful/MonadLift/Instances.lean`
* `Init/Control/Lawful/MonadLift/Lemmas.lean`
* `Init/Data/Iterators/Internal/LawfulMonadLiftFunction.lean`

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro, Sebastian Ullrich

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro

Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Paul Reichert

Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.MeasurableSpaceMonad.Defs

import Init.Data.Iterators.Internal.LawfulMonadLiftFunction

/-!
# Lifting between measurable space monads

This file defines the classes `MeasurableSpaceMonadLift` and `MeasurableSpaceMonadLiftT` for lifting
computations from one measurable space monad to another, `MeasurableSpaceMonadFunctor` and
`MeasurableSpaceMonadFunctorT` for lifting polymorphic transformations of computations, and
`MeasurableSpaceMonadControl` and `MeasurableSpaceMonadControlT` for lifting higher-order operations
that run computations from the outer monad in the inner monad. They play the role of Lean core's
`MonadLift`, `MonadLiftT`, `MonadFunctor`, `MonadFunctorT`, `MonadControl`, and `MonadControlT`
respectively.

Users should specify new liftings via instances of `MeasurableSpaceMonadLift`,
`MeasurableSpaceMonadFunctor`, or `MeasurableSpaceMonadControl`. When using these liftings, one
should generally request an instance of the corresponding class with the `T` suffix, which is the
reflexive transitive closure of the original class.

## Main definitions

* `MeasurableSpaceMonadLift`: a lifting operation between two measurable space monads.
* `MeasurableSpaceMonadLiftT`: the reflexive transitive closure of `MeasurableSpaceMonadLift`.
* `MeasurableSpaceMonadFunctor`: lifts a transformation of actions from one measurable space
  monad to another.
* `MeasurableSpaceMonadFunctorT`: the reflexive transitive closure of `MeasurableSpaceMonadFunctor`.
* `MeasurableSpaceMonadControl`: lifts higher-order operations by letting the inner monad run
  actions from the outer monad and return their results and state.
* `MeasurableSpaceMonadControlT`: the reflexive transitive closure of `MeasurableSpaceMonadControl`.
* `LawfulMeasurableSpaceMonadLift`: a `Prop`-valued typeclass which asserts that the `mMonadLift`
  of a `MeasurableSpaceMonadLift` is measurable and preserves the monad operations.
* `LawfulMeasurableSpaceMonadLiftT`: a `Prop`-valued typeclass which asserts that the `mMonadLift`
  of a `MeasurableSpaceMonadLiftT` is measurable and preserves the monad operations.
-/

@[expose] public section

namespace MeasureTheory

universe u v w

/-- Computations in the measurable space monad `m` can be run in the measurable space monad `n`.
Analogue of core's `MonadLift`. -/
class MeasurableSpaceMonadLift
    (m : semiOutParam ((α : Type u) → [MeasurableSpace α] → Type v))
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- Translates an action from `m` into `n`. -/
  mMonadLift {α : Type u} [MeasurableSpace α] : m α → n α

/-- Computations in the measurable space monad `m` can be run in the measurable monad `n`.
Unlike `do` notation, `rdo` notation can't currently automatically insert these translations.

This is the reflexive, transitive closure of `MeasurableSpaceMonadLift`. Clients that require one
measurable space monad to be liftable into another should request an instance of
`MeasurableSpaceMonadLiftT`. New instances should instead be defined for `MeasurableSpaceMonadLift`
itself. Analogue of core's `MonadLiftT`. -/
class MeasurableSpaceMonadLiftT
    (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- Translates an action from `m` into `n`. -/
  mMonadLift {α : Type u} [MeasurableSpace α] : m α → n α

export MeasurableSpaceMonadLiftT (mMonadLift)

@[inherit_doc mMonadLift]
abbrev mLiftM := @mMonadLift

@[always_inline]
instance (m n o) [MeasurableSpaceMonadLift n o] [MeasurableSpaceMonadLiftT m n] :
    MeasurableSpaceMonadLiftT m o where
  mMonadLift x := MeasurableSpaceMonadLift.mMonadLift (m := n) (mMonadLift x)

@[always_inline]
instance (m) : MeasurableSpaceMonadLiftT m m where
  mMonadLift x := x

-- This instance is set to low priority so that the composition and identity instances
-- are preferred.
instance (priority := low) {m : Type u → Type v} {n : Type u → Type w} [MonadLiftT m n] :
    MeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m)
      (Monad.toMeasurableSpaceMonad n) where
  mMonadLift := monadLift

instance {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpacePure m] :
    MeasurableSpaceMonadLiftT MId m where
  mMonadLift x := MeasurableSpacePure.mPure x.run

@[simp] theorem mMonadLift_self {m : (α : Type u) → [MeasurableSpace α] → Type v}
    {α : Type u} [MeasurableSpace α] (x : m α) : mMonadLift x = x := rfl

@[simp] theorem mLiftM_mId {m : (α : Type u) → [MeasurableSpace α] → Type v}
    [MeasurableSpacePure m] {α : Type u} [MeasurableSpace α] (x : MId α) :
    (mLiftM x : m α) = mPure x.run := rfl

/--
A way to interpret a fully polymorphic function in `m` into `n`. Such a function can be thought of
as one that may change the effects in `m`, but can't do so based on specific values that are
provided.

Clients of `MeasurableSpaceMonadFunctor` should typically use `MeasurableSpaceMonadFunctorT`,
which is the reflexive, transitive closure of `MeasurableSpaceMonadFunctor`. New instances should
be defined for `MeasurableSpaceMonadFunctor`. Analogue of core's `MonadFunctor`.
-/
class MeasurableSpaceMonadFunctor
    (m : semiOutParam ((α : Type u) → [MeasurableSpace α] → Type v))
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- Lifts a fully polymorphic transformation of `m` into `n`. -/
  mMonadMap {α : Type u} [MeasurableSpace α] :
    ({β : Type u} → [MeasurableSpace β] → m β → m β) → n α → n α

/--
A way to interpret a fully polymorphic function in `m` into `n`. Such a function can be thought of
as one that may change the effects in `m`, but can't do so based on specific values that are
provided.

This is the reflexive, transitive closure of `MeasurableSpaceMonadFunctor`. It automatically
chains together `MeasurableSpaceMonadFunctor` instances as needed. Clients should typically use
`MeasurableSpaceMonadFunctorT`. New instances should be defined for `MeasurableSpaceMonadFunctor`.
Analogue of core's `MonadFunctorT`.
-/
class MeasurableSpaceMonadFunctorT
    (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- Lifts a fully polymorphic transformation of `m` into `n`. -/
  mMonadMap {α : Type u} [MeasurableSpace α] :
    ({β : Type u} → [MeasurableSpace β] → m β → m β) → n α → n α

export MeasurableSpaceMonadFunctorT (mMonadMap)

@[always_inline]
instance (m n o) [MeasurableSpaceMonadFunctor n o] [MeasurableSpaceMonadFunctorT m n] :
    MeasurableSpaceMonadFunctorT m o where
  mMonadMap f := MeasurableSpaceMonadFunctor.mMonadMap (m := n) (mMonadMap (m := m) f)

instance measurableSpaceMonadFunctorRefl (m) : MeasurableSpaceMonadFunctorT m m where
  mMonadMap f := f

@[simp, grind =] theorem mMonadMap_refl {m : (α : Type u) → [MeasurableSpace α] → Type v}
    {α : Type u} [MeasurableSpace α] (f : ∀ {β}, [MeasurableSpace β] → m β → m β) :
    mMonadMap @f = @f α _ := rfl

/--
A way to lift a computation from one measurable space monad to another while providing the lifted
computation with a means of interpreting computations from the outer monad. This provides a means
of lifting higher-order operations automatically.

Clients should typically use `mControl` or `mControlAt`, which request an instance of
`MeasurableSpaceMonadControlT`, the reflexive, transitive closure of `MeasurableSpaceMonadControl`.
New instances should be defined for `MeasurableSpaceMonadControl` itself.
Analogue of core's `MonadControl`.
-/
class MeasurableSpaceMonadControl
    (m : semiOutParam ((α : Type u) → [MeasurableSpace α] → Type v))
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- A type that can be used to reconstruct both a returned value and any state used by the
  outer monad. -/
  mStM : Type u → Type u
  /-- The measurable space on the returned value and state. -/
  [instMeasurableSpace : ∀ α, [MeasurableSpace α] → MeasurableSpace (mStM α)]
  /-- Lifts an action from the inner monad `m` to the outer monad `n`. The inner monad has access
  to a reverse lifting operator that can run an `n` action, returning a value and state together. -/
  mLiftWith {α : Type u} [MeasurableSpace α] :
    (({β : Type u} → [MeasurableSpace β] → n β → m (mStM β)) → m α) → n α
  /-- Lifts an action that returns a state and a value in the inner monad to an action in the
  outer monad. The extra state information is used to restore the results of effects from the
  reverse lift passed to `mLiftWith`'s parameter. -/
  mRestoreM {α : Type u} [MeasurableSpace α] : m (mStM α) → n α

attribute [reducible] MeasurableSpaceMonadControl.mStM
attribute [instance_reducible, instance] MeasurableSpaceMonadControl.instMeasurableSpace

/--
A way to lift a computation from one measurable space monad to another while providing the lifted
computation with a means of interpreting computations from the outer monad. This provides a means
of lifting higher-order operations automatically.

Clients should typically use `mControl` or `mControlAt`, which request an instance of
`MeasurableSpaceMonadControlT`, the reflexive, transitive closure of `MeasurableSpaceMonadControl`.
New instances should be defined for `MeasurableSpaceMonadControl` itself.
Analogue of core's `MonadControlT`.
-/
class MeasurableSpaceMonadControlT
    (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (n : (α : Type u) → [MeasurableSpace α] → Type w) where
  /-- A type that can be used to reconstruct both a returned value and any state used by the
  outer monad. -/
  mStM : Type u → Type u
  /-- The measurable space on the returned value and state. -/
  [instMeasurableSpace : ∀ α, [MeasurableSpace α] → MeasurableSpace (mStM α)]
  /-- Lifts an action from the inner monad `m` to the outer monad `n`. The inner monad has access
  to a reverse lifting operator that can run an `n` action, returning a value and state together. -/
  mLiftWith {α : Type u} [MeasurableSpace α] :
    (({β : Type u} → [MeasurableSpace β] → n β → m (mStM β)) → m α) → n α
  /-- Lifts an action that returns a state and a value in the inner monad to an action in the
  outer monad. The extra state information is used to restore the results of effects from the
  reverse lift passed to `mLiftWith`'s parameter. -/
  mRestoreM {α : Type u} [MeasurableSpace α] : mStM α → n α

attribute [reducible] MeasurableSpaceMonadControlT.mStM
attribute [instance_reducible, instance] MeasurableSpaceMonadControlT.instMeasurableSpace

export MeasurableSpaceMonadControlT (mStM mLiftWith mRestoreM)

@[always_inline]
instance (m n o) [MeasurableSpaceMonadControl n o] [MeasurableSpaceMonadControlT m n] :
    MeasurableSpaceMonadControlT m o where
  mStM α := mStM m n (MeasurableSpaceMonadControl.mStM n o α)
  instMeasurableSpace α :=
    MeasurableSpaceMonadControlT.instMeasurableSpace (m := m) (n := n)
      (MeasurableSpaceMonadControl.mStM n o α)
  mLiftWith f := MeasurableSpaceMonadControl.mLiftWith fun x₂ ↦ mLiftWith fun x₁ ↦ f (x₁ ∘ x₂)
  mRestoreM := MeasurableSpaceMonadControl.mRestoreM ∘ mRestoreM

instance (m : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpacePure m] :
    MeasurableSpaceMonadControlT m m where
  mStM α := α
  instMeasurableSpace _ := inferInstance
  mLiftWith f := f fun x ↦ x
  mRestoreM x := mPure x

/--
Lifts an operation from an inner measurable space monad to an outer measurable space monad,
providing it with a reverse lifting operator that allows outer monad computations to be run in
the inner monad. The lifted operation must return the extra information needed to reconstruct
the reverse lift's effects in the outer monad. This information is determined by `mStM`.

This function takes the inner monad as an explicit parameter. Use `mControl` to infer the monad.
Analogue of core's `controlAt`.
-/
@[always_inline, inline]
def mControlAt (m : (α : Type u) → [MeasurableSpace α] → Type v)
    {n : (α : Type u) → [MeasurableSpace α] → Type w} [MeasurableSpaceMonadControlT m n]
    [MeasurableSpaceBind n] {α : Type u} [MeasurableSpace α]
    (f : ({β : Type u} → [MeasurableSpace β] → n β → m (mStM m n β)) → m (mStM m n α)) : n α :=
  mLiftWith f >>=ₘ mRestoreM

/--
Lifts an operation from an inner measurable space monad to an outer measurable space monad,
providing it with a reverse lifting operator that allows outer monad computations to be run in
the inner monad. The lifted operation must return the extra information needed to reconstruct
the reverse lift's effects in the outer monad. This information is determined by `mStM`.

This function takes the inner monad as an implicit parameter. Use `mControlAt` to specify it
explicitly.
Analogue of core's `control`.
-/
@[always_inline, inline]
def mControl {m : (α : Type u) → [MeasurableSpace α] → Type v}
    {n : (α : Type u) → [MeasurableSpace α] → Type w} [MeasurableSpaceMonadControlT m n]
    [MeasurableSpaceBind n] {α : Type u} [MeasurableSpace α]
    (f : ({β : Type u} → [MeasurableSpace β] → n β → m (mStM m n β)) → m (mStM m n α)) : n α :=
  mControlAt m f

section Lawful

/-- Asserts that the `mMonadLift` of a `MeasurableSpaceMonadLift` is measurable and preserves
`mPure` and `mBind` of measurable functions. Analogue of core's `LawfulMonadLift`. -/
class LawfulMeasurableSpaceMonadLift
    (m : semiOutParam ((α : Type u) → [MeasurableSpace α] → Type v))
    (n : (α : Type u) → [MeasurableSpace α] → Type w)
    [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
    [inst : MeasurableSpaceMonadLift m n] : Prop where
  /-- `mMonadLift` is a measurable function. -/
  measurable_mMonadLift {α : Type u} [MeasurableSpace α] :
    Measurable (inst.mMonadLift : m α → n α)
  /-- Lifting preserves `mPure`. -/
  mMonadLift_mPure {α : Type u} [MeasurableSpace α] (a : α) :
    inst.mMonadLift (mPure a) = mPure a
  /-- Lifting preserves `mBind` of measurable functions. -/
  mMonadLift_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (ma : m α) (f : α → m β) (hf : Measurable f) :
    inst.mMonadLift (ma >>=ₘ f) = inst.mMonadLift ma >>=ₘ (fun a ↦ inst.mMonadLift (f a))

/-- Asserts that the `mMonadLift` of a `MeasurableSpaceMonadLiftT` is measurable and preserves
`mPure` and `mBind` of measurable functions. Analogue of core's `LawfulMonadLiftT`. -/
class LawfulMeasurableSpaceMonadLiftT
    (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (n : (α : Type u) → [MeasurableSpace α] → Type w)
    [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
    [inst : MeasurableSpaceMonadLiftT m n] : Prop where
  /-- Lifting is a measurable function. -/
  measurable_mMonadLift {α : Type u} [MeasurableSpace α] :
    Measurable (mMonadLift : m α → n α)
  /-- Lifting preserves `mPure`. -/
  mMonadLift_mPure {α : Type u} [MeasurableSpace α] (a : α) :
    inst.mMonadLift (mPure a) = mPure a
  /-- Lifting preserves `mBind` of measurable functions. -/
  mMonadLift_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (ma : m α) (f : α → m β) (hf : Measurable f) :
    inst.mMonadLift (ma >>=ₘ f) = mMonadLift ma >>=ₘ (fun a ↦ mMonadLift (f a))

export LawfulMeasurableSpaceMonadLiftT (measurable_mMonadLift mMonadLift_mPure mMonadLift_mBind)

attribute [fun_prop] LawfulMeasurableSpaceMonadLift.measurable_mMonadLift measurable_mMonadLift

/-- Construct a lawful measurable space monad lift from a lawful core monad lift and
measurability of the inherited lifting operation. -/
theorem LawfulMeasurableSpaceMonadLiftT.ofLawfulMonadLiftT
    (m : Type u → Type v) (n : Type u → Type w) [Monad m] [Monad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad n α)]
    [MonadLiftT m n] [LawfulMonadLiftT m n]
    (h : ∀ {α : Type u} [MeasurableSpace α],
      Measurable (mMonadLift : Monad.toMeasurableSpaceMonad m α →
        Monad.toMeasurableSpaceMonad n α)) :
    LawfulMeasurableSpaceMonadLiftT (Monad.toMeasurableSpaceMonad m)
      (Monad.toMeasurableSpaceMonad n) where
  measurable_mMonadLift := @h
  mMonadLift_mPure a := monadLift_pure a
  mMonadLift_mBind x f _ := monadLift_bind x f

section

variable {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {n : (α : Type u) → [MeasurableSpace α] → Type w}
  [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
  [MeasurableSpaceMonadLiftT m n] [LawfulMeasurableSpaceMonadLiftT m n]
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

theorem mMonadLift_mMap [LawfulMeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad n]
    (f : α → β) (ma : m α) (hf : Measurable f) :
    mMonadLift (f <$>ₘ ma) = f <$>ₘ (mMonadLift ma : n α) := by
  rw [← mBind_mPure_comp hf, ← mBind_mPure_comp hf, mMonadLift_mBind _ _ (by fun_prop)]
  simp [mMonadLift_mPure]

@[simp] theorem mLiftM_mPure (a : α) : mLiftM (mPure a : m α) = mPure (f := n) a :=
  mMonadLift_mPure _

@[simp] theorem mLiftM_mBind (ma : m α) (f : α → m β) (hf : Measurable f) :
    mLiftM (n := n) (ma >>=ₘ f) = mLiftM ma >>=ₘ fun a ↦ mLiftM (f a) :=
  mMonadLift_mBind _ _ hf

@[simp] theorem mLiftM_mMap [LawfulMeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad n]
    (f : α → β) (ma : m α) (hf : Measurable f) :
    mLiftM (f <$>ₘ ma) = f <$>ₘ (mLiftM ma : n α) :=
  mMonadLift_mMap _ _ hf

end

instance (m n o) [MeasurableSpaceMonad m] [MeasurableSpaceMonad n] [MeasurableSpaceMonad o]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (o α)]
    [MeasurableSpaceMonadLift n o] [MeasurableSpaceMonadLiftT m n]
    [LawfulMeasurableSpaceMonadLift n o] [LawfulMeasurableSpaceMonadLiftT m n] :
    LawfulMeasurableSpaceMonadLiftT m o where
  measurable_mMonadLift {_} _ :=
    LawfulMeasurableSpaceMonadLift.measurable_mMonadLift.comp measurable_mMonadLift
  mMonadLift_mPure a := by
    simp [mMonadLift, LawfulMeasurableSpaceMonadLift.mMonadLift_mPure]
  mMonadLift_mBind ma f hf := by
    simp only [mMonadLift, mLiftM_mBind ma f hf]
    exact LawfulMeasurableSpaceMonadLift.mMonadLift_mBind _ _ (by fun_prop)

instance (m) [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] :
    LawfulMeasurableSpaceMonadLiftT m m where
  measurable_mMonadLift {_} _ := measurable_id
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind _ _ _ := rfl

instance {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m] :
    LawfulMeasurableSpaceMonadLiftT MId m where
  measurable_mMonadLift {_} _ := LawfulMeasurableSpaceMonad.measurable_mPure
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind a _ hf :=
    (LawfulMeasurableSpaceMonad.mPure_mBind a.run
      (LawfulMeasurableSpaceMonad.measurable_mPure.comp hf)).symm

end Lawful

namespace Internal

universe w' w'' x x'

/-- Asserts that `liftBind` takes measurable functions to measurable functions and satisfies
the `mPure` and `mBind` laws for measurable functions.
Analogue of core's `Std.Internal.LawfulMonadLiftBindFunction`. -/
class LawfulMeasurableSpaceMonadLiftBindFunction
    {m : (γ : Type w) → [MeasurableSpace γ] → Type w'}
    {n : (δ : Type x) → [MeasurableSpace δ] → Type x'}
    [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
    [∀ δ, [MeasurableSpace δ] → MeasurableSpace (n δ)]
    (liftBind : ∀ (γ : Type w) (δ : Type x) [MeasurableSpace γ] [MeasurableSpace δ],
      (γ → n δ) → m γ → n δ) where
  /-- `liftBind` of a measurable function is a measurable function. -/
  measurable_liftBind {γ δ} [MeasurableSpace γ] [MeasurableSpace δ]
      (f : γ → n δ) (hf : Measurable f) : Measurable (liftBind γ δ f)
  /-- Lifting and binding `mPure a` to a measurable function `f` is equivalent to applying
  `f` to `a`. -/
  liftBind_mPure {γ δ} [MeasurableSpace γ] [MeasurableSpace δ]
      (f : γ → n δ) (a : γ) (hf : Measurable f) : liftBind γ δ f (mPure a) = f a
  /-- `liftBind` is associative with `mBind` on measurable functions. -/
  liftBind_mBind {β γ δ} [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
      (f : γ → n δ) (x : m β) (g : β → m γ) (hf : Measurable f) (hg : Measurable g) :
    liftBind γ δ f (x >>=ₘ g) = liftBind β δ (fun b ↦ liftBind γ δ f (g b)) x

/-- Asserts that the lifting function `lift` is measurable and preserves `mPure` and `mBind`
of measurable functions. Analogue of core's `Std.Internal.LawfulMonadLiftFunction`. -/
class LawfulMeasurableSpaceMonadLiftFunction
    {m : (α : Type u) → [MeasurableSpace α] → Type v}
    {n : (α : Type u) → [MeasurableSpace α] → Type w}
    [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
    (lift : ⦃α : Type u⦄ → [MeasurableSpace α] → m α → n α) where
  /-- `lift` is a measurable function. -/
  measurable_lift {α : Type u} [MeasurableSpace α] : Measurable (lift (α := α) : m α → n α)
  /-- Lifting preserves `mPure`. -/
  lift_mPure {α : Type u} [MeasurableSpace α] (a : α) : lift (mPure a) = mPure a
  /-- Lifting preserves `mBind` of measurable functions. -/
  lift_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (ma : m α) (f : α → m β) (hf : Measurable f) :
    lift (ma >>=ₘ f) = lift ma >>=ₘ (fun a ↦ lift (f a))


instance {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] :
    LawfulMeasurableSpaceMonadLiftFunction (fun ⦃α⦄ _ ↦ (id : m α → m α)) where
  measurable_lift := by fun_prop
  lift_mPure := by simp
  lift_mBind := by simp

instance {m : (α : Type u) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad m] {n : (α : Type u) → [MeasurableSpace α] → Type w}
    [MeasurableSpaceMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
    [MeasurableSpaceMonadLiftT m n] [LawfulMeasurableSpaceMonadLiftT m n] :
    LawfulMeasurableSpaceMonadLiftFunction
      (fun ⦃α⦄ _ ↦ (mMonadLift : m α → n α)) where
  measurable_lift := by fun_prop
  lift_mPure := mMonadLift_mPure
  lift_mBind := mMonadLift_mBind

variable {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {n : (α : Type u) → [MeasurableSpace α] → Type w}
  [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (n α)]
  {lift : ⦃α : Type u⦄ → [MeasurableSpace α] → m α → n α}

theorem LawfulMeasurableSpaceMonadLiftFunction.lift_mMap
    [LawfulMeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad n]
    [LawfulMeasurableSpaceMonadLiftFunction lift]
    {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (ma : m α) (hf : Measurable f) :
    lift (f <$>ₘ ma) = f <$>ₘ (lift ma : n α) := by
  rw [← mBind_mPure_comp hf, ← mBind_mPure_comp hf, lift_mBind (lift := lift) _ _ (by fun_prop)]
  simp [lift_mPure]

/-- Lift an identity computation using `mPure`. -/
abbrev idToMonad ⦃α : Type u⦄ [MeasurableSpace α] (x : Id α) : m α :=
  mPure x.run

theorem LawfulMeasurableSpaceMonadLiftFunction.idToMonad [LawfulMeasurableSpaceMonad m] :
    LawfulMeasurableSpaceMonadLiftFunction (m := MId) (n := m)
      idToMonad where
  measurable_lift := by fun_prop
  lift_mPure := by simp [Internal.idToMonad, mPure]
  lift_mBind := by
    intro α β _ _ ma f hf
    exact (mPure_mBind ma.run (measurable_mPure.comp hf)).symm

instance [LawfulMeasurableSpaceMonadLiftFunction lift] :
    letI : MeasurableSpaceMonadLift m n := ⟨lift (α := _)⟩
    LawfulMeasurableSpaceMonadLift m n :=
  letI : MeasurableSpaceMonadLift m n := ⟨lift (α := _)⟩
  { measurable_mMonadLift {_} _ := LawfulMeasurableSpaceMonadLiftFunction.measurable_lift
    mMonadLift_mPure := LawfulMeasurableSpaceMonadLiftFunction.lift_mPure
    mMonadLift_mBind := LawfulMeasurableSpaceMonadLiftFunction.lift_mBind }

section LiftBind

instance [LawfulMeasurableSpaceMonadLiftBindFunction (n := n) (fun _ _ _ _ f x ↦ lift x >>=ₘ f)]
    [LawfulMeasurableSpaceMonad n] : LawfulMeasurableSpaceMonadLiftFunction lift where
  measurable_lift {α} _ := by
    simpa using LawfulMeasurableSpaceMonadLiftBindFunction.measurable_liftBind (m := m) (n := n)
      (liftBind := fun _ _ _ _ f x ↦ lift x >>=ₘ f) (γ := α) (δ := α) mPure (by fun_prop)
  lift_mPure {α} _ a := by
    simpa using LawfulMeasurableSpaceMonadLiftBindFunction.liftBind_mPure (m := m) (n := n)
      (liftBind := fun _ _ _ _ f x ↦ lift x >>=ₘ f) (γ := α) (δ := α) mPure a (by fun_prop)
  lift_mBind {α β} _ _ ma f hf := by
    simpa using LawfulMeasurableSpaceMonadLiftBindFunction.liftBind_mBind (m := m) (n := n)
      (liftBind := fun _ _ _ _ f x ↦ lift x >>=ₘ f) (β := α) (γ := β) (δ := β)
      mPure ma f (by fun_prop) hf

theorem LawfulMeasurableSpaceMonadLiftBindFunction.id
    {m : (α : Type w) → [MeasurableSpace α] → Type x} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] :
    LawfulMeasurableSpaceMonadLiftBindFunction (m := MId) (n := m)
      (fun _ _ _ _ f x ↦ f x.run) where
  measurable_liftBind _ hf := hf
  liftBind_mPure _ _ _ := rfl
  liftBind_mBind _ _ _ _ _ := rfl

instance {m : (γ : Type w) → [MeasurableSpace γ] → Type w'}
    {n : (γ : Type w) → [MeasurableSpace γ] → Type w''}
    [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)]
    [MeasurableSpaceMonadLiftT m n] [LawfulMeasurableSpaceMonadLiftT m n]
    [LawfulMeasurableSpaceMonad n] :
    LawfulMeasurableSpaceMonadLiftBindFunction (m := m) (n := n)
      (fun _ _ _ _ f x ↦ mMonadLift x >>=ₘ f) where
  measurable_liftBind _ hf := (measurable_mBind hf).comp measurable_mMonadLift
  liftBind_mPure f a hf := by rw [mMonadLift_mPure, mPure_mBind _ hf]
  liftBind_mBind f x g hf hg := by
    rw [mMonadLift_mBind _ _ hg]
    exact mBind_assoc _ (measurable_mMonadLift.comp hg) hf

instance {n : (γ : Type x) → [MeasurableSpace γ] → Type x'} [MeasurableSpaceMonad n]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)] :
    LawfulMeasurableSpaceMonadLiftBindFunction (m := MId) (n := n)
      (fun _ _ _ _ f x ↦ f x.run) := .id

instance {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m] :
    LawfulMeasurableSpaceMonadLiftBindFunction (m := m) (n := m)
      (fun _ _ _ _ f x ↦ x >>=ₘ f) where
  measurable_liftBind _ hf := measurable_mBind hf
  liftBind_mPure _ _ hf := mPure_mBind _ hf
  liftBind_mBind _ _ _ hf hg := mBind_assoc _ hg hf

end LiftBind

end Internal

end MeasureTheory
