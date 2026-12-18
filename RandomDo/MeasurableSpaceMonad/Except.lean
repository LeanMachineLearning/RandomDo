/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1) and
modified to work with measurable space monads. The original code is in `src/Init/Prelude.lean`.

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs

/-!
# Exceptions in measurable space monads

This file defines `MeasurableSpaceMonadExceptOf` and `MeasurableSpaceMonadExcept`, the
measurable space analogues of Lean core's `MonadExceptOf` and `MonadExcept`.

## Main definitions

* `MeasurableSpaceMonadExceptOf ε m` provides `mThrowThe ε` and `mTryCatchThe ε` for throwing
  and handling exceptions of type `ε` in the measurable space monad `m`.
* `MeasurableSpaceMonadExcept ε m` provides `mThrow` and `mTryCatch`, with the exception type
  `ε` inferred from `m`.

## Notation

With `open scoped MeasureTheory.RDo.Exceptions` we can write

* `throw e` for `MeasurableSpaceMonadExcept.mThrow e`.

Lean core already exports `MonadExcept.throw` as `throw`. Overloading this name would make
`throw e` ambiguous for monads of the form `Monad.toMeasurableSpaceMonad m`, where both
operations can apply. A separate scope lets us use `throw` in `rdo` blocks without changing
its meaning elsewhere. Use `open scoped MeasureTheory.RDo.Exceptions in` to restrict the
notation to one declaration. Within the scope, use `MonadExcept.throw` for ordinary monads.

-/

@[expose] public section

namespace MeasureTheory

universe u v w

/--
Exception monads provide the ability to throw errors and handle errors.

In this class, `ε` is a `semiOutParam`, which means that it can influence the choice of instance.
`MeasurableSpaceMonadExcept ε` provides the same operations, but requires that `ε` be inferable
from `m`. Analogue of core's `MonadExceptOf`.
-/
class MeasurableSpaceMonadExceptOf (ε : semiOutParam (Type u))
    (m : (α : Type v) → [MeasurableSpace α] → Type w) where
  /-- Throws an exception of type `ε` to the nearest enclosing handler. -/
  mThrow {α : Type v} [MeasurableSpace α] : ε → m α
  /-- Catches errors thrown in `body`, passing them to `handler`. Errors in `handler` are not
  caught. -/
  mTryCatch {α : Type v} [MeasurableSpace α] (body : m α) (handler : ε → m α) : m α

/--
Throws an exception, with the exception type specified explicitly. This is useful when a \
measurable space monad supports throwing more than one type of exception.

Use `mThrow` for a version that expects the exception type to be inferred from `m`.
Analogue of core's `throwThe`.
-/
abbrev mThrowThe (ε : Type u) {m : (α : Type v) → [MeasurableSpace α] → Type w}
    [MeasurableSpaceMonadExceptOf ε m] {α : Type v} [MeasurableSpace α] (e : ε) : m α :=
  MeasurableSpaceMonadExceptOf.mThrow e

/--
Catches errors, recovering using `handle`. The exception type is specified explicitly.
This is useful when a monad supports throwing or handling more than one type of exception.

Use `mTryCatch` for a version that expects the exception type to be inferred from `m`.
Analogue of core's `tryCatchThe`.
-/
abbrev mTryCatchThe (ε : Type u) {m : (α : Type v) → [MeasurableSpace α] → Type w}
    [MeasurableSpaceMonadExceptOf ε m] {α : Type v} [MeasurableSpace α] (x : m α)
    (handle : ε → m α) : m α :=
  MeasurableSpaceMonadExceptOf.mTryCatch x handle

/--
Exception monads provide the ability to throw errors and handle errors.

In this class, `ε` is an `outParam`, which means that it is inferred from `m`.
`MeasurableSpaceMonadExceptOf ε` provides the same operations, but allows `ε` to influence
instance synthesis. Analogue of core's `MonadExcept`.
-/
class MeasurableSpaceMonadExcept (ε : outParam (Type u))
    (m : (α : Type v) → [MeasurableSpace α] → Type w) where
  /-- Throws an exception of type `ε` to the nearest enclosing handler. -/
  mThrow {α : Type v} [MeasurableSpace α] : ε → m α
  /-- Catches errors thrown in `body`, passing them to `handler`. Errors in `handler` are not
  caught. -/
  mTryCatch {α : Type v} [MeasurableSpace α] (body : m α) (handler : ε → m α) : m α

/--
Re-interprets an `Except ε` action in an exception monad `m`, succeeding if it succeeds and throwing
an exception if it throws an exception. Analogue of core's `MonadExcept.ofExcept`.
-/
def MeasurableSpaceMonadExcept.mOfExcept {ε : Type u}
    {m : (α : Type v) → [MeasurableSpace α] → Type w} [MeasurableSpacePure m]
    [MeasurableSpaceMonadExcept ε m] {α : Type v} [MeasurableSpace α] : Except ε α → m α
  | .ok a => mPure a
  | .error e => mThrow e

export MeasurableSpaceMonadExcept (mThrow mTryCatch mOfExcept)

@[inherit_doc mThrow] scoped[MeasureTheory.RDo.Exceptions] notation "throw" => mThrow

instance (ε : Type u) (m : (α : Type v) → [MeasurableSpace α] → Type w)
    [MeasurableSpaceMonadExceptOf ε m] : MeasurableSpaceMonadExcept ε m where
  mThrow := mThrowThe ε
  mTryCatch := mTryCatchThe ε

variable {ε : Type u} {m : Type v → Type w}

instance [MonadExceptOf ε m] : MeasurableSpaceMonadExceptOf ε (Monad.toMeasurableSpaceMonad m) where
  mThrow := throwThe ε
  mTryCatch := tryCatchThe ε

instance [MonadExcept ε m] : MeasurableSpaceMonadExcept ε (Monad.toMeasurableSpaceMonad m) where
  mThrow := throw
  mTryCatch := tryCatch

end MeasureTheory
