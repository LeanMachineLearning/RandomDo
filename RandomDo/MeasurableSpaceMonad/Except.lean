/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0) and
modified to work with measurable space monads. The original code is in `src/Init/Prelude.lean`
and `src/Init/Control/Except.lean`.

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro

Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jared Roesch, Sebastian Ullrich
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Except

/-!
# Exceptions in measurable space monads

This file defines the measurable space analogues of Lean core's `MonadExceptOf`, `MonadExcept`
and `MonadFinally`.

## Main definitions

* `MeasurableSpaceMonadExceptOf ε m` provides `mThrowThe ε` and `mTryCatchThe ε` for throwing
  and handling exceptions of type `ε` in the measurable space monad `m`.
* `MeasurableSpaceMonadExcept ε m` provides `mThrow` and `mTryCatch`, with the exception type
  `ε` inferred from `m`.
* `MeasurableSpaceMonadFinally m` provides `mTryFinally'` for running a finalizer whether
  an action succeeds or fails.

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

namespace MeasurableSpaceMonadExcept

variable {m : (α : Type v) → [MeasurableSpace α] → Type w}
  [MeasurableSpaceMonadExcept ε m] {α : Type v} [MeasurableSpace α]

/--
Unconditional error recovery that ignores which exception was thrown. Usually used via the `<|>`
operator.

If both computations throw exceptions, then the result is the second exception.
Analogue of core's `MonadExcept.orElse`.
-/
@[inline] protected def orElse (t₁ : m α) (t₂ : Unit → m α) : m α :=
  mTryCatch t₁ fun _ ↦ t₂ ()

instance (priority := low) : OrElse (m α) where
  orElse := MeasurableSpaceMonadExcept.orElse

/--
An alternative unconditional error recovery operator that allows callers to specify which exception
to throw in cases where both operations throw exceptions.

By default, the first is thrown, because the `<|>` operator throws the second.
Analogue of core's `MonadExcept.orelse'`.
-/
@[always_inline, inline]
def orelse' (t₁ t₂ : m α) (useFirstEx := true) : m α :=
  mTryCatch t₁ fun e₁ ↦ mTryCatch t₂ fun e₂ ↦ mThrow (if useFirstEx then e₁ else e₂)

end MeasurableSpaceMonadExcept

/-- Return the result of an action or the exception it throws. Analogue of core's `observing`. -/
@[always_inline, inline]
def mObserving {ε α : Type u} [MeasurableSpace ε] [MeasurableSpace α]
    {m : (β : Type u) → [MeasurableSpace β] → Type v} [MeasurableSpaceMonad m]
    [MeasurableSpaceMonadExcept ε m] (x : m α) : m (Except ε α) :=
  mTryCatch (x >>=ₘ fun a ↦ mPure (.ok a)) (fun e ↦ mPure (.error e))

/-- Lift an `Except ε` action, throwing exceptions of type `ε` in the target measurable space
monad. Analogue of core's `liftExcept`. -/
def mLiftExcept {m : (α : Type v) → [MeasurableSpace α] → Type w} {α : Type v}
    [MeasurableSpace α] [MeasurableSpaceMonadExceptOf ε m] [MeasurableSpacePure m] :
    Except ε α → m α
  | .ok a => mPure a
  | .error e => mThrowThe ε e

section Measurable

variable {m : (α : Type v) → [MeasurableSpace α] → Type w} {α : Type v}
  [MeasurableSpace α]

section

variable {ε : Type v} [MeasurableSpace ε] [MeasurableSpaceMonad m]
  [∀ β, [MeasurableSpace β] → MeasurableSpace (m β)] [LawfulMeasurableSpaceMonad m]
  [MeasurableSpaceMonadExcept ε m]

@[fun_prop] theorem measurable_mObserving
    (hc : Measurable (fun x : m (Except ε α) ↦ mTryCatch x fun e ↦ mPure (.error e))) :
    Measurable (mObserving : m α → m (Except ε α)) := by
  fun_prop [mObserving]

-- At the result type `Except ε α`, `fun_prop` can mistake `m (Except ε α)` for `MExceptT ε m α`
-- and time out comparing their handlers. Keeping the result type arbitrary avoids this.
@[fun_prop] theorem measurable_mObserving_of_mTryCatch
    (hc : ∀ {β} [MeasurableSpace β] {h : ε → m β}, Measurable h →
      Measurable (fun x ↦ mTryCatch x h)) :
    Measurable (mObserving : m α → m (Except ε α)) :=
  measurable_mObserving (hc (by fun_prop))

end

variable [MeasurableSpace (m α)]

@[fun_prop] theorem measurable_mThrowThe [MeasurableSpaceMonadExceptOf ε m] [MeasurableSpace ε]
    (h : Measurable (mThrow : ε → m α)) : Measurable (mThrowThe ε : ε → m α) := h

@[fun_prop] theorem measurable_mTryCatchThe [MeasurableSpaceMonadExceptOf ε m] {h : ε → m α}
    (hc : Measurable (fun x ↦ mTryCatch x h)) :
    Measurable (fun x ↦ mTryCatchThe ε x h) := hc

@[fun_prop] theorem MeasurableSpaceMonadExcept.measurable_orElse [MeasurableSpaceMonadExcept ε m]
    (y : m α) (h : Measurable (fun x : m α ↦ mTryCatch x fun _ ↦ y)) :
    Measurable (fun x ↦ x <|> y) := h

variable [MeasurableSpace ε] [MeasurableSpacePure m]

@[fun_prop] theorem measurable_mOfExcept [MeasurableSpaceMonadExcept ε m]
    (hp : Measurable (mPure : α → m α)) (ht : Measurable (mThrow : ε → m α)) :
    Measurable (mOfExcept : Except ε α → m α) :=
  measurable_fun_except ht hp

@[fun_prop] theorem measurable_mLiftExcept [MeasurableSpaceMonadExceptOf ε m]
    (hp : Measurable (mPure : α → m α)) (ht : Measurable (mThrowThe ε : ε → m α)) :
    Measurable (mLiftExcept : Except ε α → m α) :=
  measurable_fun_except ht hp

end Measurable

/--
Measurable space monads that provide the ability to ensure an action happens, regardless of
exceptions or other failures.

`MeasurableSpaceMonadFinally.mTryFinally'` is used to desugar `try ... finally ...` syntax
in `rdo` notation. Analogue of core's `MonadFinally`.
-/
class MeasurableSpaceMonadFinally (m : (α : Type u) → [MeasurableSpace α] → Type v) where
  /--
  Runs an action, ensuring that some other action always happens afterward.

  More specifically, `mTryFinally' x f` runs `x` and then the “finally” computation `f`. If `x`
  succeeds with some value `a : α`, it runs `f (some a)`. If `x` fails for `m`'s definition of
  failure, it runs `f none`.

  `mTryFinally'` can be thought of as performing the same role as a `finally` block in an imperative
  programming language.
  -/
  mTryFinally' {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] :
    (x : m α) → (f : Option α → m β) → m (α × β)

export MeasurableSpaceMonadFinally (mTryFinally')

/-- Execute `x` and then execute `finalizer` even if `x` threw an exception.
Analogue of core's `tryFinally`. -/
@[always_inline, inline]
def mTryFinally {m : (α : Type u) → [MeasurableSpace α] → Type v} {α β : Type u}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpaceMonadFinally m]
    [MeasurableSpaceFunctor m] (x : m α) (finalizer : m β) : m α :=
  let y := mTryFinally' x (fun _ ↦ finalizer)
  (·.1) <$>ₘ y

instance [MonadFinally m] : MeasurableSpaceMonadFinally (Monad.toMeasurableSpaceMonad m) where
  mTryFinally' := tryFinally'

end MeasureTheory
