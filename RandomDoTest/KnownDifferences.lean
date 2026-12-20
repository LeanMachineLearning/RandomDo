/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.MeasurableSpaceMonad.Except
import RandomDo.MeasurableSpaceMonad.Lift
import RandomDo.RDo.Core

/-!
# Known differences between `do` and `rdo`

These examples compare `do` and `rdo`. Each pair shows a feature that works for a general core
monad but currently fails for a general measurable space monad. Where possible, another example
shows how to write the program using supported syntax.

-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.KnownDifferences

variable {n : Type → Type} [Monad n]
  {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]

/-! ## Coercing the result of an action

Core can coerce an action returning `Nat` to one returning `Int`. In `rdo`, the value must be
bound first and then coerced. Core implements this in `Lean/Meta/Coe.lean`, `coerceMonadLift?`.
-/

-- This checks that ordinary `do` accepts `let a : Int ← x` when `x` returns a `Nat`.
example (x : n Nat) : n Int := do
  let a : Int ← x
  return a

-- This checks that the same binding currently fails in `rdo`, which expects `x : m Int`.
/-- error: Type mismatch
  x
has type
  m ℕ
but is expected to have type
  m ℤ -/
#guard_msgs (substring := true) in
example (x : m Nat) : m Int := rdo
  let a : Int ← x
  return a

-- This checks that coercing the value after binding it works in `rdo`.
example (x : m Nat) :
    (rdo
      let a ← x
      return (a : Int) : m Int) = (x >>=ₘ fun a ↦ mPure (a : Int)) := rfl

/-! ## Parenthesized `return`

Core expands `(return ...)` into an ordinary `do` block, even when it is written inside `rdo`.
The macro is `expandTermReturn` in `Lean/Elab/Do/Switch.lean`.
-/

-- This checks that ordinary `do` accepts `(return 1)` as the action in a binding.
example : n Nat := do
  let a ← (return 1)
  return a

-- This checks that `(return 1)` currently fails inside `rdo`.
/-- error: invalid `do` notation, expected type is not a monad application -/
#guard_msgs (substring := true) in
example : m Nat := rdo
  let a ← (return 1)
  return a

-- This checks that writing `(rdo return 1)` explicitly works and the block returns `mPure 1`.
example :
    (rdo
      let a ← (rdo return 1)
      return a : m Nat) = (mPure 1 : m Nat) := rfl

/-! ## Automatic monad lifting

Core inserts lifts using `MonadLiftT`. The insertion happens in `Lean/Meta/Coe.lean`,
`coerceMonadLift?`, and also applies to terms outside `do` notation.
-/

-- This checks that ordinary `do` automatically lifts an `Id` action into the surrounding monad.
example (x : Id Nat) : n Nat := do
  let a ← x
  return a + 1

-- This checks that `rdo` currently rejects the `Id` action unless the lift is written explicitly.
/-- error: Type mismatch
  x
has type
  Id ℕ
but is expected to have type -/
#guard_msgs (substring := true) in
example (x : Id Nat) : m Nat := rdo
  let a ← x
  return a + 1

-- This checks that an explicit `mMonadLift` works using the existing lift instance.
example (x : Id Nat) :
    (rdo
      let a ← mMonadLift (m := MId) x
      return a + 1 : m Nat) =
      (mMonadLift (m := MId) x >>=ₘ fun a ↦ mPure (a + 1)) := rfl

/-! ## Forwarding control flow through a wrapper

`do←` lets `return`, `break`, `continue`, and assignments inside a wrapper affect the enclosing
block. It uses core's `EffectForwarder` in `Lean/Elab/BuiltinDo/Forward.lean`,
`tryElabForwardApp?`, which does not support general measurable space monads.
-/

-- This checks that ordinary `do` accepts a wrapper around an early return using `do←`.
example (wrap : ∀ {α : Type}, n α → n α) : n Nat := do
  wrap do←
    return 1
  return 2

-- This checks that `do←` currently fails in `rdo` because it requires a core `Monad` instance.
-- The extra measurable space avoids an unrelated error before reaching that failure.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
example [MeasurableSpace (Except Nat Unit)]
    (wrap : ∀ {α : Type} [MeasurableSpace α], m α → m α) : m Nat := rdo
  wrap do←
    return 1
  return 2

/-! ## Exception handling and finalization

Core uses `MonadExceptOf`/`MonadExcept` for exception handling and `MonadFinally` for cleanup.
Core's `elabDoTry` in `Lean/Elab/BuiltinDo/TryCatch.lean` still expects a core monad.
In `rdo`, use `mTryCatch` or `mTryCatchThe` to handle exceptions and `mTryFinally` or
`mTryFinally'` to run a finalizer.
-/

-- This checks that ordinary `do` accepts `try ... catch` with a `MonadExceptOf` instance.
example [MonadExceptOf Nat n] (x fallback : n Nat) : n Nat := do
  try x catch _e : Nat => fallback

-- This checks that `try ... catch` currently fails for a general measurable space monad.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
example [MeasurableSpaceMonadExceptOf Nat m] (x fallback : m Nat) : m Nat := rdo
  try x catch _e : Nat => fallback

-- This checks that ordinary `do` accepts `try ... finally` with a `MonadFinally` instance.
example [MonadFinally n] (x : n Nat) (cleanup : n Unit) : n Nat := do
  try x finally cleanup

-- This checks that `MeasurableSpaceMonadFinally` alone does not enable `try ... finally` in `rdo`.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
example [MeasurableSpaceMonadFinally m] (x : m Nat) (cleanup : m Unit) : m Nat := rdo
  try x finally cleanup

end Test.KnownDifferences
