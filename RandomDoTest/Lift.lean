/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.MeasurableSpaceMonad.Lift

/-!
# Lifting between measurable space monads

These tests check how lifting instances compose and which instance is chosen when several apply.
-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.Lift

universe u v w

private structure Source (α : Type) [MeasurableSpace α] where
  value : α

private structure Middle (α : Type) [MeasurableSpace α] where
  value : α
  path : List Nat

private structure Target (α : Type) [MeasurableSpace α] where
  value : α
  path : List Nat

-- Each lift appends its number to `path`, so the result shows which lifts ran and in what order.
local instance : MeasurableSpaceMonadLift Source Middle where
  mMonadLift x := ⟨x.value, [1]⟩

local instance : MeasurableSpaceMonadLift Middle Target where
  mMonadLift x := ⟨x.value, x.path ++ [2]⟩

-- This checks that lifting from `Source` to `Target` finds and uses both lifts in order,
-- without being told to go through `Middle`.
example {α : Type} [MeasurableSpace α] (a : α) :
    mMonadLift (m := Source) (n := Target) ⟨a⟩ = ⟨a, [1, 2]⟩ := rfl

variable {m : Type u → Type v} {n : Type u → Type w} {α : Type u} [MeasurableSpace α]

-- This checks that lifting a measurable monad to itself leaves the action unchanged,
-- even if a supplied core self-lift could do something different.
example [MonadLiftT m m] (x : Monad.toMeasurableSpaceMonad m α) :
    mMonadLift (n := Monad.toMeasurableSpaceMonad m) x = x := rfl

-- This checks that an explicitly supplied measurable lift is preferred to the core lift
-- between the same two wrapped monads.
example [MonadLiftT m n]
    [native : MeasurableSpaceMonadLift (Monad.toMeasurableSpaceMonad m)
      (Monad.toMeasurableSpaceMonad n)] (x : Monad.toMeasurableSpaceMonad m α) :
    mMonadLift (n := Monad.toMeasurableSpaceMonad n) x = native.mMonadLift x := rfl

-- This checks that the core lift is used when no measurable lift is supplied.
example [MonadLiftT m n] (x : Monad.toMeasurableSpaceMonad m α) :
    mMonadLift (n := Monad.toMeasurableSpaceMonad n) x = monadLift (n := n) x := rfl

end Test.Lift
