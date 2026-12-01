module

import RandomDo.RDo.Core

set_option linter.style.header false
set_option linter.privateModule false

/-!
# Binding and sequencing in `rdo`

These tests check how `rdo` translates `return`, bindings, and sequencing to `mPure` and `mBind`.
The last test is inspired by core's `tests/elab/doNotationPluggableOps.lean`.
-/

open MeasureTheory

namespace Test.Bind

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private def returnValue (a : α) : m α := rdo
  return a

-- This checks that `return a` inside `rdo` translates to `mPure a`.
example (a : α) : returnValue (m := m) a = mPure a := rfl

private def bindChain (x : m α) (f : α → m β) (g : α → β → γ) : m γ := rdo
  let a ← x
  let b ← f a
  return g a b

-- This checks that successive `←` bindings translate to `mBind` in order, with each result
-- available to the rest of the block.
example (x : m α) (f : α → m β) (g : α → β → γ) :
    bindChain x f g = x >>=ₘ fun a ↦ f a >>=ₘ fun b ↦ mPure (g a b) := rfl

private def nestedActions (x : m α) (y : m β) (f : α → β → γ) : m γ := rdo
  return f (← x) (← y)

-- This checks that `(← x)` and `(← y)` inside an expression run once each, from left to right.
example (x : m α) (y : m β) (f : α → β → γ) :
    nestedActions x y f = x >>=ₘ fun a ↦ y >>=ₘ fun b ↦ mPure (f a b) := rfl

private def bindPair (x : m (α × β)) (f : α → β → γ) : m γ := rdo
  let (a, b) ← x
  return f a b

-- This checks that `let (a, b) ← x` runs `x` once and binds the two components of its result.
example (x : m (α × β)) (f : α → β → γ) :
    bindPair x f = x >>=ₘ fun p ↦ mPure (f p.1 p.2) := rfl

private def sequence (action : m PUnit) (next : m α) : m α := rdo
  action
  next

-- This checks that an action whose result is unused still runs before the next action.
example (action : m PUnit) (next : m α) :
    sequence action next = action >>=ₘ fun _ ↦ next := rfl

private def returnBound (action : m α) : m α := rdo
  let a ← action
  return a

-- This checks that `let a ← action; return a` elaborates to `action` without adding a bind.
example (action : m α) : returnBound action = action := rfl

end Test.Bind
