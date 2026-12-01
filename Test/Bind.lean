module

import RandomDo.RDo.Core

set_option linter.style.header false
set_option linter.privateModule false

/-!
# Binding and sequencing in `rdo`

These equations check the translation to measurable operations in an arbitrary measurable space
monad, without using monad laws.
-/

open MeasureTheory

namespace Test.Bind

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private def returnValue (a : α) : m α := rdo
  return a

-- `return` uses the measurable monad's pure operation.
example (a : α) : returnValue (m := m) a = mPure a := rfl

private def bindChain (x : m α) (f : α → m β) (g : α → β → γ) : m γ := rdo
  let a ← x
  let b ← f a
  return g a b

-- The second action receives the first result, and both results reach the returned value.
example (x : m α) (f : α → m β) (g : α → β → γ) :
    bindChain x f g = x >>=ₘ fun a ↦ f a >>=ₘ fun b ↦ mPure (g a b) := rfl

private def nestedActions (x : m α) (y : m β) (f : α → β → γ) : m γ := rdo
  return f (← x) (← y)

-- Actions nested inside an expression run from left to right, once each.
example (x : m α) (y : m β) (f : α → β → γ) :
    nestedActions x y f = x >>=ₘ fun a ↦ y >>=ₘ fun b ↦ mPure (f a b) := rfl

private def bindPair (x : m (α × β)) (f : α → β → γ) : m γ := rdo
  let (a, b) ← x
  return f a b

-- A monadic pattern binding runs the action once and exposes both components of its result.
example (x : m (α × β)) (f : α → β → γ) :
    bindPair x f = x >>=ₘ fun p ↦ mPure (f p.1 p.2) := rfl

private def sequence (action : m PUnit) (next : m α) : m α := rdo
  action
  next

-- Discarding an action's result retains the action, before the continuation.
example (action : m PUnit) (next : m α) :
    sequence action next = action >>=ₘ fun _ ↦ next := rfl

end Test.Bind
