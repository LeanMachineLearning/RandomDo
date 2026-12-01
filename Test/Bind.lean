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

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

example (a : α) : (rdo return a : m α) = mPure a := rfl

-- The second action can depend on the result of the first.
example (x : m α) (f : α → m β) (g : α → β → γ) :
    (rdo
      let a ← x
      let b ← f a
      return g a b : m γ) =
    x >>=ₘ fun a ↦ f a >>=ₘ fun b ↦ mPure (g a b) := rfl

-- Nested actions are evaluated from left to right, once each.
example (x : m α) (y : m β) (f : α → β → γ) :
    (rdo return f (← x) (← y) : m γ) =
    x >>=ₘ fun a ↦ y >>=ₘ fun b ↦ mPure (f a b) := rfl

example (x : m (α × β)) (f : α → β → γ) :
    (rdo
      let (a, b) ← x
      return f a b : m γ) =
    x >>=ₘ fun p ↦ mPure (f p.1 p.2) := rfl

-- Discarding an action's result must retain the action, before the continuation.
example (action : m PUnit) (next : m α) :
    (rdo
      action
      next : m α) = action >>=ₘ fun _ ↦ next := rfl
