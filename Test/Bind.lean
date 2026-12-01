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

-- No ordinary Monad instance is available. `return a` must produce exactly `mPure a`, so an
-- accidental use of core's `pure` cannot be hidden by choosing an implementation such as MId.
example (a : α) : returnValue (m := m) a = mPure a := rfl

private def bindChain (x : m α) (f : α → m β) (g : α → β → γ) : m γ := rdo
  let a ← x
  let b ← f a
  return g a b

-- The expected term binds `x`, passes its result `a` to `f`, then returns `g a b`. Since the
-- actions are abstract, dropping or duplicating a bind, or passing the wrong result, fails rfl.
example (x : m α) (f : α → m β) (g : α → β → γ) :
    bindChain x f g = x >>=ₘ fun a ↦ f a >>=ₘ fun b ↦ mPure (g a b) := rfl

private def nestedActions (x : m α) (y : m β) (f : α → β → γ) : m γ := rdo
  return f (← x) (← y)

-- Both arrows occur inside one return expression. The expected term puts `x` before `y` and
-- binds each once; moving either action, duplicating it, or swapping f's arguments fails rfl.
example (x : m α) (y : m β) (f : α → β → γ) :
    nestedActions x y f = x >>=ₘ fun a ↦ y >>=ₘ fun b ↦ mPure (f a b) := rfl

private def bindPair (x : m (α × β)) (f : α → β → γ) : m γ := rdo
  let (a, b) ← x
  return f a b

-- Destructuring must happen after the single bind of `x`. Comparing with projections of that
-- same result catches running `x` separately for the two components or reversing the pattern.
example (x : m (α × β)) (f : α → β → γ) :
    bindPair x f = x >>=ₘ fun p ↦ mPure (f p.1 p.2) := rfl

private def sequence (action : m PUnit) (next : m α) : m α := rdo
  action
  next

-- Although `action` returns no useful value, the generated term must still bind it before
-- `next`. This equality would fail if the elaborator treated a discarded result as a pure no-op.
example (action : m PUnit) (next : m α) :
    sequence action next = action >>=ₘ fun _ ↦ next := rfl

private def returnBound (action : m α) : m α := rdo
  let a ← action
  return a

-- Core's doNotationPluggableOps.lean checks recognition of the custom pure operation. Here
-- `action >>=ₘ mPure` must be omitted by elaboration itself: we assume no monad laws, so rfl
-- cannot prove this equality by simplifying a redundant bind after it has been generated.
example (action : m α) : returnBound action = action := rfl

end Test.Bind
