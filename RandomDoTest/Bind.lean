/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré, Rémy Degenne
-/
module

import RandomDo.RDo.Core

/-!
# Binding and sequencing in `rdo`

These tests check how `rdo` translates `return`, bindings, and sequencing to `mPure` and `mBind`.
-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.Bind

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

-- This checks that `return a` inside `rdo` translates to `mPure a`.
example (a : α) : (rdo return a : m α) = mPure a := rfl

-- This checks that successive `←` bindings translate to `mBind` in order, with each result
-- available to the rest of the block.
example (x : m α) (f : α → m β) (g : α → β → γ) :
    (rdo
      let a ← x
      let b ← f a
      return g a b : m γ) =
      x >>=ₘ fun a ↦ f a >>=ₘ fun b ↦ mPure (g a b) := rfl

-- This checks that `(← x)` and `(← y)` inside an expression run once each, from left to right.
example (x : m α) (y : m β) (f : α → β → γ) :
    (rdo return f (← x) (← y) : m γ) =
      x >>=ₘ fun a ↦ y >>=ₘ fun b ↦ mPure (f a b) := rfl

-- This checks that `let (a, b) ← x` runs `x` once and binds the two components of its result.
example (x : m (α × β)) (f : α → β → γ) :
    (rdo
      let (a, b) ← x
      return f a b : m γ) = x >>=ₘ fun p ↦ mPure (f p.1 p.2) := rfl

-- This checks that an action whose result is unused still runs before the next action.
example (action : m PUnit) (next : m α) :
    (rdo
      action
      next : m α) = action >>=ₘ fun _ ↦ next := rfl

-- This checks that `let a ← action; return a` elaborates to `action` without adding a bind.
example (action : m α) :
    (rdo
      let a ← action
      return a : m α) = action := rfl

end Test.Bind
