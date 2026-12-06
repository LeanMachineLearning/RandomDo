/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré, Rémy Degenne
-/
module

import RandomDo.RDo.Core

/-!
# Branching and early return in `rdo`

These tests check branch selection, mutable variables, early returns, and pattern fallbacks.
-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.Control

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

-- This checks that `if` runs only the selected branch.
example (choose : Bool) (left right : m α) :
    (rdo
      if choose then
        left
      else
        right : m α) = (if choose then left else right) := by
  cases choose <;> rfl

-- This checks that assignments inside an `if` update both variables when the condition is true
-- and leave both unchanged when it is false.
example (a : α) (b : β) (choose : Bool) (left : α → m α) (right : β → m β) :
    (rdo
      let mut x := a
      let mut y := b
      if choose then
        x ← left x
        y ← right y
      return (x, y) : m (α × β)) =
      (if choose then
        left a >>=ₘ fun x ↦ right b >>=ₘ fun y ↦ mPure (x, y)
      else mPure (a, b)) := by
  cases choose <;> rfl

-- This checks that `if h : ...` provides a proof usable in its branch, here to index the list.
example (xs : List Nat) (fallback : m Nat) :
    (rdo
      if h : 0 < xs.length then
        return xs[0]'h
      else
        fallback : m Nat) = (if h : 0 < xs.length then mPure (xs[0]'h) else fallback) := rfl

-- This checks that `match ← x` runs `x` once, then selects the branch matching its result.
example [MeasurableSpace (Option α)] (x : m (Option α)) (next : α → m β) (fallback : m β) :
    (rdo
      match ← x with
      | some a => next a
      | none => fallback : m β) =
      x >>=ₘ (fun o ↦ match o with | some a => next a | none => fallback) := rfl

-- This checks that matching a value selects the corresponding action without adding a bind.
example (x : Option α) (next : α → m β) (fallback : m β) :
    (rdo
      match x with
      | some a => next a
      | none => fallback : m β) =
      (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

-- This checks that `if let some a := x` passes `a` to the first branch and uses the other
-- branch for `none`.
example (x : Option α) (next : α → m β) (fallback : m β) :
    (rdo
      if let some a := x then
        next a
      else
        fallback : m β) = (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

-- This checks that `unless` runs its body only when the condition is false, then continues
-- with the next action.
example (skip : Bool) (action : m PUnit) (next : m α) :
    (rdo
      unless skip do
        action
      next : m α) = (if skip then next else action >>=ₘ fun _ ↦ next) := by
  cases skip <;> rfl

-- This checks that an early `return` skips the rest of the block.
example (stop : Bool) (a : α) (next : m α) :
    (rdo
      if stop then return a
      next : m α) = (if stop then mPure a else next) := by
  cases stop <;> rfl

-- This checks that a final pattern binding returns `mPure PUnit.unit` on success and runs
-- the fallback on failure, even though no success body is written.
example (x : Option α) (fallback : m PUnit) :
    (rdo
      let some _ := x | fallback : m PUnit) =
      (match x with | some _ => mPure PUnit.unit | none => fallback) := by
  cases x <;> rfl

-- This checks the same fallback behavior for `let some _ ← x`, which must first run `x` once.
example [MeasurableSpace (Option α)] (x : m (Option α)) (fallback : m PUnit) :
    (rdo
      let some _ ← x | fallback : m PUnit) =
      x >>=ₘ (fun a ↦ match a with | some _ => mPure PUnit.unit | none => fallback) := by
  congr 1
  funext a
  cases a <;> rfl

-- This checks that a successful pattern binding in a nested block reaches `next`, while
-- `return ← fallback` exits the enclosing block and skips `next`.
example (x : Option α) (fallback next : m β) :
    (rdo
      do let some _ := x | return ← fallback
      next : m β) = (match x with | some _ => next | none => fallback) := by
  cases x <;> rfl

-- This checks that importing `rdo` preserves pattern fallbacks in ordinary `do` notation.
example {n : Type → Type v} [Monad n] (x : Option α) (fallback : n PUnit) :
    (do
      let some _ := x | fallback : n PUnit) =
      (match x with | some _ => pure PUnit.unit | none => fallback) := by
  cases x <;> rfl

end Test.Control
