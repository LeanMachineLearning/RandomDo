module

import RandomDo.RDo.Core

set_option linter.style.header false
set_option linter.privateModule false

/-!
# Branching and early return in `rdo`

The branch actions are arbitrary, making their selection and sequencing part of each equality.
-/

open MeasureTheory

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

example (choose : Bool) (left right : m α) :
    (rdo
      if choose then left else right : m α) =
    (if choose then left else right) := by
  cases choose <;> rfl

-- A branch without an `else` preserves untouched mutable variables. Its updates run in order.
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

-- The proof introduced by a dependent `if` is available in its branch.
example (xs : List Nat) (fallback : m Nat) :
    (rdo
      if h : 0 < xs.length then
        return xs[0]'h
      else
        fallback : m Nat) =
    (if h : 0 < xs.length then mPure (xs[0]'h) else fallback) := rfl

example [MeasurableSpace (Option α)] (x : m (Option α)) (next : α → m β) (fallback : m β) :
    (rdo
      match ← x with
      | some a => next a
      | none => fallback : m β) =
    x >>=ₘ (fun o ↦ match o with | some a => next a | none => fallback) := rfl

example (x : Option α) (next : α → m β) (fallback : m β) :
    (rdo
      match x with
      | some a => next a
      | none => fallback : m β) =
    (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

example (x : Option α) (next : α → m β) (fallback : m β) :
    (rdo
      if let some a := x then
        next a
      else
        fallback : m β) =
    (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

example (skip : Bool) (action : m PUnit) (next : m α) :
    (rdo
      unless skip do action
      next : m α) =
    (if skip then next else action >>=ₘ fun _ ↦ next) := by
  cases skip <;> rfl

-- An early return bypasses the following action; the other branch still runs it.
example (stop : Bool) (a : α) (next : m α) :
    (rdo
      if stop then return a
      next : m α) =
    (if stop then mPure a else next) := by
  cases stop <;> rfl
