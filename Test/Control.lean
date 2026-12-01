module

import RandomDo.RDo.Core

set_option linter.style.header false
set_option linter.privateModule false

/-!
# Branching and early return in `rdo`

The branch actions are arbitrary, making their selection and sequencing part of each equality.
-/

open MeasureTheory

namespace Test.Control

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

private def branch (choose : Bool) (left right : m α) : m α := rdo
  if choose then
    left
  else
    right

-- An `if` with an `else` runs exactly the selected branch.
example (choose : Bool) (left right : m α) :
    branch choose left right = (if choose then left else right) := by
  cases choose <;> rfl

private def updateIf (a : α) (b : β) (choose : Bool)
    (left : α → m α) (right : β → m β) : m (α × β) := rdo
  let mut x := a
  let mut y := b
  if choose then
    x ← left x
    y ← right y
  return (x, y)

-- With no `else`, the false branch preserves both variables; the true branch updates them in order.
example (a : α) (b : β) (choose : Bool) (left : α → m α) (right : β → m β) :
    updateIf a b choose left right =
    (if choose then
      left a >>=ₘ fun x ↦ right b >>=ₘ fun y ↦ mPure (x, y)
    else mPure (a, b)) := by
  cases choose <;> rfl

private def headOr (xs : List Nat) (fallback : m Nat) : m Nat := rdo
  if h : 0 < xs.length then
    return xs[0]'h
  else
    fallback

-- The proof introduced by a dependent `if` is available for a bounds-checked access in its branch.
example (xs : List Nat) (fallback : m Nat) :
    headOr xs fallback = (if h : 0 < xs.length then mPure (xs[0]'h) else fallback) := rfl

private def matchAction [MeasurableSpace (Option α)]
    (x : m (Option α)) (next : α → m β) (fallback : m β) : m β := rdo
  match ← x with
  | some a => next a
  | none => fallback

-- `match ←` runs its source action once, then selects a branch using the returned value.
example [MeasurableSpace (Option α)] (x : m (Option α)) (next : α → m β) (fallback : m β) :
    matchAction x next fallback =
    x >>=ₘ (fun o ↦ match o with | some a => next a | none => fallback) := rfl

private def matchValue (x : Option α) (next : α → m β) (fallback : m β) : m β := rdo
  match x with
  | some a => next a
  | none => fallback

-- A pure `match` selects the corresponding action and makes its pattern variable available.
example (x : Option α) (next : α → m β) (fallback : m β) :
    matchValue x next fallback =
    (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

private def ifLet (x : Option α) (next : α → m β) (fallback : m β) : m β := rdo
  if let some a := x then
    next a
  else
    fallback

-- `if let` passes the matched value to the success action and uses the fallback on failure.
example (x : Option α) (next : α → m β) (fallback : m β) :
    ifLet x next fallback = (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

private def unlessThen (skip : Bool) (action : m PUnit) (next : m α) : m α := rdo
  unless skip do
    action
  next

-- `unless` runs its action only when the condition is false, then continues with the next action.
example (skip : Bool) (action : m PUnit) (next : m α) :
    unlessThen skip action next = (if skip then next else action >>=ₘ fun _ ↦ next) := by
  cases skip <;> rfl

private def earlyReturn (stop : Bool) (a : α) (next : m α) : m α := rdo
  if stop then return a
  next

-- An early return bypasses the following action; the other branch still runs it.
example (stop : Bool) (a : α) (next : m α) :
    earlyReturn stop a next = (if stop then mPure a else next) := by
  cases stop <;> rfl

end Test.Control
