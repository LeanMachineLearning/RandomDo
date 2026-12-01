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

-- The equation retains only `left` when choose is true and only `right` when it is false.
-- Abstract actions make accidentally sequencing both branches or reversing them observable.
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

-- When choose is false the result must be the original pair (a, b). When true, the generated
-- binds must run `left a` before `right b` and return both new values, not either old variable.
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

-- `xs[0]'h` cannot elaborate without the proof introduced by `if h`. The equation also checks
-- that an empty list selects `fallback`, rather than trying to read its nonexistent first element.
example (xs : List Nat) (fallback : m Nat) :
    headOr xs fallback = (if h : 0 < xs.length then mPure (xs[0]'h) else fallback) := rfl

private def matchAction [MeasurableSpace (Option α)]
    (x : m (Option α)) (next : α → m β) (fallback : m β) : m β := rdo
  match ← x with
  | some a => next a
  | none => fallback

-- The expected term binds `x` exactly once. A `some a` must call `next a`, and `none` must call
-- `fallback`; moving the source action into a branch or losing its result changes this term.
example [MeasurableSpace (Option α)] (x : m (Option α)) (next : α → m β) (fallback : m β) :
    matchAction x next fallback =
    x >>=ₘ (fun o ↦ match o with | some a => next a | none => fallback) := rfl

private def matchValue (x : Option α) (next : α → m β) (fallback : m β) : m β := rdo
  match x with
  | some a => next a
  | none => fallback

-- With a pure scrutinee there should be no bind before the match: `some a` goes straight to
-- `next a`, while `none` goes straight to the supplied fallback action.
example (x : Option α) (next : α → m β) (fallback : m β) :
    matchValue x next fallback =
    (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

private def ifLet (x : Option α) (next : α → m β) (fallback : m β) : m β := rdo
  if let some a := x then
    next a
  else
    fallback

-- `if let some a := x` must have the same two branches as an Option match. In particular,
-- `next` receives the value inside `some`, and the fallback is used only for `none`.
example (x : Option α) (next : α → m β) (fallback : m β) :
    ifLet x next fallback = (match x with | some a => next a | none => fallback) := by
  cases x <;> rfl

private def unlessThen (skip : Bool) (action : m PUnit) (next : m α) : m α := rdo
  unless skip do
    action
  next

-- If skip is true, the term must be just `next`. Otherwise it must bind `action` before `next`.
-- This distinguishes the negated condition of `unless` from an ordinary if, and checks fallthrough.
example (skip : Bool) (action : m PUnit) (next : m α) :
    unlessThen skip action next = (if skip then next else action >>=ₘ fun _ ↦ next) := by
  cases skip <;> rfl

private def earlyReturn (stop : Bool) (a : α) (next : m α) : m α := rdo
  if stop then return a
  next

-- With stop=true, the entire result must be `mPure a`, with no occurrence of `next`. With
-- stop=false, it must be `next`. Merely checking a returned number in MId would not detect
-- accidentally running an effect after the early return.
example (stop : Bool) (a : α) (next : m α) :
    earlyReturn stop a next = (if stop then mPure a else next) := by
  cases stop <;> rfl

private def terminalFallback (x : Option α) (fallback : m PUnit) : m PUnit := rdo
  let some _ := x | fallback

-- There is no explicit success body. A successful pattern must synthesize measurable pure
-- PUnit, whereas none must execute the supplied fallback. Core's default expansion uses
-- ordinary pure here, so the abstract monad is essential to catch accidental delegation to it.
example (x : Option α) (fallback : m PUnit) :
    terminalFallback x fallback =
      (match x with | some _ => mPure PUnit.unit | none => fallback) := by
  cases x <;> rfl

private def terminalActionFallback [MeasurableSpace (Option α)]
    (x : m (Option α)) (fallback : m PUnit) : m PUnit := rdo
  let some _ ← x | fallback

-- The arrow form goes through a different core elaborator before reaching the fallback
-- handler. It must bind `x` once, then make the same success/failure choice as the pure form.
example [MeasurableSpace (Option α)] (x : m (Option α)) (fallback : m PUnit) :
    terminalActionFallback x fallback =
      x >>=ₘ (fun a ↦ match a with | some _ => mPure PUnit.unit | none => fallback) := by
  unfold terminalActionFallback
  congr 1
  funext a
  cases a <;> rfl

private def nestedFallback (x : Option α) (fallback next : m β) : m β := rdo
  do let some _ := x | return ← fallback
  next

-- The terminal binding belongs to the inner block, not to the enclosing sequence. On success
-- execution must reach `next`; on failure `return ← fallback` must bypass it. This catches
-- consuming the outer continuation as the binding's success body or returning unit too far out.
example (x : Option α) (fallback next : m β) :
    nestedFallback x fallback next = (match x with | some _ => next | none => fallback) := by
  cases x <;> rfl

private def coreFallback {n : Type → Type v} [Monad n]
    (x : Option α) (fallback : n PUnit) : n PUnit := do
  let some _ := x | fallback

-- Our fallback handler registers against core's syntax node. Importing it must leave ordinary
-- do intact: this version has only a core Monad instance and still uses core's pure on success.
example {n : Type → Type v} [Monad n] (x : Option α) (fallback : n PUnit) :
    coreFallback x fallback = (match x with | some _ => pure PUnit.unit | none => fallback) := by
  cases x <;> rfl

end Test.Control
