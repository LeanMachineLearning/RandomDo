/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.RDo.Core

/-!
# Inference, translation, and dead-code regressions for `rdo`

The equalities below use an abstract monad without laws. They check the generated operations,
so a dropped action or an accidental use of ordinary `pure`/`bind` cannot pass by reduction in
an `Id` instance. Independent universes also exercise construction of computation types.
-/

set_option linter.privateModule false

assert_not_exists MeasureTheory.MeasurableSpaceForIn MeasureTheory.rdoFor

open MeasureTheory

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

example (a : α) : (rdo return a : m α) = mPure a := rfl

example (x : m α) (f : α → m β) : (rdo
    let a ← x
    f a : m β) = x >>=ₘ f := rfl

-- An omitted success body must use measurable pure; the fallback runs only on failure.
example (x : Option α) (fallback : m PUnit) :
    (rdo let some _ := x | fallback : m PUnit) =
    (match x with | some _ => mPure PUnit.unit | none => fallback) := by
  cases x <;> rfl

-- The monadic right-hand side must run exactly once, before choosing either branch.
example [MeasurableSpace (Option α)] (x : m (Option α)) (fallback : m PUnit) :
    (rdo let some _ ← x | fallback : m PUnit) =
    (x >>=ₘ fun a => match a with | some _ => mPure PUnit.unit | none => fallback) := by
  congr 1
  funext a
  cases a <;> rfl

-- A terminal binding in a nested block must continue on success; its fallback may return early.
example (x : Option α) (fallback next : m β) :
    (rdo
      do let some _ := x | return ← fallback
      next : m β) =
    (match x with | some _ => next | none => fallback) := by
  cases x <;> rfl

-- An explicit success body retains its pattern-bound variables and result type.
example (x : Option α) (fallback : m α) :
    (rdo
      let some a := x | fallback
      return a : m α) =
    (match x with | some a => mPure a | none => fallback) := by
  cases x <;> rfl

-- Ordinary `do` behavior must remain unchanged for an arbitrary core monad.
example {n : Type u → Type v} [Monad n] (x : n (Option α)) (fallback : n PUnit) :
    (do let some _ ← x | fallback : n PUnit) =
    (x >>= fun a => match a with | some _ => pure PUnit.unit | none => fallback) := by
  congr 1
  funext a
  cases a <;> rfl

section

-- Core permits coercing the implicit `PUnit.unit`; using `skip` incorrectly required a unit result.
-- Keep the unusual coercion local to these two regression tests.
local instance : Coe PUnit Nat := ⟨fun _ => 7⟩

example {n : Type → Type v} [Monad n] (x : Option Nat) (fallback : n Nat) :
    (do let some _ := x | fallback : n Nat) =
    (match x with | some _ => pure 7 | none => fallback) := by
  cases x <;> rfl

example {n : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad n]
    (x : Option Nat) (fallback : n Nat) :
    (rdo let some _ := x | fallback : n Nat) =
    (match x with | some _ => mPure 7 | none => fallback) := by
  cases x <;> rfl

end

-- No result annotation: infer both the monad and a possibly different result type from the body.
private def inferredReturn (x : m α) (f : α → β) := rdo
  let a ← x
  return f a

example (x : m α) (f : α → β) : inferredReturn x f = x >>=ₘ fun a => mPure (f a) := rfl

-- In a callback, the unknown expected type can itself be an applied metavariable.
private def inferredMap (xs : List (m α)) (f : α → β) := xs.map fun x => rdo
  let a ← x
  return f a

example (xs : List (m α)) (f : α → β) :
    inferredMap xs f = xs.map (fun x => x >>=ₘ fun a => mPure (f a)) := rfl

-- Unfold an alias to detect a type hole, and let ordinary elaboration resolve that hole.
private def ExpectedType (α : Type u) := α

private def inferredAlias (x : m α) (f : α → β) := (rdo
  let a ← x
  return f a : ExpectedType _)

example (x : m α) (f : α → β) : inferredAlias x f = x >>=ₘ fun a => mPure (f a) := rfl

-- An action whose result is discarded must still be sequenced, exactly once and before `next`.
example (action : m PUnit) (next : m α) : (rdo
    action
    next : m α) = action >>=ₘ fun _ => next := rfl

-- Branches must preserve both mutable values and the order of their monadic updates.
example (a : α) (b : β) (choose : Bool) (left : α → m α) (right : β → m β) :
    (rdo
      let mut x := a
      let mut y := b
      if choose then
        x ← left x
        y ← right y
      return (x, y) : m (α × β)) =
    (if choose then
      left a >>=ₘ fun x => right b >>=ₘ fun y => mPure (x, y)
    else mPure (a, b)) := by
  cases choose <;> rfl

/--
warning: This `do` element and its control-flow region are dead code. Consider removing it.
-/
#guard_msgs in
example (a : α) : (rdo
    return a
    return true : m α) = mPure a := rfl

-- This directly exercises the `deadSyntactically` branch of `mkPureApp`: warning traversal
-- must neither typecheck the discarded Bool at α nor request a missing monad instance.
open Lean Meta Elab Term Do in
omit [MeasurableSpaceMonad m] in
example (x : m α) : x = x := by_elab
  let x ← getFVarFromUserName `x
  let expectedType ← inferType x
  let ops := MeasureTheory.RDo.randOps (← getMCtx).depth
  let ctx ← mkContext expectedType ops
  let e ← ops.mkPureApp ctx.doBlockResultType (mkConst ``Bool.true) |>.run
    { ctx with deadCode := .deadSyntactically }
  unless e.isMVar do
    throwError "Expected a fresh metavariable for syntactically dead code"
  unless ← isDefEq (← inferType e) expectedType do
    throwError "Incorrect monad application for syntactically dead code"
  mkEqRefl x

-- An alias's arguments need not be the result type and its measurable-space instance.
private abbrev TaggedResult (_tag : Type)
    (n : (α : Type) → [MeasurableSpace α] → Type v) := n Nat

example {n : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad n] :
    (rdo return 1 : TaggedResult Unit n) = (mPure 1 : n Nat) := rfl

-- A known result type must reach `return` even while the expected monad is unknown.
private def expectsInt {n : (α : Type) → [MeasurableSpace α] → Type v} (x : n Int) := x

private def inferredMonad {n : (α : Type) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad n] (x : n Nat) := expectsInt (rdo
  let a ← x
  return a)

example {n : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad n]
    (x : n Nat) : inferredMonad x = x >>=ₘ fun a => mPure (a : Int) := rfl

-- Unfolding the adapter first would erase its measurable-space parameter and lose the
-- known result type while the ordinary monad is still being inferred.
private def expectsAdaptedInt {n : Type → Type v}
    (x : Monad.toMeasurableSpaceMonad n Int) := x

private def inferredAdapter {n : Type → Type v} [Monad n] (x : n Nat) :=
    expectsAdaptedInt (rdo
  let a ← x
  return a)

example {n : Type → Type v} [Monad n] (x : n Nat) :
    inferredAdapter x = x >>= fun a => pure (a : Int) := rfl

-- Recognizing the instance argument must also allow aliases for its type.
private abbrev SpaceAlias (α : Type u) := MeasurableSpace α

example {γ : Type u} [SpaceAlias γ] (a : γ) :
    (rdo return a : m γ) = mPure a := rfl

-- The original stale-instance failure occurs even when a dependent match's result type is constant.
example (x : Option α) (fallback : α) :
    (rdo
      match (dependent := true) x with
      | none => return fallback
      | some a => return a : m α) = mPure (x.getD fallback) := by
  cases x <;> rfl

-- Refine the result type and its measurable space, including nested matches and a nested block.
example {γ : Bool → Type u} [∀ b, MeasurableSpace (γ b)] (b : Bool)
    (x : Option (γ true)) (fallback : γ true) (onFalse : γ false) :
    (rdo
      match (dependent := true) b with
      | true =>
        match (dependent := true) x with
        | none => return fallback
        | some a => (rdo return a)
      | false => return onFalse : m (γ b)) =
    (match b with | true => mPure (x.getD fallback) | false => mPure onFalse) := by
  cases b <;> cases x <;> rfl

-- The workaround must preserve effects and agree with ordinary `do` for an adapted core monad.
example (x : Option Nat) :
    (rdo
      let start ← (get : StateM Nat Nat)
      match (dependent := true) x with
      | none =>
        (set (start + 1) : StateM Nat Unit)
        return start
      | some k =>
        (set (start + k) : StateM Nat Unit)
        return k : Monad.toMeasurableSpaceMonad (StateM Nat) Nat) =
    (do
      let start ← get
      match (dependent := true) x with
      | none =>
        set (start + 1)
        return start
      | some k =>
        set (start + k)
        return k : StateM Nat Nat) := by
  cases x <;> rfl

-- Capture the block's actual starting depth, rather than assuming it starts at depth zero.
open Lean Elab Meta in
run_cmd Command.liftTermElabM do
  Term.withoutModifyingElabMetaStateWithInfo <| withNewMCtxDepth do
    let stx ← `(fun (m : (α : Type) → [MeasurableSpace α] → Type)
        [MeasurableSpaceMonad m] (x : Option Nat) => (rdo
      match (dependent := true) x with
      | none => return (0 : Nat)
      | some n => return n : m Nat))
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then
      throwError "Unresolved metavariables in rdo at a nonzero initial depth"
    check e
