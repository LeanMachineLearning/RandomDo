/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.RDo.Loop

/-!
# Type inference in `rdo`

These tests check inference of the monad, result type, and measurable spaces.

Core references: `tests/elab/newdo.lean`, `doNotationIndexedMonad.lean`,
`doMatchDependent.lean`, and `doForMutUniv.lean` in Lean v4.35.0.
-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.Inference

universe u v w w'

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

private def inferredMap (xs : List (m α)) (f : α → β) := xs.map fun x ↦ rdo
  let a ← x
  return f a

-- This checks that `rdo` infers the monad from `x` and the result type from `f a`, without
-- a result type annotation on the definition or the callback.
example (xs : List (m α)) (f : α → β) :
    inferredMap xs f = xs.map (fun x ↦ x >>=ₘ fun a ↦ mPure (f a)) := rfl

private abbrev TaggedResult (_tag : Type) (n : (α : Type) → [MeasurableSpace α] → Type v) := n Nat

private def aliasedReturn {n : (α : Type) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad n] : TaggedResult Unit n := rdo
  return 1

-- This checks that `rdo` recognizes `n Nat` when the expected type is hidden behind an alias.
-- The alias has two arguments of its own, which must not be mistaken for those of `n Nat`.
example {n : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad n] :
    aliasedReturn (n := n) = (mPure 1 : n Nat) := rfl

private def expectsInt {n : Type → Type v} (x : Monad.toMeasurableSpaceMonad n Int) := x

private def inferredAdapter {n : Type → Type v} [Monad n] (x : n Nat) := expectsInt (rdo
  let a ← x
  return a)

-- This checks that inferring the monad from `x` preserves the expected result type `Int`,
-- so `return a` coerces the value from `Nat` to `Int`.
example {n : Type → Type v} [Monad n] (x : n Nat) :
    inferredAdapter x = x >>= fun a ↦ pure (a : Int) := rfl

private def dependentResult {γ : Bool → Type u} [∀ b, MeasurableSpace (γ b)]
    (b : Bool) (x : Option (γ true)) (fallback : γ true) (onFalse : γ false) : m (γ b) := rdo
  match (dependent := true) b with
  | true =>
    match (dependent := true) x with
    | none => return fallback
    | some a => (rdo return a)
  | false => return onFalse

-- This checks that nested dependent matches and nested `rdo` blocks use the result type
-- and measurable space appropriate to each branch.
example {γ : Bool → Type u} [∀ b, MeasurableSpace (γ b)]
    (b : Bool) (x : Option (γ true)) (fallback : γ true) (onFalse : γ false) :
    dependentResult (m := m) b x fallback onFalse =
      (match b with | true => mPure (x.getD fallback) | false => mPure onFalse) := by
  cases b <;> cases x <;> rfl

private def polymorphicLoop {ρ : Type w} {ι : Type w'} [MeasurableSpaceForIn m ρ ι]
    (xs : ρ) (init : α) (step : ι → α → m α) : m α := rdo
  let mut state := init
  for a in xs rdo
    state ← step a state
  return state

-- This checks that a loop allows independent universes for the collection, elements, and
-- accumulator, without requiring measurable spaces on the collection or its elements.
example {ρ : Type w} {ι : Type w'} [MeasurableSpaceForIn m ρ ι]
    (xs : ρ) (init : α) (step : ι → α → m α) :
    polymorphicLoop xs init step =
      (mForIn xs init fun a state ↦
        step a state >>=ₘ fun state ↦ mPure (ForInStep.yield state)) >>=ₘ mPure := rfl

-- This checks that dependent matching also works when `rdo` starts at a nonzero metavariable
-- depth, as it can when called by another elaborator, and leaves no unresolved metavariables.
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
    if e.hasMVar then throwError "Unresolved metavariables after dependent rdo matching"
    check e

end Test.Inference
