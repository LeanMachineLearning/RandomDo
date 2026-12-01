/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.RDo.Loop

/-!
# Inference at the boundary between `rdo` and core's elaborator

These tests use an abstract measurable space monad: reducing to `Id` would hide mistakes in
recognizing the monad's extra instance argument. The equations also fix the result types and
operations that inference must choose.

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

-- Neither the definition nor its callback supplies a result type. The action `x` must determine
-- the monad, and `f a` must determine the possibly different result type β. Checking the whole
-- list equality catches inference that leaves a hole or incorrectly keeps α as the result type.
example (xs : List (m α)) (f : α → β) :
    inferredMap xs f = xs.map (fun x ↦ x >>=ₘ fun a ↦ mPure (f a)) := rfl

private abbrev TaggedResult (_tag : Type) (n : (α : Type) → [MeasurableSpace α] → Type v) := n Nat

private def aliasedReturn {n : (α : Type) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad n] : TaggedResult Unit n := rdo
  return 1

-- The alias's final arguments are `Unit` and `n`, not a result type and a measurable space.
-- Recognizing every two-argument type application as a measurable monad would misread this one.
-- The elaborator must unfold the alias and obtain `n Nat` before constructing the return.
example {n : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad n] :
    aliasedReturn (n := n) = (mPure 1 : n Nat) := rfl

private def expectsInt {n : Type → Type v} (x : Monad.toMeasurableSpaceMonad n Int) := x

private def inferredAdapter {n : Type → Type v} [Monad n] (x : n Nat) := expectsInt (rdo
  let a ← x
  return a)

-- Here the expected result is Int, but the monad is still unknown. Binding `x` determines `n`;
-- the known Int result must reach `return a`, which inserts the value-level Nat-to-Int coercion.
-- Unfolding the adapter too soon used to lose that information and infer the wrong result type.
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

-- The outer match changes the result from γ b to γ true or γ false, including its measurable
-- space. The inner match and nested `rdo` must retain that refinement. This previously produced
-- an "unknown metavariable" error from a deferred instance request; all three return paths
-- must instead elaborate to pure at the corresponding type.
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

-- Collection, element, accumulator, and monad universes are independent. Only the accumulator
-- has a measurable space. This must still elaborate, without silently requiring spaces on ρ/ι
-- or equating their universes; the equation checks that each step receives the previous state.
example {ρ : Type w} {ι : Type w'} [MeasurableSpaceForIn m ρ ι]
    (xs : ρ) (init : α) (step : ι → α → m α) :
    polymorphicLoop xs init step =
      (mForIn xs init fun a state ↦
        step a state >>=ₘ fun state ↦ mPure (ForInStep.yield state)) >>=ₘ mPure := rfl

-- Ordinary declarations start elaborating at depth zero. Run the dependent-match case one
-- level deeper too: our workaround must use the block's actual starting depth, not assume zero.
-- Finishing instance synthesis and type checking ensures no temporary metavariables escape.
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
