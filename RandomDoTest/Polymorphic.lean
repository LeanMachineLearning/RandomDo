/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

meta import RandomDo.MeasurableSpaceMonad.ForInInstances.List
meta import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import Mathlib.Control.Random
import RandomDo.MeasurableSpaceMonad.ForInInstances.List
import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import RandomDo.RDo.Loop

/-!
# Polymorphic `rdo` programs

These tests check that polymorphic `rdo` programs can be used with `Measure`, `MId`,
`PseudoRandM`, and `PseudoRandT` without changing their definitions.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open MeasureTheory

namespace Test.Polymorphic

private inductive TestTag

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]

private def twice (draw : m Nat) : m (Nat × Nat) := rdo
  let a ← draw
  let b ← draw
  return (a, b)

-- This checks that interpreting `twice` in `Measure` uses two binds and returns the pair
-- with `Measure.dirac`.
example (μ : Measure Nat) : twice μ =
    μ.bind (fun a ↦ μ.bind (fun b ↦ Measure.dirac (a, b))) := rfl

-- This checks that `twice` works with `MId`, returning the supplied value twice.
#guard (twice (m := MId) (3 : Nat)).run == (3, 3)

-- We use an incrementing counter as the source of draws for the `PseudoRandM` tests.
private def next : PseudoRandM TestTag Nat Nat := PseudoRandT.ofState fun s ↦ (s, s + 1)

-- This checks that `twice` passes the updated state to the second draw: starting at 4 gives
-- results 4 and 5, with final state 6.
#guard (twice next).run 4 == ((4, 5), 6)

-- This draw increments the counter while it is below `limit`, then fails in the `Option` base.
private def nextOrFail (limit : Nat) : PseudoRandT TestTag Nat Option Nat :=
  PseudoRandT.ofState fun s ↦
    if s < limit then some (s, s + 1) else none

-- This checks that the same polymorphic program works with an `Option` base, passing the
-- updated state between draws and returning the result and final state inside `some`.
#guard (twice (nextOrFail 6)).run 4 == some ((4, 5), 6)

-- This checks that failure on the second draw propagates through `PseudoRandT`:
-- the successful first draw must not turn the whole program into a success.
#guard (twice (nextOrFail 5)).run 4 == none

-- This checks that the transformed program agrees with ordinary `do` for any base monad,
-- including both returned values and the final generator state.
example {σ : Type} [RandomGen σ] {n : Type → Type v} [Monad n] (s : σ) :
    (twice (m := PseudoRandT TestTag σ n) (PseudoRandT.Internal.ofState Rand.next)).run s =
      (fun p ↦ (p.1, p.2.down)) <$> (do
        let a ← Rand.next
        let b ← Rand.next
        return (a, b) : RandGT σ n (Nat × Nat)).run ⟨s⟩ := rfl

-- This checks that the lawful instance is inferred when the base is itself a state transformer.
example : LawfulMeasurableSpaceMonad (PseudoRandT TestTag Nat (RandGT Bool Id)) := inferInstance

private def weightedSum (xs : List Nat) (draw : m Nat) : m Nat := rdo
  let mut s := 0
  for x in xs rdo
    let y ← draw
    s := s + x * y
  return s

-- This checks that the polymorphic list loop can be used with `Measure` without extra annotations.
noncomputable example (μ : Measure Nat) : Measure Nat := weightedSum [2, 3] μ

-- This checks the loop with `MId`: each draw returns 3, giving `2 * 3 + 3 * 3 = 15`.
#guard (weightedSum (m := MId) [2, 3] (3 : Nat)).run == 15

-- This checks that the loop draws once per element and passes the updated state between
-- iterations: draws 4 and 5 give `2 * 4 + 3 * 5 = 23`, with final state 6.
#guard (weightedSum [2, 3] next).run 4 == (23, 6)

-- This checks that an empty loop makes no draws and leaves the state unchanged.
#guard (weightedSum [] next).run 4 == (0, 4)

private def sumWhile [MeasurableSpaceLoop m] (n : Nat) (draw : m Nat) : m Nat := rdo
  let mut i := 0
  let mut total := 0
  while i < n rdo
    let x ← draw
    total := total + x
    i := i + 1
  return total

-- This checks that the same polymorphic `while` loop can be interpreted as a measure.
noncomputable example (μ : Measure Nat) : Measure Nat := sumWhile 3 μ

-- This checks the `while` loop with `MId`: three draws returning 3 give a sum of 9.
#guard (sumWhile (m := MId) 3 (3 : Nat)).run == 9

-- This checks that the `while` loop passes the updated state between draws: starting at 4,
-- the three draws return 4, 5, and 6, giving a sum of 15 and final state 7.
#guard (sumWhile 3 next).run 4 == (15, 7)

end Test.Polymorphic
