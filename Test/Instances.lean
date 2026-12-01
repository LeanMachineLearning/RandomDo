module

import RandomDo.MeasurableSpaceMonad.ForInInstances.List
import RandomDo.MeasurableSpaceMonad.Instances.Measure
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import RandomDo.RDo.Loop
meta import RandomDo.MeasurableSpaceMonad.ForInInstances.List
meta import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

set_option linter.style.header false
set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Interpreting the same `rdo` programs in different monads

An arbitrary measure checks the `bind`/`dirac` interpretation. A deterministic state action in
`PseudoRand` makes the order and number of draws observable without relying on random output.
-/

open MeasureTheory

namespace Test.Instances

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]

private def twice (draw : m Nat) : m (Nat × Nat) := rdo
  let a ← draw
  let b ← draw
  return (a, b)

-- Specializing to Measure produces two nested binds followed by a Dirac measure.
example (μ : Measure Nat) : twice μ =
    μ.bind (fun a ↦ μ.bind (fun b ↦ Measure.dirac (a, b))) := rfl

-- The identity interpretation returns both supplied values.
#guard (twice (m := MId) (3 : Nat)).run == (3, 3)

private def next : PseudoRand Nat Nat := fun s ↦ (s.down, ⟨s.down + 1⟩)

private def run {α : Type} [MeasurableSpace α] (x : PseudoRand Nat α) (seed : Nat) : α × Nat :=
  let (a, s) := x.run ⟨seed⟩
  (a, s.down)

-- Two stateful draws return consecutive values in order and advance the state exactly twice.
#guard run (twice next) 4 == ((4, 5), 6)

private def weightedSum (xs : List Nat) (draw : m Nat) : m Nat := rdo
  let mut s := 0
  for x in xs rdo
    let y ← draw
    s := s + x * y
  return s

-- This specialization checks inference of the Measure loop instance.
noncomputable example (μ : Measure Nat) : Measure Nat := weightedSum [2, 3] μ

-- The identity interpretation uses the supplied draw value at each iteration.
#guard (weightedSum (m := MId) [2, 3] (3 : Nat)).run == 15

-- Unequal weights expose swapped draws; the final state checks that exactly two draws ran.
#guard run (weightedSum [2, 3] next) 4 == (23, 6)

-- An empty loop returns zero without advancing the initial state.
#guard run (weightedSum [] next) 4 == (0, 4)

end Test.Instances
