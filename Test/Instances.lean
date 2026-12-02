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
# Polymorphic `rdo` programs

These tests check that polymorphic `rdo` programs can be used with `Measure`, `MId`, and
`PseudoRand` without changing their definitions.
-/

open MeasureTheory

namespace Test.Instances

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

-- We use a counter as the source of draws for the `PseudoRand` tests. Each draw returns the
-- current value and increments it by one, so the results are deterministic and let us check
-- the order and number of draws.
private def next : PseudoRand Nat Nat := fun s ↦ (s.down, ⟨s.down + 1⟩)

private def run {α : Type} [MeasurableSpace α] (x : PseudoRand Nat α) (seed : Nat) : α × Nat :=
  let (a, s) := x.run ⟨seed⟩
  (a, s.down)

-- This checks that `twice` passes the updated state to the second draw: starting at 4 gives
-- results 4 and 5, with final state 6.
#guard run (twice next) 4 == ((4, 5), 6)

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
#guard run (weightedSum [2, 3] next) 4 == (23, 6)

-- This checks that an empty loop makes no draws and leaves the state unchanged.
#guard run (weightedSum [] next) 4 == (0, 4)

end Test.Instances
