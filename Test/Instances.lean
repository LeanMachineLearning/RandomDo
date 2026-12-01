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

-- The SAME polymorphic `twice` definition must specialize to Measure.bind twice and dirac
-- on the ordered pair. Keeping μ arbitrary checks this interpretation without reducing the
-- program to a single deterministic result, where incorrect sequencing could be hidden.
example (μ : Measure Nat) : twice μ =
    μ.bind (fun a ↦ μ.bind (fun b ↦ Measure.dirac (a, b))) := rfl

-- Interpreting that definition in MId needs no change to the program or draw interface:
-- supplying the value three must return (3,3). The stateful check below tests draw order.
#guard (twice (m := MId) (3 : Nat)).run == (3, 3)

private def next : PseudoRand Nat Nat := fun s ↦ (s.down, ⟨s.down + 1⟩)

private def run {α : Type} [MeasurableSpace α] (x : PseudoRand Nat α) (seed : Nat) : α × Nat :=
  let (a, s) := x.run ⟨seed⟩
  (a, s.down)

-- From seed four, `next` first returns four and stores five, then returns five and stores six.
-- Thus (4,5) checks the order of results, while final state six checks exactly two draws ran.
#guard run (twice next) 4 == ((4, 5), 6)

private def weightedSum (xs : List Nat) (draw : m Nat) : m Nat := rdo
  let mut s := 0
  for x in xs rdo
    let y ← draw
    s := s + x * y
  return s

-- The generic loop must also elaborate at Measure with an arbitrary draw μ. No concrete
-- probabilities are evaluated here: this checks that specialization finds the List ForIn and
-- measurable-monad instances without changing the function or supplying extra annotations.
noncomputable example (μ : Measure Nat) : Measure Nat := weightedSum [2, 3] μ

-- MId supplies three on both iterations, so the weighted result must be 2*3 + 3*3 = 15.
#guard (weightedSum (m := MId) [2, 3] (3 : Nat)).run == 15

-- Stateful draws are four then five, so unequal weights give 2*4 + 3*5 = 23. Reversing
-- the draws would give 22; reusing seed four would give 20. Final state six additionally
-- checks that the loop advances the generator once per visited element.
#guard run (weightedSum [2, 3] next) 4 == (23, 6)

-- Empty input must return the initial sum zero AND retain seed four. The state check would
-- fail if a draw were performed before discovering that there are no elements to visit.
#guard run (weightedSum [] next) 4 == (0, 4)

end Test.Instances
