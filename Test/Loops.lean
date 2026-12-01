module

import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import RandomDo.RDo.Loop
meta import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
meta import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

set_option linter.style.header false
set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Loop execution and control flow in `rdo`

A deterministic state action records visited elements. The result checks mutable loop variables;
the final state checks which effects ran and their order. Runtime checks also exercise the
optimized array implementation, which is not used by kernel reduction.
-/

open MeasureTheory

namespace Test.Loops

variable {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]
  {ρ : Type} [MeasurableSpaceForIn m ρ Nat]

private def visit (xs : ρ) (record : Nat → m PUnit) : m (Nat × Nat) := rdo
  let mut digits := 0
  let mut count := 0
  for x in xs rdo
    record x
    digits := 10 * digits + x
    count := count + 1
  return (digits, count)

private def record (x : Nat) : PseudoRand (List Nat) PUnit := fun s ↦ (⟨⟩, ⟨s.down ++ [x]⟩)

private def run {α : Type} [MeasurableSpace α] (x : PseudoRand (List Nat) α) : α × List Nat :=
  let (a, s) := x.run ⟨[]⟩
  (a, s.down)

-- List iteration visits each element once, in order, and carries both mutable variables.
#guard run (visit [1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- An empty list leaves the initial accumulators and effect log unchanged.
#guard run (visit ([] : List Nat) record) == ((0, 0), [])

-- Kernel reduction checks the reference array implementation.
example : run (visit #[1, 2, 3] record) = ((123, 3), [1, 2, 3]) := rfl

-- The optimized array implementation produces the same result and effect log at runtime.
#guard run (visit #[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- An empty array runs no body and retains the initial accumulators.
#guard run (visit (#[] : Array Nat) record) == ((0, 0), [])

-- Vector iteration preserves the element order and all effects of the delegated array loop.
#guard run (visit #v[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- A zero-length vector runs no body.
#guard run (visit (#v[] : Vector Nat 0) record) == ((0, 0), [])

-- The body must receive a membership proof for the original collection.
private def withProof {ρ : Type} [Membership Nat ρ]
    [MeasurableSpaceForIn' MId ρ Nat inferInstance]
    (xs : ρ) (value : (x : Nat) → x ∈ xs → Nat) : MId Nat := rdo
  let mut s := 0
  for h : x in xs rdo
    s := s + value x h
  return s

-- List membership syntax supplies the proof required by the body for each element.
#guard (withProof [1, 2, 3] (fun x _ ↦ x)).run == 6

-- Array membership syntax supplies the proof required by the body for each element.
#guard (withProof #[1, 2, 3] (fun x _ ↦ x)).run == 6

-- Skipping zero must skip both the digit shift and the count increment.
private def breakContinue (xs : ρ) (record : Nat → m PUnit) : m (Nat × Nat) := rdo
  let mut digits := 0
  let mut count := 0
  for x in xs rdo
    record x
    if x = 0 then continue
    if x = 9 then break
    digits := 10 * digits + x
    count := count + 1
  return (digits, count)

-- `continue` skips both updates at zero; `break` stops before the effect for seven.
#guard run (breakContinue [1, 0, 2, 9, 7] record) == ((12, 2), [1, 0, 2, 9])

-- The optimized array loop preserves the same `continue` and `break` behavior.
#guard run (breakContinue #[1, 0, 2, 9, 7] record) == ((12, 2), [1, 0, 2, 9])

-- Early return keeps the accumulated value and effects, and bypasses the trailing action.
private def earlyReturn (xs : ρ) (record : Nat → m PUnit) : m (Option Nat) := rdo
  let mut s := 0
  for x in xs rdo
    record x
    s := s + x
    if s > 4 then return some s
  record 99
  return none

-- Returning at sum six retains prior effects and skips both the loop tail and the trailing action.
#guard run (earlyReturn [1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- Early return also escapes an array loop with its accumulated value and effects intact.
#guard run (earlyReturn #[1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- If the threshold is never reached, execution falls through and records the trailing 99.
#guard run (earlyReturn [1, 2] record) == (none, [1, 2, 99])

-- Inner loops must report their control flow and mutable-variable updates to the outer loop.
private def nested : MId Nat := rdo
  let mut s := 0
  for x in [1, 2] rdo
    for y in [10, 20] rdo
      s := s + x * y
  return s

-- Both nested loops update the shared accumulator across all four pairs.
#guard nested.run == 90

-- Parallel iteration stops when either collection is exhausted.
private def zipped (xs ys : Array Nat) : MId Nat := rdo
  let mut s := 0
  for x in xs, y in ys rdo
    s := s + x * y
  return s

-- A shorter second collection stops the loop before the extra element of the first.
#guard (zipped #[1, 2, 99] #[10, 20]).run == 50

-- A shorter first collection stops the loop before the extra element of the second.
#guard (zipped #[1, 2] #[10, 20, 99]).run == 50

-- The supported delimiter is `rdo`; the condition is checked before the first iteration.
private def whileLoop (n : Nat) : MId Nat := rdo
  let mut i := 0
  while i < n rdo
    i := i + 1
  return i

-- A false initial condition executes no iterations.
#guard (whileLoop 0).run == 0

-- The condition is rechecked after each update, stopping exactly at the bound.
#guard (whileLoop 3).run == 3

end Test.Loops
