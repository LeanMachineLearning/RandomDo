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
# Loops in `rdo`

These tests check how `for`, `while`, and `repeat` loops behave in `rdo` across different monads.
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

-- `record x` appends `x` to the list used as the `PseudoRand` state. The tests start with `[]`
-- so the final list shows which calls to `record` ran and in what order.
private def record (x : Nat) : PseudoRand (List Nat) PUnit := fun s ↦ (⟨⟩, ⟨s.down ++ [x]⟩)

private def run {α : Type} [MeasurableSpace α] (x : PseudoRand (List Nat) α) : α × List Nat :=
  let (a, s) := x.run ⟨[]⟩
  (a, s.down)

-- This checks that the list loop visits each element once in order and preserves updates
-- to both mutable variables: the digits become 123 and the count becomes 3.
#guard run (visit [1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- This checks that an empty list loop leaves both variables unchanged and never runs the body.
#guard run (visit ([] : List Nat) record) == ((0, 0), [])

-- This checks by reduction that the logical array loop visits 1, 2, 3 and updates both variables.
example : run (visit #[1, 2, 3] record) = ((123, 3), [1, 2, 3]) := rfl

-- This checks that running the optimized array loop gives the same result and visits as above.
#guard run (visit #[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- This checks that an empty array loop leaves both variables unchanged and never runs the body.
#guard run (visit (#[] : Array Nat) record) == ((0, 0), [])

-- This checks that vector iteration visits each element once in order and updates both variables.
#guard run (visit #v[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- This checks that an empty vector loop leaves both variables unchanged and never runs the body.
#guard run (visit (#v[] : Vector Nat 0) record) == ((0, 0), [])

private def withProof {ρ : Type} [Membership Nat ρ]
    [MeasurableSpaceForIn' MId ρ Nat inferInstance]
    (xs : ρ) (value : (x : Nat) → x ∈ xs → Nat) : MId Nat := rdo
  let mut s := 0
  for h : x in xs rdo
    s := s + value x h
  return s

-- This checks that `for h : x in xs` provides a proof of `x ∈ xs` to the list loop body.
#guard (withProof [1, 2, 3] (fun x _ ↦ x)).run == 6

-- This checks that the same membership proof is available when looping over an array.
#guard (withProof #[1, 2, 3] (fun x _ ↦ x)).run == 6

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

-- This checks that `continue` skips the updates at 0 and `break` stops at 9. Both elements
-- are recorded before the jump, but only 1 and 2 contribute to the returned digits and count.
#guard run (breakContinue [1, 0, 2, 9, 7] record) == ((12, 2), [1, 0, 2, 9])

-- This checks the same `break` and `continue` behavior in the optimized array loop.
#guard run (breakContinue #[1, 0, 2, 9, 7] record) == ((12, 2), [1, 0, 2, 9])

private def earlyReturn (xs : ρ) (record : Nat → m PUnit) : m (Option Nat) := rdo
  let mut s := 0
  for x in xs rdo
    record x
    s := s + x
    if s > 4 then return some s
  record 99
  return none

-- This checks that `return` inside the loop exits the whole block: after the sum reaches 6,
-- neither the next element nor the trailing `record 99` runs.
#guard run (earlyReturn [1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- This checks the same early-return behavior in the optimized array loop.
#guard run (earlyReturn #[1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- This checks that finishing the loop without an early return reaches `record 99` and returns none.
#guard run (earlyReturn [1, 2] record) == (none, [1, 2, 99])

private def nested (record : Nat → m PUnit) : m PUnit := rdo
  for a in [1, 2] rdo
    for b in [0, 1, 2, 3] rdo
      if b = 0 then continue
      if b = 2 then break
      record (10 * a + b)
    record (10 * a)

-- This checks that `break` and `continue` in the inner loop affect only that loop.
-- Both outer iterations still reach the following action, giving the log [11, 10, 21, 20].
#guard run (nested record) == (⟨⟩, [11, 10, 21, 20])

private def zipped (xs : Array (Nat × Nat)) (ys : Array Nat) : MId Int := rdo
  let mut s := 0
  for (x, y) in xs, weight in ys rdo
    s := s + ((x : Int) - y) * weight
  return s

-- This checks that a comma-separated loop with a pair pattern infers `s : Int` from its body
-- and stops when the second array ends. The two iterations contribute -20 and 60.
#guard (zipped #[(1, 3), (4, 1), (99, 0)] #[10, 20]).run == 40

-- This checks that the comma-separated loop also stops when the first array ends.
#guard (zipped #[(1, 3), (4, 1)] #[10, 20, 99]).run == 40

private def whileLoop (n : Nat) : MId Nat := rdo
  let mut i := 0
  while i < n rdo
    i := i + 1
  return i

-- This checks that `while` never runs its body when the initial condition is false.
#guard (whileLoop 0).run == 0

-- This checks that `while` tests the updated value of `i` after each iteration and stops at 3.
#guard (whileLoop 3).run == 3

-- Starting at 0, this draw returns `some 0`, `some 1`, `some 2`, then `none`. It increments
-- the counter on every call, including the call returning `none`, so the final state tells
-- us how often `while let` evaluated its action.
private def nextOption : PseudoRand Nat (Option Nat) := fun s ↦
  (if s.down < 3 then some s.down else none, ⟨s.down + 1⟩)

private def whileLet : PseudoRand Nat Nat := rdo
  let mut total := 0
  while let some x ← nextOption rdo
    if x = 1 then continue
    total := total + x
  return total

-- This checks that `while let` reruns its action after `continue` and stops at `none`.
-- The action runs four times; skipping the value 1 leaves a sum of 2.
#guard (let (a, s) := (whileLet.run ⟨0⟩).run; (a, s.down)) == (2, 4)

private def postTest (stop : Bool) : MId Nat := rdo
  let mut count := 0
  repeat rdo
    count := count + 1
    if count = 2 then break
  until stop
  return count + 10

-- This checks that `repeat ... until` runs its body once even when the exit condition is true.
#guard (postTest true).run == 11

-- This checks that `break` exits `repeat ... until` and reaches the return after the loop.
-- That return must stay outside the loop body, giving 12 after two iterations.
#guard (postTest false).run == 12

private inductive Tree where
  | node (children : List Tree)

private def Tree.size (t : Tree) : MId Nat := rdo
  match t with
  | .node children =>
    let mut count := 1
    for _h : child in children rdo
      count := count + (← child.size)
    return count

-- This checks that Lean proves termination of recursion on children inside `for h : child in ...`
-- without a manual termination proof, and that the resulting function counts all four nodes.
#guard (Tree.node [.node [], .node [.node []]]).size.run == 4

end Test.Loops
