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

-- For [1,2,3], the two loop variables must become 123 and 3, and the state log must be [1,2,3].
-- The digits detect a changed visit order; the count and log detect skipped or duplicated work.
#guard run (visit [1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- With no list elements, neither accumulator changes and `record` is never called. Checking
-- both the result and empty log distinguishes doing nothing from running a body and discarding it.
#guard run (visit ([] : List Nat) record) == ((0, 0), [])

-- rfl reduces the logical array loop, which must visit 1,2,3 just like the list loop. This
-- checks the reference implementation; it does not exercise the unsafe executable replacement.
example : run (visit #[1, 2, 3] record) = ((123, 3), [1, 2, 3]) := rfl

-- #guard executes the optimized array loop. Its result and effect log must match the reference
-- result above, so an incorrect index/update in the executable replacement cannot hide behind rfl.
#guard run (visit #[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- The executable array loop must stop before attempting to read index zero of an empty array:
-- both accumulators stay zero and no call to `record` appears in the log.
#guard run (visit (#[] : Array Nat) record) == ((0, 0), [])

-- The Vector instance delegates to the array loop. Result (123,3) and log [1,2,3] check that
-- the conversion neither changes element order nor drops or duplicates an effect.
#guard run (visit #v[1, 2, 3] record) == ((123, 3), [1, 2, 3])

-- A Vector with length zero must also follow the empty-array path:
-- no elements, updates, or effects.
#guard run (visit (#v[] : Vector Nat 0) record) == ((0, 0), [])

-- The body must receive a membership proof for the original collection.
private def withProof {ρ : Type} [Membership Nat ρ]
    [MeasurableSpaceForIn' MId ρ Nat inferInstance]
    (xs : ρ) (value : (x : Nat) → x ∈ xs → Nat) : MId Nat := rdo
  let mut s := 0
  for h : x in xs rdo
    s := s + value x h
  return s

-- `withProof` passes h to a callback requiring x ∈ the original xs; its polymorphic definition
-- would not compile if that proof were absent or about another list. This call also checks visits
-- 1,2,3 produce the expected sum through the membership-aware List instance.
#guard (withProof [1, 2, 3] (fun x _ ↦ x)).run == 6

-- Instantiate the same proof-dependent callback for Array. The sum checks execution of the
-- separate membership-aware array instance, while elaboration checks the type of its proof.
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

-- Zero is recorded but skipped by both accumulators; nine is recorded and then breaks.
-- Thus only 1 and 2 contribute to (12,2), and seven is never recorded. Keeping the log makes
-- effects before continue/break observable even though those elements do not affect the result.
#guard run (breakContinue [1, 0, 2, 9, 7] record) == ((12, 2), [1, 0, 2, 9])

-- Check the same input through the optimized Array instance: an incorrect done/yield branch
-- would either include zero/nine in the accumulators or reach the final seven in the log.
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

-- The running sums are 1,3,6, so return must happen at the third element. Neither element four
-- nor the trailing record 99 may execute; the returned six and exact log check both boundaries.
#guard run (earlyReturn [1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- The executable Array path must also return six at the third element, retaining only the
-- effects for 1,2,3. This exercises its early-return encoding rather than only normal exhaustion.
#guard run (earlyReturn #[1, 2, 3, 4] record) == (some 6, [1, 2, 3])

-- The sum for [1,2] never exceeds four. Exhaustion must therefore reach the trailing action,
-- producing none and log [1,2,99], rather than incorrectly treating exhaustion as an early return.
#guard run (earlyReturn [1, 2] record) == (none, [1, 2, 99])

private def nested (record : Nat → m PUnit) : m PUnit := rdo
  for a in [1, 2] rdo
    for b in [0, 1, 2, 3] rdo
      if b = 0 then continue
      if b = 2 then break
      record (10 * a + b)
    record (10 * a)

-- For each outer a, continue skips b=0, b=1 records 10*a+1, and break prevents b=2/3 from
-- recording. The following 10*a and the second outer iteration must still run. Log [11,10,21,20]
-- catches an inner jump incorrectly targeting the outer loop. No mutable variables are involved,
-- so this also exercises the unit loop-state layout rather than an accumulator tuple.
#guard run (nested record) == (⟨⟩, [11, 10, 21, 20])

private def zipped (xs : Array (Nat × Nat)) (ys : Array Nat) : MId Int := rdo
  let mut s := 0
  for (x, y) in xs, weight in ys rdo
    s := s + ((x : Int) - y) * weight
  return s

-- The two visited pairs contribute -20 and 60, giving 40. The unannotated zero must acquire
-- type Int from the body despite the pattern binder and comma expansion; prematurely defaulting
-- s to Nat would make the assignment ill-typed. Exhausting ys must stop before the extra (99,0).
#guard (zipped #[(1, 3), (4, 1), (99, 0)] #[10, 20]).run == 40

-- Reversing which array is longer must still visit exactly two pairs and return 40. This
-- checks the other exhaustion path: the extra weight 99 must not cause another iteration.
#guard (zipped #[(1, 3), (4, 1)] #[10, 20, 99]).run == 40

-- The supported delimiter is `rdo`; the condition is checked before the first iteration.
private def whileLoop (n : Nat) : MId Nat := rdo
  let mut i := 0
  while i < n rdo
    i := i + 1
  return i

-- With n=0 the first condition is false, so the body must not increment i even once.
#guard (whileLoop 0).run == 0

-- With n=3 the successive conditions see i=0,1,2,3. Stopping at three checks that the condition
-- uses the updated mutable variable, rather than the value captured before entering the loop.
#guard (whileLoop 3).run == 3

private def nextOption : PseudoRand Nat (Option Nat) := fun s ↦
  (if s.down < 3 then some s.down else none, ⟨s.down + 1⟩)

private def whileLet : PseudoRand Nat Nat := rdo
  let mut total := 0
  while let some x ← nextOption rdo
    if x = 1 then continue
    total := total + x
  return total

-- Inspired by core's whileRepeat.lean. The condition returns some 0, some 1, some 2, then none;
-- continue skips adding one but must still re-run the condition. The result is two, and state
-- four counts all condition calls, including the failing one. Caching, skipping, or duplicating
-- the condition would change this pair (or make the loop fail to terminate).
#guard (let (a, s) := (whileLet.run ⟨0⟩).run; (a, s.down)) == (2, 4)

private def postTest (stop : Bool) : MId Nat := rdo
  let mut count := 0
  repeat rdo
    count := count + 1
    if count = 2 then break
  until stop
  return count + 10

-- Even though the exit condition is already true, repeat-until must execute the body once.
-- The resulting count one plus the trailing ten must give eleven, not ten from a pre-test loop.
#guard (postTest true).run == 11

-- With an always-false exit condition, the explicit break must stop the loop at count two,
-- then reach the trailing return. If that return were parsed as part of the loop body, it
-- would instead exit on the first iteration with eleven. The expected result is twelve.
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

-- Core's forInRangeWF.lean recurses on children inside a membership-aware list loop. Lean
-- must similarly accept Tree.size without a manual termination proof: the loop's proof binder
-- and wf_preprocess lemmas must expose that child is smaller than t. The four-node tree also
-- checks that each recursive result contributes to the returned count.
#guard (Tree.node [.node [], .node [.node []]]).size.run == 4

end Test.Loops
