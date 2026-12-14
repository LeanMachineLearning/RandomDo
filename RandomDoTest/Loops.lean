/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
import RandomDo.RDo.Loop
meta import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
meta import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

/-!
# Loops in `rdo`

These tests check how `for`, `while`, and `repeat` loops behave in `rdo` across different monads.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open MeasureTheory Measure
open scoped ENNReal

namespace Test.Loops

private inductive TestTag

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

-- `record x` appends `x` to the list used as the `PseudoRandM` state. The tests start with `[]`
-- so the final list shows which calls to `record` ran and in what order.
private def record (x : Nat) : PseudoRandM TestTag (List Nat) PUnit :=
  PseudoRandT.ofState fun s ↦ (⟨⟩, s ++ [x])

-- This checks that the list loop visits each element once in order and preserves updates
-- to both mutable variables: the digits become 123 and the count becomes 3.
#guard (visit [1, 2, 3] record).run [] == ((123, 3), [1, 2, 3])

-- This checks that an empty list loop leaves both variables unchanged and never runs the body.
#guard (visit ([] : List Nat) record).run [] == ((0, 0), [])

-- This checks by reduction that the logical array loop visits 1, 2, 3 and updates both variables.
example : (visit #[1, 2, 3] record).run [] = ((123, 3), [1, 2, 3]) := rfl

-- This checks that running the optimized array loop gives the same result and visits as above.
#guard (visit #[1, 2, 3] record).run [] == ((123, 3), [1, 2, 3])

-- This checks that an empty array loop leaves both variables unchanged and never runs the body.
#guard (visit (#[] : Array Nat) record).run [] == ((0, 0), [])

-- This checks that vector iteration visits each element once in order and updates both variables.
#guard (visit #v[1, 2, 3] record).run [] == ((123, 3), [1, 2, 3])

-- This checks that an empty vector loop leaves both variables unchanged and never runs the body.
#guard (visit (#v[] : Vector Nat 0) record).run [] == ((0, 0), [])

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
#guard (breakContinue [1, 0, 2, 9, 7] record).run [] == ((12, 2), [1, 0, 2, 9])

-- This checks the same `break` and `continue` behavior in the optimized array loop.
#guard (breakContinue #[1, 0, 2, 9, 7] record).run [] == ((12, 2), [1, 0, 2, 9])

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
#guard (earlyReturn [1, 2, 3, 4] record).run [] == (some 6, [1, 2, 3])

-- This checks the same early-return behavior in the optimized array loop.
#guard (earlyReturn #[1, 2, 3, 4] record).run [] == (some 6, [1, 2, 3])

-- This checks that finishing the loop without an early return reaches `record 99` and returns none.
#guard (earlyReturn [1, 2] record).run [] == (none, [1, 2, 99])

private def nested (record : Nat → m PUnit) : m PUnit := rdo
  for a in [1, 2] rdo
    for b in [0, 1, 2, 3] rdo
      if b = 0 then continue
      if b = 2 then break
      record (10 * a + b)
    record (10 * a)

-- This checks that `break` and `continue` in the inner loop affect only that loop.
-- Both outer iterations still reach the following action, giving the log [11, 10, 21, 20].
#guard (nested record).run [] == (⟨⟩, [11, 10, 21, 20])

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

private def sumDraws (xs : ρ) (draw : m Nat) : m Nat := rdo
  let mut total := 0
  for _ in xs rdo
    total := total + (← draw)
  return total

-- This checks that the list loop samples twice from `μ` and returns the sum of the draws.
-- The equality holds for any measure, without assuming that its total mass is 1.
example (μ : Measure Nat) : sumDraws [0, 1] μ =
    μ.bind (fun a ↦ μ.bind (fun b ↦ dirac (a + b))) := by
  simp (disch := first | exact measurable_from_nat |
    exact measurable_fun_forInStep measurable_from_nat measurable_from_nat)
    only [sumDraws, List.mForIn_cons, List.mForIn_nil, mBind_assoc, mPure_mBind,
      mBind_mPure, Nat.zero_add]
  rfl

-- This checks that interpreting the same program over an array gives the same two-draw measure.
example (μ : Measure Nat) : sumDraws #[0, 1] μ =
    μ.bind (fun a ↦ μ.bind (fun b ↦ dirac (a + b))) := by
  simp (disch := first | exact measurable_from_nat |
    exact measurable_fun_forInStep measurable_from_nat measurable_from_nat)
    only [sumDraws, List.mForIn_toArray, List.mForIn_cons, List.mForIn_nil,
      mBind_assoc, mPure_mBind, mBind_mPure, Nat.zero_add]
  rfl

private def whileLoop (n : Nat) : MId Nat := rdo
  let mut i := 0
  while i < n rdo
    i := i + 1
  return i

-- This checks that `while` never runs its body when the initial condition is false.
#guard (whileLoop 0).run == 0

-- This checks that `while` tests the updated value of `i` after each iteration and stops at 3.
#guard (whileLoop 3).run == 3

-- Starting at 0, this draw returns `some 0`, `some 1`, `some 2`, then `none`.
private def nextOption : PseudoRandM TestTag Nat (Option Nat) :=
  PseudoRandT.ofState fun s ↦ (if s < 3 then some s else none, s + 1)

private def whileLet : PseudoRandM TestTag Nat Nat := rdo
  let mut total := 0
  while let some x ← nextOption rdo
    if x = 1 then continue
    total := total + x
  return total

-- This checks that `while let` reruns its action after `continue` and stops at `none`.
-- The action runs four times; skipping the value 1 leaves a sum of 2.
#guard whileLet.run 0 == (2, 4)

private def sampleUntilTrue [MeasurableSpaceLoop m] (draw : m Bool) : m Bool := rdo
  let mut result := false
  while true rdo
    result ← draw
    if result then break
  return result

private theorem sampleUntilTrue_eq_loop (μ : Measure Bool) : sampleUntilTrue μ =
    loop (fun _ ↦ μ.bind (fun b ↦
      if b then dirac (.done b) else dirac (.yield b))) false := by
  simp only [sampleUntilTrue, mBind_mPure, ite_true]
  rfl

private noncomputable def fairCoin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • dirac true + (2 : ℝ≥0∞)⁻¹ • dirac false

-- This checks that repeatedly sampling until true terminates with probability 1 for a fair coin.
-- Sampling once and reusing that result would instead leave half the mass in the loop.
example : IsProbabilityMeasure (sampleUntilTrue fairCoin) := by
  let step : Bool → Measure (ForInStep Bool) := fun _ ↦
    (2 : ℝ≥0∞)⁻¹ • dirac (.done true) + (2 : ℝ≥0∞)⁻¹ • dirac (.yield false)
  have hstep : (fun _ : Bool ↦ fairCoin.bind
      (fun b ↦ if b then dirac (ForInStep.done b) else dirac (ForInStep.yield b))) =
      step := by
    funext b
    ext s hs
    rw [bind_apply hs (by fun_prop)]
    simp [step, fairCoin, lintegral_add_measure, lintegral_smul_measure]
  rw [sampleUntilTrue_eq_loop, hstep]
  have htail (n : Nat) (b : Bool) : loopContinue step n b Set.univ = (2 : ℝ≥0∞)⁻¹ ^ n := by
    induction n generalizing b with
    | zero => simp
    | succ n ih =>
      rw [loopContinue_succ_apply_univ measurable_const]
      simp only [lintegral_add_measure, lintegral_smul_measure]
      rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
      rw [ForInStep.elim_done, ForInStep.elim_yield, ih]
      simp [pow_succ, mul_comm]
  refine (isProbabilityMeasure_loop_iff_tendsto_loopContinue (f := step) measurable_const
    (fun _ ↦ by norm_num [step, ← two_mul, ENNReal.mul_inv_cancel]) false).mpr ?_
  simp_rw [htail]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

-- This checks that the same loop has zero measure when every draw is false: it never exits,
-- so the `return` after the loop contributes no mass.
private theorem sampleUntilFalse_eq_zero : sampleUntilTrue (dirac false) = 0 := by
  rw [sampleUntilTrue_eq_loop]
  simp (disch := fun_prop) only [dirac_bind, Bool.false_eq_true, ite_false]
  have h (n : Nat) : loopExit (fun _ : Bool ↦ dirac (.yield false)) n false = 0 := by
    induction n with
    | zero => simp (disch := fun_prop) [loopExit, mBind, mPure]
    | succ n ih => simp (disch := fun_prop) [loopExit, mBind, ih]
  simp [loop, h]

private noncomputable def sampleOnceThenRepeat : Measure Bool := rdo
  let heads ← fairCoin
  sampleUntilTrue (dirac heads)

-- This checks that sampling only once, then repeating that result, returns with probability
-- 1/2. Heads exits and tails loops forever; the terminating mass must not be normalized to 1.
example : sampleOnceThenRepeat = (2 : ℝ≥0∞)⁻¹ • dirac true := by
  have htrue : sampleUntilTrue (dirac true) = dirac true := by
    rw [sampleUntilTrue_eq_loop, loop_eq (by fun_prop)]
    simp (disch := fun_prop) [dirac_bind]
  simp only [sampleOnceThenRepeat, mBind]
  ext s hs
  rw [bind_apply hs (measurable_of_countable _).aemeasurable]
  simp [fairCoin, lintegral_add_measure, lintegral_smul_measure, htrue,
    sampleUntilFalse_eq_zero]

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
