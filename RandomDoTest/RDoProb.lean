/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDoTest.RDoMeasurable

/-!
# The `rdo_prob` tactic on `rdo` programs

`rdo_prob` proves that an `rdo` program is a probability measure. There is one test here per
construct of `rdo`, on the programs of `Test.RDoMeasurable`, and tests of the `@[rdo_prob]`
attribute.
-/

open MeasureTheory ProbabilityTheory Distributions

@[expose] public section

namespace Test.RDoProb

open Test.RDoMeasurable

/-! ## `return` and `let x ← _` -/

example (c : ℝ) : IsProbabilityMeasure (shiftBy c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (centred c) := by rdo_prob

/-- The goal may quantify over the parameter. -/
example : ∀ c, IsProbabilityMeasure (twoStep c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (drawFromDraw c) := by rdo_prob

/-! ## Families given as hypotheses -/

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) [∀ c, IsProbabilityMeasure (κ c)] (c : ℝ) :
    IsProbabilityMeasure (κ c >>=ₘ fun x ↦ κ (x + c)) := by
  rdo_prob

/-- A `while` loop that is a probability measure by an instance. -/
example [∀ c, IsProbabilityMeasure (walkTo c)] (c : ℝ) :
    IsProbabilityMeasure (walkTo c >>=ₘ fun x ↦ gaussianReal x 1) := by
  rdo_prob

/-! ## `if … then … else` -/

example (c : ℝ) : IsProbabilityMeasure (branchOn c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (branchOnMem c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (branchWithProof c) := by rdo_prob

/-! ## `match` -/

example (n : ℕ) : IsProbabilityMeasure (pickByArg n) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (shiftByCoin c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (pickByTwo c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (signByCoin c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkByCoin c) := by rdo_prob

/-- A branch that `rdo_prob` cannot prove is handed back. -/
example (μ : Measure ℝ) (h : μ Set.univ = 1) (n : ℕ) : IsProbabilityMeasure (pickOr μ n) := by
  rdo_prob
  guard_target =ₛ IsProbabilityMeasure μ
  exact ⟨h⟩

/-! ## `for` -/

example (c : ℝ) : IsProbabilityMeasure (countUp c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkFor c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkForArray c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkForVector c) := by rdo_prob

example (xs : List ℝ) : IsProbabilityMeasure (addAll xs) := by rdo_prob

example (xs : Array ℝ) : IsProbabilityMeasure (addAllArray xs) := by rdo_prob

example (xs : Vector ℝ 3) : IsProbabilityMeasure (addAllVector xs) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (firstAbove c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (firstAboveOr c) := by rdo_prob

/-! ## Distributions that are probability measures under a condition -/

/-- The exponential distribution of rate `r` is a probability measure for `0 < r`, which
`positivity` proves here. -/
example (r : ℝ) : IsProbabilityMeasure (exponential (m := Measure) (r ^ 2 + 1) : Measure ℝ) := by
  rdo_prob

/-- A hypothesis proves the condition, directly or through `positivity`. -/
example (c : ℝ) (hc : 0 < c) : IsProbabilityMeasure (waitFor c) := by rdo_prob

example (c : ℝ) (hc : 1 < c) : IsProbabilityMeasure (waitFor c) := by rdo_prob

/-- Otherwise the condition is handed back, once for all the draws of the loop. -/
example (c : ℝ) (hc : 1 < 2 * c) : IsProbabilityMeasure (waitFor c) := by
  rdo_prob
  guard_target =ₛ 0 < c
  linarith

example : IsProbabilityMeasure (uniformInterval (m := Measure) (0 : ℝ) 1) := by rdo_prob

example (a b : ℝ) (h : a < b) : IsProbabilityMeasure (uniformInterval (m := Measure) a b) := by
  rdo_prob

example : IsProbabilityMeasure (uniformInterval (m := Measure) (1 : ℤ) 7) := by rdo_prob

example (n : ℕ) : IsProbabilityMeasure (uniformInterval (m := Measure) n (2 * n + 1)) := by
  rdo_prob

/-! ## What `rdo_prob` does not prove -/

-- A `while` loop needs a termination argument: `rdo_prob` makes no progress.
/--
error: `rdo_prob` made no progress
-/
#guard_msgs in
example (c : ℝ) : IsProbabilityMeasure (walkTo c) := by rdo_prob

/-- A `while` loop inside a program is handed back. -/
example (c : ℝ) (h : walkTo c Set.univ = 1) :
    IsProbabilityMeasure (walkTo c >>=ₘ fun x ↦ gaussianReal x 1) := by
  rdo_prob
  guard_target =ₛ IsProbabilityMeasure (walkTo c)
  exact ⟨h⟩

/-! ## Looking through definitions, and the `fuel` argument -/

example (c : ℝ) : IsProbabilityMeasure (layerTwo c) := by rdo_prob

noncomputable def branchLayer (c : ℝ) : Measure ℝ := branchOn c

/-- Splitting on the `if` of `branchOn` needs to look through `branchLayer` and `branchOn`. With
less fuel, `rdo_prob` makes no progress. -/
example (c : ℝ) : IsProbabilityMeasure (branchLayer c) := by
  fail_if_success rdo_prob (fuel := 1)
  rdo_prob (fuel := 2)

/-! ## The `@[rdo_prob]` attribute -/

-- The attribute adds the instances `isProbabilityMeasure_drift` and `isProbabilityMeasure_driftBy`.
attribute [rdo_prob] drift driftBy

example (c : ℝ) : IsProbabilityMeasure (drift c) := inferInstance

example (a c : ℝ) : IsProbabilityMeasure (driftBy a c) := isProbabilityMeasure_driftBy a c

/-- A program calling `drift` and `driftBy` uses their instances. -/
@[rdo_prob]
noncomputable def driftTwice (c : ℝ) : Measure ℝ := rdo
  let x ← drift c
  let y ← driftBy c x
  return x + y

/-- A program without a parameter. -/
@[rdo_prob]
noncomputable def standard : Measure ℝ := gaussianReal 0 1

example : IsProbabilityMeasure standard := inferInstance

/--
error: `@[rdo_prob]` applies to a program valued in `Measure`, but `notMeasure` is valued in
  ℝ
-/
#guard_msgs (whitespace := lax) in
@[rdo_prob]
noncomputable def notMeasure (c : ℝ) : ℝ := c

/-- error: `@[rdo_prob]` must be global -/
#guard_msgs in
@[local rdo_prob]
noncomputable def localAttr (c : ℝ) : Measure ℝ := Measure.dirac c

-- When `rdo_prob` fails, the attribute reports the failure and adds no instance.
/--
error: `rdo_prob` made no progress
-/
#guard_msgs in
@[rdo_prob]
noncomputable def lebesgue : Measure ℝ := volume

example : True := by
  fail_if_success exact (isProbabilityMeasure_lebesgue : _)
  trivial

end Test.RDoProb

end
