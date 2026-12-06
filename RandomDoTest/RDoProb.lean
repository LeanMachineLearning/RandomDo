module

public import RandomDoTest.RDoMeasurable

set_option linter.style.header false

/-!
# The `rdo_prob` tactic on `rdo` programs

`rdo_prob` proves that an `rdo` program is a probability measure. There is one test here per
construct of `rdo`, on the programs of `Test.RDoMeasurable`, and tests of the `@[rdo_prob]`
attribute.
-/

open MeasureTheory ProbabilityTheory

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

/-! ## What `rdo_prob` does not prove -/

-- A `while` loop needs a termination argument.
/-- error: `rdo_prob` cannot prove that this program is a probability measure -/
#guard_msgs (substring := true) in
example (c : ℝ) : IsProbabilityMeasure (walkTo c) := by rdo_prob

-- The exponential distribution of mean `c` is a probability measure only for `0 < c`.
/-- error: `rdo_prob` cannot prove that this program is a probability measure -/
#guard_msgs (substring := true) in
example (c : ℝ) : IsProbabilityMeasure (waitFor c) := by rdo_prob

/-! ## Looking through definitions, and the `fuel` argument -/

example (c : ℝ) : IsProbabilityMeasure (layerTwo c) := by rdo_prob

noncomputable def branchLayer (c : ℝ) : Measure ℝ := branchOn c

/-- Splitting on the `if` of `branchOn` needs to look through `branchLayer` and `branchOn`. -/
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

/-- error: `rdo_prob` must be a global attribute -/
#guard_msgs in
@[local rdo_prob]
noncomputable def localAttr (c : ℝ) : Measure ℝ := Measure.dirac c

-- When `rdo_prob` fails, the attribute reports the failure and adds no instance.
/-- error: `rdo_prob` cannot prove that this program is a probability measure -/
#guard_msgs (substring := true) in
@[rdo_prob]
noncomputable def lebesgue : Measure ℝ := volume

example : True := by
  fail_if_success exact (isProbabilityMeasure_lebesgue : _)
  trivial

end Test.RDoProb

end
