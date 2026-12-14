module

public import RandomDoTest.RDoMeasurable

set_option linter.style.header false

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

example (c : ℝ) : IsProbabilityMeasure (walkMem c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkMemArray c) := by rdo_prob

example (c : ℝ) : IsProbabilityMeasure (walkMemVector c) := by rdo_prob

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

/-- The uniform distribution on a set `s` of reals is a probability measure when `s` has a positive
and finite volume, which hypotheses prove. -/
example {s : Set ℝ} (h₀ : volume s ≠ 0) (h₁ : volume s ≠ ⊤) :
    IsProbabilityMeasure (uniform (m := Measure) s) := by
  rdo_prob

example {s : Set ℝ} (h₀ : volume s ≠ 0) (h₁ : volume s ≠ ⊤) :
    IsProbabilityMeasure (rdo
      let x ← uniform s
      let y ← gaussianReal x 1
      return y : Measure ℝ) := by
  rdo_prob

/-- A condition that no hypothesis proves is handed back. -/
example {s : Set ℝ} (h₀ : volume s ≠ 0) (h : volume s < ⊤) :
    IsProbabilityMeasure (uniform (m := Measure) s) := by
  rdo_prob
  guard_target =ₛ volume s ≠ ⊤
  exact h.ne

/-- On a countable type, the condition is that `s` is finite and nonempty. -/
example {s : Set ℤ} (hf : s.Finite) (hne : s.Nonempty) :
    IsProbabilityMeasure (uniform s) := by
  rdo_prob

example {s : Set ℤ} (hf : s.Finite) (h : 0 ∈ s) :
    IsProbabilityMeasure (uniform s) := by
  rdo_prob
  guard_target =ₛ s.Nonempty
  exact ⟨0, h⟩

/-! ## Conditions on a value drawn -/

/-- The parameter of `exponential` is drawn. -/
noncomputable def mixture : Measure ℝ := rdo
  let u ← uniformInterval (m := Measure) (1 : ℝ) 2
  exponential (m := Measure) u

-- The condition is handed back almost everywhere, where it holds.
/--
error: unsolved goals
⊢ ∀ᵐ (u : ℝ) ∂uniformInterval 1 2, 0 < u
-/
#guard_msgs in
example : IsProbabilityMeasure mixture := by rdo_prob

/-- A hypothesis proves the condition. -/
example (h : ∀ᵐ u ∂uniformInterval (m := Measure) (1 : ℝ) 2, 0 < u) :
    IsProbabilityMeasure mixture := by
  rdo_prob

/-- Two parameters drawn one after the other. -/
noncomputable def mixtureTwice : Measure ℝ := rdo
  let u ← uniformInterval (m := Measure) (1 : ℝ) 2
  let v ← (exponential (m := Measure) u : Measure ℝ)
  exponential (m := Measure) v

/--
error: unsolved goals
⊢ ∀ᵐ (u : ℝ) ∂uniformInterval 1 2, 0 < u

⊢ ∀ᵐ (u : ℝ) ∂uniformInterval 1 2, ∀ᵐ (v : ℝ) ∂exponential u, 0 < v
-/
#guard_msgs in
example : IsProbabilityMeasure mixtureTwice := by rdo_prob

/-- A condition under the hypothesis of an `if`. -/
noncomputable def expBelowOne : Measure ℝ := rdo
  let x ← uniformInterval (m := Measure) (0 : ℝ) 1
  if x < 1 then exponential (m := Measure) x else return 0

/--
error: unsolved goals
⊢ ∀ᵐ (x : ℝ) ∂uniformInterval 0 1, x < 1 → 0 < x
-/
#guard_msgs in
example : IsProbabilityMeasure expBelowOne := by rdo_prob

/-- A condition on the parameter, after a draw, is handed back as it is. -/
noncomputable def shiftByExponential (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal 0 1
  let y ← (exponential (m := Measure) c : Measure ℝ)
  return x + y

example (c : ℝ) (hc : 1 < 2 * c) : IsProbabilityMeasure (shiftByExponential c) := by
  rdo_prob
  guard_target =ₛ 0 < c
  linarith

/-- A goal stated almost everywhere. -/
example : ∀ᵐ x ∂gaussianReal 0 1,
    IsProbabilityMeasure (exponential (m := Measure) (x ^ 2 + 1) : Measure ℝ) := by
  rdo_prob

/-- A goal stated eventually, along another filter. -/
example : ∀ᶠ n : ℕ in Filter.atTop,
    IsProbabilityMeasure (exponential (m := Measure) ((n : ℝ) + 1) : Measure ℝ) := by
  rdo_prob

-- A `let` in the context of the condition stays in the goal handed back.
/--
error: unsolved goals
⊢ ∀ᵐ (x : ℝ) ∂gaussianReal 0 1,
    let c := x - 1;
    0 < c
-/
#guard_msgs in
example : ∀ᵐ x ∂gaussianReal 0 1, let c := x - 1;
    IsProbabilityMeasure (exponential (m := Measure) c : Measure ℝ) := by
  rdo_prob

-- A continuation that is not a `fun` gives its variable the name `x`.
/--
error: unsolved goals
κ : ℝ → Measure ℝ
hκ : Measurable κ
⊢ ∀ᵐ (x : ℝ) ∂gaussianReal 0 1, IsProbabilityMeasure (κ x)
-/
#guard_msgs in
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) :
    IsProbabilityMeasure (gaussianReal 0 1 >>=ₘ κ) := by
  rdo_prob

-- Nothing is proved about an unknown family.
/--
error: `rdo_prob` made no progress
-/
#guard_msgs in
example {κ : ℝ → Measure ℝ} : ∀ᵐ x ∂gaussianReal 0 1, IsProbabilityMeasure (κ x) := by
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

/-! ## Kernels defined as structures -/

/-- The coercion of a kernel to a function is looked through. -/
example (c : ℝ) : IsProbabilityMeasure (shiftKernel c) := by rdo_prob

/-- Looking through the coercion of `twoStepKernel`, then through `twoStep`, takes two units of
fuel. -/
example (c : ℝ) : IsProbabilityMeasure (twoStepKernel c) := by
  fail_if_success rdo_prob (fuel := 1)
  rdo_prob (fuel := 2)

example (c : ℝ) : IsProbabilityMeasure (shiftKernel c >>=ₘ fun x ↦ twoStepKernel x) := by rdo_prob

/-- A kernel defined from another one by a kernel of Mathlib. -/
noncomputable def shiftedKernel : Kernel ℝ ℝ := shiftKernel.comap (· + 1) (by fun_prop)

example (c : ℝ) : IsProbabilityMeasure (shiftedKernel c) := by rdo_prob

/-- A kernel given as a variable is a probability measure by an instance. -/
example {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] (c : ℝ) : IsProbabilityMeasure (κ c) := by rdo_prob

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

-- When `rdo_prob` leaves goals, the attribute fails and adds nothing.
/--
error: unsolved goals
c : ℝ
⊢ 0 < c
-/
#guard_msgs in
@[rdo_prob]
noncomputable def exponentialOf (c : ℝ) : Measure ℝ := exponential (m := Measure) c

/-- error: Unknown identifier `isProbabilityMeasure_exponentialOf` -/
#guard_msgs in
#check isProbabilityMeasure_exponentialOf

-- When `rdo_prob` fails, the attribute reports the failure and adds no instance.
/--
error: `rdo_prob` made no progress
-/
#guard_msgs in
@[rdo_prob]
noncomputable def lebesgue : Measure ℝ := volume

/-- error: Unknown identifier `isProbabilityMeasure_lebesgue` -/
#guard_msgs in
#check isProbabilityMeasure_lebesgue

noncomputable def test : Measure ℝ := rdo
  let x ← uniformInterval (1 : ℝ) 2
  let y ← exponential (m := Measure) x
  return y

example : IsProbabilityMeasure test := by
  rdo_prob
  filter_upwards [ae_cond_mem measurableSet_Ico] with x hx
  exact zero_lt_one.trans_le hx.1

end Test.RDoProb

end
