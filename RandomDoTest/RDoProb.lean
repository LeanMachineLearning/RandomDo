module

public import RandomDo

set_option linter.style.header false

/-!
# The `rdo_prob` tactic

These tests check that `rdo_prob` proves that `rdo` programs are probability measures, together
with the conditions on the parameters of their distributions.
-/

open MeasureTheory ProbabilityTheory Distributions Std.WP MeasureTheory.WP ExpectationBounds

@[expose] public section

namespace Test.RDoProb

/-! ## Draws and `return` -/

example (c : ℝ) : IsProbabilityMeasure (gaussianReal c 1) := by rdo_prob

noncomputable def shiftBy (c : ℝ) : Measure ℝ := rdo
  return c + 1

example (c : ℝ) : IsProbabilityMeasure (shiftBy c) := by rdo_prob [shiftBy]

/-- A second draw whose parameter depends on the first one. -/
noncomputable def twoStep (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

example (c : ℝ) : IsProbabilityMeasure (twoStep c) := by rdo_prob [twoStep]

example : ∀ c, IsProbabilityMeasure (twoStep c) := by rdo_prob [twoStep]

/-! ## Distributions and their parameters -/

/-- A draw from `bernoulli`, whose parameter is checked by `norm_num`. -/
noncomputable def coinShift (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  let x ← gaussianReal c 1
  if b then return x else return -x

example (c : ℝ) : IsProbabilityMeasure (coinShift c) := by rdo_prob [coinShift]

example : IsProbabilityMeasure (binomial (m := Measure) 10 (1 / 2 : ℝ)) := by rdo_prob

example : IsProbabilityMeasure (geometric (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

example : IsProbabilityMeasure (poisson (m := Measure) (3 : ℝ)) := by rdo_prob

example : IsProbabilityMeasure (exponential (m := Measure) (R := ℝ) (2 : ℝ)) := by rdo_prob

example (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (exponential (m := Measure) (R := ℝ) r) := by
  rdo_prob

example : IsProbabilityMeasure (gaussian (0 : ℝ) (1 : ℝ) : Measure ℝ) := by rdo_prob

example : IsProbabilityMeasure (gamma (m := Measure) (R := ℝ) (2 : ℝ) 3) := by rdo_prob

example (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IsProbabilityMeasure (gamma (m := Measure) (R := ℝ) a r) := by
  rdo_prob

example : IsProbabilityMeasure (beta (m := Measure) (R := ℝ) (2 : ℝ) 3) := by rdo_prob

/-- The scale `0` gives `dirac x₀`. -/
example (x₀ : ℝ) : IsProbabilityMeasure (cauchy (m := Measure) (R := ℝ) x₀ 0) := by rdo_prob

example : IsProbabilityMeasure (pareto (m := Measure) (R := ℝ) (1 : ℝ) 2) := by rdo_prob

example : IsProbabilityMeasure (uniformInterval (m := Measure) (0 : ℝ) 1) := by rdo_prob

/-- `vcgen` evaluates the condition `1 < 7` itself. -/
example : IsProbabilityMeasure (uniformInterval (m := Measure) (1 : ℤ) 7) := by rdo_prob

example : IsProbabilityMeasure (uniformInterval (m := Measure) (1 : ℕ) 7) := by rdo_prob

/-! ## `if` and `match` -/

noncomputable def branchOn (c : ℝ) : Measure ℝ := rdo
  if 0 < c then
    let x ← gaussianReal c 1
    return x
  else
    let x ← gaussianReal 0 1
    return x

example (c : ℝ) : IsProbabilityMeasure (branchOn c) := by rdo_prob [branchOn]

/-- A `match` on the argument. -/
noncomputable def pickByArg (n : ℕ) : Measure ℝ := rdo
  match n with
  | 0 => gaussianReal 2 3
  | _ => gaussianReal 0 1

/-- `vcgen` unfolds a definition by pattern matching only on a constructor: `unfold` does it
here. -/
example (n : ℕ) : IsProbabilityMeasure (pickByArg n) := by
  unfold pickByArg
  rdo_prob

/-- A `match` on a draw. -/
noncomputable def shiftByCoin (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  match b with
  | true => return c
  | false => return c + 1

example (c : ℝ) : IsProbabilityMeasure (shiftByCoin c) := by rdo_prob [shiftByCoin]

/-! ## Loops -/

noncomputable def walkFor (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for _ in List.range 3 rdo
    let x ← gaussianReal c 1
    s := s + x
  return s

example (c : ℝ) : IsProbabilityMeasure (walkFor c) := by rdo_prob [walkFor]

noncomputable def walkForArray (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example (c : ℝ) : IsProbabilityMeasure (walkForArray c) := by rdo_prob [walkForArray]

noncomputable def walkForVector (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #v[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example (c : ℝ) : IsProbabilityMeasure (walkForVector c) := by rdo_prob [walkForVector]

/-- A loop over a list, whose body reads `i < 3` off `h : i ∈ List.range 3`. -/
noncomputable def walkMem (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : i in List.range 3 rdo
    let k : Fin 3 := ⟨i, List.mem_range.mp h⟩
    let x ← gaussianReal (k + c : ℝ) 1
    s := s + x
  return s

example (c : ℝ) : IsProbabilityMeasure (walkMem c) := by rdo_prob [walkMem]

/-- An early `return`, which goes through `Break.runK`. -/
noncomputable def firstAboveOr (c : ℝ) : Measure ℝ := rdo
  for i in List.range 3 rdo
    if c < i then
      return (i : ℝ)
  return c

example (c : ℝ) : IsProbabilityMeasure (firstAboveOr c) := by rdo_prob [firstAboveOr]

set_option experimental.intrinsic true in
/-- The invariant of a `for` loop and an assertion do not bear on the mass. -/
noncomputable def sumAsserted (xs : List ℕ) : Measure ℕ := rdo
  let mut total := 0
  for x in xs invariant _ _ => atLeast 1 rdo
    total := total + x
  assert atLeast 1
  return total

example (xs : List ℕ) : IsProbabilityMeasure (sumAsserted xs) := by rdo_prob [sumAsserted]

set_option experimental.intrinsic true in
/-- A `while` loop with a termination measure. `rdo_prob` hands back the decrease of this
measure. -/
noncomputable def countdown (n : ℕ) : Measure ℕ := rdo
  let mut remaining := n
  while remaining > 0
    invariant _ => exactly 1
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

example (n : ℕ) : IsProbabilityMeasure (countdown n) := by
  rdo_prob [countdown]
  simp +zetaDelta [Variant.evalsTo_ofMeasure, Variant.evalsBelow_ofMeasure_nat,
    Assertion.NondetFun.evalsTo_pure]
  split_ifs <;> simp_all

/-! ## Definitions inside a program -/

noncomputable def outer (c : ℝ) : Measure ℝ := rdo
  let x ← coinShift c
  let y ← gaussianReal x 1
  return y

example (c : ℝ) : IsProbabilityMeasure (outer c) := by rdo_prob [outer, coinShift]

/-- Without its name, a definition drawn from is handed back as a measure of mass `1`. -/
example (c : ℝ) : IsProbabilityMeasure (outer c) := by
  rdo_prob [outer]
  guard_target = (coinShift c) Set.univ = 1
  have : IsProbabilityMeasure (coinShift c) := by rdo_prob [coinShift]
  exact measure_univ

/-- A Markov kernel gives probability measures. -/
example {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] (c : ℝ) :
    IsProbabilityMeasure (κ c >>=ₘ fun x ↦ gaussianReal x 1) := by rdo_prob

/-! ## Hypotheses that hold almost everywhere -/

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ)
    (hprob : ∀ᵐ x ∂gaussianReal 0 1, IsProbabilityMeasure (κ x)) :
    IsProbabilityMeasure (gaussianReal 0 1 >>=ₘ κ) := by rdo_prob

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) (hprob : ∀ᵐ x ∂gaussianReal 0 1, κ x Set.univ = 1) :
    IsProbabilityMeasure (gaussianReal 0 1 >>=ₘ κ) := by rdo_prob

/-- A hypothesis on a draw that depends on an earlier one is taken at the value of this draw. -/
example {κ : ℝ → ℝ → Measure ℝ} (hκ : Measurable (Function.uncurry κ)) (c : ℝ)
    (hprob : ∀ x, ∀ᵐ y ∂gaussianReal x 1, IsProbabilityMeasure (κ x y)) :
    IsProbabilityMeasure (rdo
      let x ← gaussianReal c 1
      let y ← gaussianReal x 1
      κ x y : Measure ℝ) := by
  rdo_prob

-- A hypothesis on another measure is not used: the goal is handed back at the point.
/--
error: unsolved goals
case vc1
κ : ℝ → Measure ℝ
hκ : Measurable κ
hprob : ∀ᵐ (x : ℝ) ∂gaussianReal 1 1, IsProbabilityMeasure (κ x)
a✝ : ℝ
⊢ (κ a✝) Set.univ = 1
-/
#guard_msgs in
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ)
    (hprob : ∀ᵐ x ∂gaussianReal 1 1, IsProbabilityMeasure (κ x)) :
    IsProbabilityMeasure (gaussianReal 0 1 >>=ₘ κ) := by rdo_prob

/-! ## The scope of the specifications -/

/-- Outside `rdo_prob`, `vcgen` keeps `MeasureTheory.Measure.spec`, which gives the integral. -/
example : ⦃ exactly 1 ⦄ (bernoulli (m := Measure) (1 / 2 : ℝ)) ⦃ fun _ ↦ exactly 1 ⦄ := by
  set_option experimental.vcgen true in vcgen
  guard_target = 1 = ∫⁻ _, 1 ∂(bernoulli (m := Measure) (1 / 2 : ℝ))
  have : IsProbabilityMeasure (bernoulli (m := Measure) (1 / 2 : ℝ)) := by rdo_prob
  rw [lintegral_one, measure_univ]

end Test.RDoProb
