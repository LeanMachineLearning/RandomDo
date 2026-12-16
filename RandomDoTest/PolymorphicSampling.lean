module

public import RandomDoTest.RDoMeasurable
public meta import RandomDo
import Batteries.Data.Float.Basic
import Lean.Elab.Command

set_option linter.style.header false

/-!
# Polymorphic `rdo` programs

The programs of `Test.Computable`, written once over an arbitrary `MeasurableSpaceMonad` `m` and
drawing through the distributions of `RandomDo.Polymorphic.Distributions`. Read at `m := Measure`,
each one is the program of `Test.RDoMeasurable` when there is one, a program with a parameter is
measurable in it, checked by `rdo_measurable`, and a probability measure under the conditions on
the parameters of its distributions, checked by `rdo_prob`. Run at
`m := VariatesIO`, it samples.
-/

@[expose] public section

namespace Test.Polymorphic

-- Without `open Distributions`, `gaussian` is not the function of `HasGaussian`.
/-- error: Unknown identifier `gaussian` -/
#guard_msgs in
noncomputable example : MeasureTheory.Measure ℝ := gaussian (0 : ℝ) (1 : ℝ)

open Lean.Elab.Command MeasureTheory ProbabilityTheory Distributions

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {R : Type} [ScalarArith R]

def logPolymorphic {α : Type} [MeasurableSpace α] [Lean.ToMessageData α] (prog : VariatesIO α) :
    CommandElabM Unit := do
  let x ← IO.runVariates (m := IO) prog
  let y ← prog.runWith 42
  Lean.logInfo m!"x = {x}"
  Lean.logInfo m!"y (seed 42) = {y}"

def sumTwo [HasGaussian m R R R] : m R := rdo
  let x ← gaussian (0 : R) (1 : R)
  let y ← gaussian (0 : R) (1 : R)
  return x + y

example : sumTwo (m := Measure) (R := ℝ) = (rdo
      let x ← gaussianReal 0 1
      let y ← gaussianReal 0 1
      return x + y : Measure ℝ) := by
  simp [sumTwo]

run_cmd logPolymorphic (sumTwo (m := VariatesIO) (R := Float))

def unfoldSumTwo [HasGaussian m R R R] : m R := rdo
  let y ← sumTwo
  let x ← gaussian (0 : R) (1 : R)
  return x + y

example : IsProbabilityMeasure (unfoldSumTwo (m := Measure) (R := ℝ)) := by
  rdo_prob

run_cmd logPolymorphic (unfoldSumTwo (m := VariatesIO) (R := Float))

def centred [HasGaussian m R R R] (c : R) : m R := rdo
  let x ← gaussian c (1 : R)
  return x

example : centred (m := Measure) (R := ℝ) = Test.RDoMeasurable.centred := by
  funext c
  simp [centred, Test.RDoMeasurable.centred]

example : Measurable (centred (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (centred (m := VariatesIO) (R := Float) 20)

def branchOn [LT R] [DecidableLT R] [HasGaussian m R R R] (c : R) : m R := rdo
  if 0 < c then
    let x ← gaussian c (1 : R)
    return x
  else
    let x ← gaussian (0 : R) (1 : R)
    return x

example : branchOn (m := Measure) (R := ℝ) = Test.RDoMeasurable.branchOn := by
  funext c
  simp [branchOn, Test.RDoMeasurable.branchOn]

example : Measurable (branchOn (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (branchOn (m := VariatesIO) (R := Float) 20)

run_cmd logPolymorphic (branchOn (m := VariatesIO) (R := Float) (-1))

def coin [HasBernoulli m R] (p : R) : m Bool := rdo
  let b ← bernoulli (m := m) p
  return b

example : Measurable (coin (m := Measure) (R := ℝ)) := by rdo_measurable

example : IsProbabilityMeasure (coin (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

run_cmd logPolymorphic (coin (m := VariatesIO) (0.5 : Float))

/--
error: p < 0, p > 1 or p is NaN
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := VariatesIO) (2 : Float))

/--
error: p < 0, p > 1 or p is NaN
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := VariatesIO) (-1 : Float))

def twoCoins [HasBernoulli m R] (p : R) : m Bool := rdo
  let x ← coin (m := m) p
  let y ← coin (m := m) p
  return x && y

example : IsProbabilityMeasure (twoCoins (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

run_cmd logPolymorphic (twoCoins (m := VariatesIO) (0.5 : Float))

def ex1 [HasGaussian m R R R] : m R := rdo
  let mut x : R := 0
  for _ in List.range 1000 rdo
    let y ← gaussian (0 : R) (1 : R)
    x := x + y
  return x

example : IsProbabilityMeasure (ex1 (m := Measure) (R := ℝ)) := by rdo_prob

run_cmd logPolymorphic (ex1 (m := VariatesIO) (R := Float))

-- The other distributions. On `Measure`, each one is a probability measure for valid parameters.

def waitingTime [HasExponential m R R] (r : R) : m R := rdo
  let x ← exponential (m := m) r
  return x

example : IsProbabilityMeasure (exponential (m := Measure) (R := ℝ) (2 : ℝ)) := by rdo_prob

example (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (waitingTime (m := Measure) r) := by rdo_prob

example : Measurable (waitingTime (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (waitingTime (m := VariatesIO) (2 : Float))

-- The mean `1 / r` is infinite at `r = 0` and negative at `r < 0`, which Variates rejects.
/--
error: scale is NaN or infinite
-/
#guard_msgs in
run_cmd logPolymorphic (waitingTime (m := VariatesIO) (0 : Float))

/--
error: scale < 0
-/
#guard_msgs in
run_cmd logPolymorphic (waitingTime (m := VariatesIO) (-1 : Float))

def uniformUnit [HasUniformInterval m R] : m R := rdo
  let x ← uniformInterval (m := m) (0 : R) 1
  return x

example : IsProbabilityMeasure (uniformUnit (m := Measure) (R := ℝ)) := by rdo_prob

example : Measurable fun c : ℝ ↦ uniformInterval (m := Measure) c (c + 1) := by rdo_measurable

run_cmd logPolymorphic (uniformUnit (m := VariatesIO) (R := Float))

def die {N : Type} [MeasurableSpace N] [OfNat N 1] [OfNat N 7] [HasUniformInterval m N] : m N := rdo
  let k ← uniformInterval (m := m) (1 : N) 7
  return k

example : IsProbabilityMeasure (die (m := Measure) (N := ℤ)) := by rdo_prob

example : IsProbabilityMeasure (die (m := Measure) (N := ℕ)) := by rdo_prob

example : Measurable fun n : ℕ ↦ uniformInterval (m := Measure) n (2 * n + 1) := by
  rdo_measurable

run_cmd logPolymorphic (die (m := VariatesIO) (N := ℤ))

run_cmd logPolymorphic (die (m := VariatesIO) (N := ℕ))

def successes [HasBinomial m R] (p : R) : m ℕ := rdo
  let k ← binomial (m := m) 10 p
  return k

example : IsProbabilityMeasure (binomial (m := Measure) 10 (1 / 2 : ℝ)) := by rdo_prob

example : Measurable (successes (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (successes (m := VariatesIO) (0.5 : Float))

def failures [HasGeometric m R] (p : R) : m ℕ := rdo
  let k ← geometric (m := m) p
  return k

example : IsProbabilityMeasure (failures (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

example : Measurable (failures (m := Measure) (R := ℝ)) := by rdo_measurable

-- The probability `0` is invalid, as in Variates, so that its measure is zero.
example : (geometric (m := Measure) (0 : ℝ) : Measure ℕ) = 0 := by simp

run_cmd logPolymorphic (failures (m := VariatesIO) (0.5 : Float))

-- With `p = 1`, the first trial succeeds, so that there is no failure.
/-- info: x = 0
---
info: y (seed 42) = 0 -/
#guard_msgs in
run_cmd logPolymorphic (failures (m := VariatesIO) (1 : Float))

/--
error: p <= 0, p > 1 or p contains NaNs
-/
#guard_msgs in
run_cmd logPolymorphic (failures (m := VariatesIO) (0 : Float))

def arrivals [HasPoisson m R] (r : R) : m ℕ := rdo
  let k ← poisson (m := m) r
  return k

example : IsProbabilityMeasure (arrivals (m := Measure) (3 : ℝ)) := by rdo_prob

example : Measurable (arrivals (m := Measure) (R := ℝ)) := by rdo_measurable

example : (poisson (m := Measure) (-1 : ℝ) : Measure ℕ) = 0 := by simp

run_cmd logPolymorphic (arrivals (m := VariatesIO) (3 : Float))

/--
error: lam < 0 or lam is NaN
-/
#guard_msgs in
run_cmd logPolymorphic (arrivals (m := VariatesIO) (-1 : Float))

-- A program drawing from several distributions asks for them at once with `HasDistributions`.

def mixture [HasDistributions m R] (p : R) : m R := rdo
  let b ← bernoulli (m := m) p
  let u ← uniformInterval (m := m) (1 : R) 2
  let k ← binomial (m := m) 3 p
  if b then
    let x ← gaussian u (1 : R)
    return x + k
  else
    let x ← exponential (m := m) u
    return x

noncomputable example : Measure ℝ := mixture (m := Measure) (1 / 2 : ℝ)

run_cmd logPolymorphic (mixture (m := VariatesIO) (0.5 : Float))

end Test.Polymorphic

end
