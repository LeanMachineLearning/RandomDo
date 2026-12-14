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
noncomputable example : MeasureTheory.Measure ℝ := gaussian (0 : ℝ) (1 : NNReal)

open Lean.Elab.Command MeasureTheory ProbabilityTheory Distributions

open scoped Scalar

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {R V : Type} [ScalarArith R] [ScalarArith V]

def logPolymorphic {α : Type} [MeasurableSpace α] [Lean.ToMessageData α] (prog : VariatesIO α) :
    CommandElabM Unit := do
  let x ← IO.runVariates (m := IO) prog
  let y ← prog.runWith 42
  Lean.logInfo m!"x = {x}"
  Lean.logInfo m!"y (seed 42) = {y}"

def sumTwo [HasGaussian m R V R] : m R := rdo
  let x ← gaussian (m := m) (0 : R) (1 : V)
  let y ← gaussian (m := m) (0 : R) (1 : V)
  return x + y

example : sumTwo (m := Measure) (R := ℝ) (V := NNReal) = (rdo
      let x ← gaussianReal 0 1
      let y ← gaussianReal 0 1
      return x + y : Measure ℝ) :=
  rfl

run_cmd logPolymorphic (sumTwo (m := VariatesIO) (R := Float) (V := Float))

def unfoldSumTwo [HasGaussian m R V R] : m R := rdo
  let y ← sumTwo (m := m) (V := V)
  let x ← gaussian (m := m) (0 : R) (1 : V)
  return x + y

example : IsProbabilityMeasure (unfoldSumTwo (m := Measure) (R := ℝ) (V := NNReal)) := by
  rdo_prob

run_cmd logPolymorphic (unfoldSumTwo (m := VariatesIO) (R := Float) (V := Float))

def centred [HasGaussian m R V R] (c : R) : m R := rdo
  let x ← gaussian (m := m) c (1 : V)
  return x

example : centred (m := Measure) (R := ℝ) (V := NNReal) = Test.RDoMeasurable.centred := rfl

example : Measurable (centred (m := Measure) (R := ℝ) (V := NNReal)) := by rdo_measurable

run_cmd logPolymorphic (centred (m := VariatesIO) (R := Float) (V := Float) 20)

def branchOn [LT R] [DecidableLT R] [HasGaussian m R V R] (c : R) : m R := rdo
  if 0 < c then
    let x ← gaussian (m := m) c (1 : V)
    return x
  else
    let x ← gaussian (m := m) (0 : R) (1 : V)
    return x

example : branchOn (m := Measure) (R := ℝ) (V := NNReal) = Test.RDoMeasurable.branchOn := rfl

example : Measurable (branchOn (m := Measure) (R := ℝ) (V := NNReal)) := by rdo_measurable

run_cmd logPolymorphic (branchOn (m := VariatesIO) (R := Float) (V := Float) 20)

run_cmd logPolymorphic (branchOn (m := VariatesIO) (R := Float) (V := Float) (-1))

def coin [HasBernoulli m R] (p : R) : m Bool := rdo
  let b ← bernoulli (m := m) p
  return b

example : Measurable (coin (m := Measure) (R := ℝ)) := by rdo_measurable

example : IsProbabilityMeasure (coin (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

run_cmd logPolymorphic (coin (m := VariatesIO) (0.5 : Float))

/--
error: expected 0 ≤ p ≤ 1, got 2.000000
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := VariatesIO) (2 : Float))

/--
error: expected 0 ≤ p ≤ 1, got -1.000000
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := VariatesIO) (-1 : Float))

def twoCoins [HasBernoulli m R] (p : R) : m Bool := rdo
  let x ← coin (m := m) p
  let y ← coin (m := m) p
  return x && y

example : IsProbabilityMeasure (twoCoins (m := Measure) (1 / 2 : ℝ)) := by rdo_prob

run_cmd logPolymorphic (twoCoins (m := VariatesIO) (0.5 : Float))

def ex1 [HasGaussian m R V R] : m R := rdo
  let mut x : R := 0
  for _ in List.range 1000 rdo
    let y ← gaussian (m := m) (0 : R) (1 : V)
    x := x + y
  return x

example : IsProbabilityMeasure (ex1 (m := Measure) (R := ℝ) (V := NNReal)) := by rdo_prob

run_cmd logPolymorphic (ex1 (m := VariatesIO) (R := Float) (V := Float))

-- The other distributions. On `Measure`, each one is a probability measure for valid parameters.

def waitingTime [HasExponential m R R] (r : R) : m R := rdo
  let x ← exponential (m := m) r
  return x

example : IsProbabilityMeasure (exponential (m := Measure) (R := ℝ) (2 : ℝ)) := by rdo_prob

example (r : ℝ) (hr : 0 < r) : IsProbabilityMeasure (waitingTime (m := Measure) r) := by rdo_prob

example : Measurable (waitingTime (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (waitingTime (m := VariatesIO) (2 : Float))

/--
error: expected 0 < r, got 0.000000
-/
#guard_msgs in
run_cmd logPolymorphic (waitingTime (m := VariatesIO) (0 : Float))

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

example : IsProbabilityMeasure (binomial (m := Measure) 10 (1 / 2 : ℝ)) :=
  isProbabilityMeasure_binomial

example : Measurable (successes (m := Measure) (R := ℝ)) := by rdo_measurable

run_cmd logPolymorphic (successes (m := VariatesIO) (0.5 : Float))

-- A program drawing from several distributions asks for them at once with `HasDistributions`.

def mixture [HasDistributions m R V] (p : R) : m R := rdo
  let b ← bernoulli (m := m) p
  let u ← uniformInterval (m := m) (1 : R) 2
  let k ← binomial (m := m) 3 p
  if b then
    let x ← gaussian (m := m) u (1 : V)
    return x + k
  else
    let x ← exponential (m := m) u
    return x

noncomputable example : Measure ℝ := mixture (m := Measure) (1 / 2 : ℝ)

run_cmd logPolymorphic (mixture (m := VariatesIO) (0.5 : Float))

/-! ## Vectors

A program on vectors is written once over a family `W` of types of vectors, one for each size.
Read at `W := fun n ↦ Fin n → ℝ`, it is a measure on vectors, measurable in its parameters, and
run at `W := TensorVec`, it samples. -/

/-- The sum of two vectors. -/
def addVectors {W : ℕ → Type} [VecArith W R] {n : ℕ} (x y : W n) : m (W n) := rdo
  return x + y

example (y : Fin 3 → ℝ) :
    Measurable fun x ↦ addVectors (m := Measure) (W := fun n ↦ Fin n → ℝ) x y := by
  rdo_measurable

example (x y : Fin 3 → ℝ) :
    IsProbabilityMeasure (addVectors (m := Measure) (W := fun n ↦ Fin n → ℝ) x y) := by
  rdo_prob

/-- The vector `[1, 2, 3]`. -/
def u : TensorVec 3 := VecArith.ofFn 3 fun i ↦ (i : ℕ).toFloat + 1

/-- The vector `[10, 20, 30]`. -/
def w : TensorVec 3 := VecArith.ofFn 3 fun i ↦ 10 * ((i : ℕ).toFloat + 1)

/-- info: [11.000000, 22.000000, 33.000000] -/
#guard_msgs in
#eval (addVectors (m := VariatesIO) u w).runWith 42

open UFunc in
def dotVectors {W : ℕ → Type} [Scalar R] [Vec W R] {n : ℕ} (x y : W n) : m R := rdo
  return sqrt <| dot x y

#eval (dotVectors (m := VariatesIO) u w).runWith 42

/-- The sum of two vectors, shifted in each entry by the same Gaussian draw. -/
def addVectorsShifted [HasGaussian m R V R] {W : ℕ → Type} [VecArith W R] {n : ℕ}
    (x y : W n) : m (W n) := rdo
  let z ← gaussian (m := m) (0 : R) (1 : V)
  return x + y + VecArith.replicate n z

example (y : Fin 3 → ℝ) :
    Measurable fun x ↦
      addVectorsShifted (m := Measure) (V := NNReal) (W := fun n ↦ Fin n → ℝ) x y := by
  rdo_measurable

example (x y : Fin 3 → ℝ) : IsProbabilityMeasure
    (addVectorsShifted (m := Measure) (V := NNReal) (W := fun n ↦ Fin n → ℝ) x y) := by
  rdo_prob

-- Since `u + -u` is exactly `0`, each entry of the sample is the same Gaussian draw.
/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let x ← (addVectorsShifted (m := VariatesIO) (V := Float) u (-u)).runWith 42
  return (List.ofFn (VecArith.get x)).all (· == VecArith.get x 0)

end Test.Polymorphic

end
