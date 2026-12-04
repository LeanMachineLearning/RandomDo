module

public import RandomDoTest.IsMarkov
public meta import RandomDo
import Batteries.Data.Float.Basic
import Lean.Elab.Command

set_option linter.style.header false

/-!
# Polymorphic `rdo` programs

The programs of `Test.Computable`, written once over an arbitrary `MeasurableSpaceMonad` `m` and
drawing through `HasGaussian` and `HasBernoulli`. Read at `m := Measure`, each one is a probability
measure, checked by `is_markov`, and is the program of `Test.IsMarkov` when there is one. Run at
`m := SamplerIO`, it samples.
-/

@[expose] public section

namespace Test.Polymorphic

open Test.IsMarkov Sampler Lean.Elab.Command MeasureTheory ProbabilityTheory

universe v

variable {m : (α : Type) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {R V : Type} [ScalarArith R] [ScalarArith V]

def test (prog : SamplerIO Float) : IO Unit := do
  let x ← IO.runRandPCG prog
  IO.println s!"x = {x}"

def logPolymorphic {α : Type} [MeasurableSpace α] [Lean.ToMessageData α] (prog : SamplerIO α) :
    CommandElabM Unit := do
  let x ← IO.runRandPCG (m := IO) prog
  let y ← prog.runWith 42
  Lean.logInfo m!"x = {x}"
  Lean.logInfo m!"y (seed 42) = {y}"

def sumTwo [HasGaussian m R V R] : m R := rdo
  let x ← HasGaussian.gaussian (m := m) (0 : R) (1 : V)
  let y ← HasGaussian.gaussian (m := m) (0 : R) (1 : V)
  return x + y

example : sumTwo (m := Measure) (R := ℝ) (V := NNReal) = Test.IsMarkov.sumTwo := rfl

run_cmd logPolymorphic (sumTwo (m := SamplerIO) (R := Float) (V := Float))

def unfoldSumTwo [HasGaussian m R V R] : m R := rdo
  let y ← sumTwo (m := m) (V := V)
  let x ← HasGaussian.gaussian (m := m) (0 : R) (1 : V)
  return x + y

example : IsProbabilityMeasure (unfoldSumTwo (m := Measure) (R := ℝ) (V := NNReal)) := by
  is_markov

run_cmd logPolymorphic (unfoldSumTwo (m := SamplerIO) (R := Float) (V := Float))

def centred [HasGaussian m R V R] (c : R) : m R := rdo
  let x ← HasGaussian.gaussian (m := m) c (1 : V)
  return x

example : centred (m := Measure) (R := ℝ) (V := NNReal) = Test.IsMarkov.centred := rfl

run_cmd logPolymorphic (centred (m := SamplerIO) (R := Float) (V := Float) 20)

def branchOn [LT R] [DecidableLT R] [HasGaussian m R V R] (c : R) : m R := rdo
  if 0 < c then
    let x ← HasGaussian.gaussian (m := m) c (1 : V)
    return x
  else
    let x ← HasGaussian.gaussian (m := m) (0 : R) (1 : V)
    return x

example : branchOn (m := Measure) (R := ℝ) (V := NNReal) = Test.IsMarkov.branchOn := rfl

run_cmd logPolymorphic (branchOn (m := SamplerIO) (R := Float) (V := Float) 20)

run_cmd logPolymorphic (branchOn (m := SamplerIO) (R := Float) (V := Float) (-1))

def coin [HasBernoulli m R] (p : R) : m Bool := rdo
  let b ← HasBernoulli.bernoulli (m := m) p
  return b

example : IsProbabilityMeasure (coin (m := Measure) (1 / 2 : ℝ)) := by is_markov

run_cmd logPolymorphic (coin (m := SamplerIO) (0.5 : Float))

/--
error: expected 0 ≤ p ≤ 1, got 2.000000
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := SamplerIO) (2 : Float))

/--
error: expected 0 ≤ p ≤ 1, got -1.000000
-/
#guard_msgs in
run_cmd logPolymorphic (coin (m := SamplerIO) (-1 : Float))

def twoCoins [HasBernoulli m R] (p : R) : m Bool := rdo
  let x ← coin (m := m) p
  let y ← coin (m := m) p
  return x && y

example : IsProbabilityMeasure (twoCoins (m := Measure) (1 / 2 : ℝ)) := by is_markov

run_cmd logPolymorphic (twoCoins (m := SamplerIO) (0.5 : Float))

def ex1 [HasGaussian m R V R] : m R := rdo
  let mut x : R := 0
  for _ in List.range 1000 rdo
    let y ← HasGaussian.gaussian (m := m) (0 : R) (1 : V)
    x := x + y
  return x

example : IsProbabilityMeasure (ex1 (m := Measure) (R := ℝ) (V := NNReal)) := by is_markov

run_cmd logPolymorphic (ex1 (m := SamplerIO) (R := Float) (V := Float))

-- The other distributions. On `Measure`, each one is a probability measure for valid parameters.

def waitingTime [HasExponential m R R] (s : R) : m R := rdo
  let x ← HasExponential.exponential (m := m) s
  return x

example : IsProbabilityMeasure (HasExponential.exponential (m := Measure) (R := ℝ) (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

run_cmd logPolymorphic (waitingTime (m := SamplerIO) (2 : Float))

def uniformUnit [HasUniform m R] : m R := rdo
  let x ← HasUniform.uniform (m := m) (0 : R) 1
  return x

example : IsProbabilityMeasure (HasUniform.uniform (m := Measure) (0 : ℝ) 1) :=
  cond_isProbabilityMeasure_of_finite (by simp) (by simp)

run_cmd logPolymorphic (uniformUnit (m := SamplerIO) (R := Float))

def die {N : Type} [MeasurableSpace N] [OfNat N 1] [OfNat N 7] [HasUniform m N] : m N := rdo
  let k ← HasUniform.uniform (m := m) (1 : N) 7
  return k

example : IsProbabilityMeasure (HasUniform.uniform (m := Measure) (1 : ℤ) 7) :=
  isProbabilityMeasure_uniformOn' (Set.finite_Ico 1 7) ⟨1, by simp⟩ (by measurability)

example : IsProbabilityMeasure (HasUniform.uniform (m := Measure) (1 : ℕ) 7) :=
  isProbabilityMeasure_uniformOn' (Set.finite_Ico 1 7) ⟨1, by simp⟩ (by measurability)

run_cmd logPolymorphic (die (m := SamplerIO) (N := ℤ))

run_cmd logPolymorphic (die (m := SamplerIO) (N := ℕ))

def successes [HasBinomial m R] (p : R) : m ℕ := rdo
  let k ← HasBinomial.binomial (m := m) 10 p
  return k

example : IsProbabilityMeasure (HasBinomial.binomial (m := Measure) 10 (1 / 2 : ℝ)) :=
  isProbabilityMeasure_binomial

run_cmd logPolymorphic (successes (m := SamplerIO) (0.5 : Float))

end Test.Polymorphic

end
