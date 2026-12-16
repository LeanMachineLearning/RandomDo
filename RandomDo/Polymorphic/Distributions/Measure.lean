/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.ConditionalProbability
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.Distributions.Binomial
public import RandomDo.Utils.Probability.Distributions.Exponential
public import RandomDo.Utils.Probability.Distributions.Geometric
public import RandomDo.Utils.Probability.Distributions.Poisson

/-!
# Distributions on `Measure`

This file gives the distributions of `RandomDo.Polymorphic.Distributions.Defs` on `Measure`, so that
a polymorphic program read at `m := Measure` denotes the measure of its outputs. They are the
distributions of Mathlib:

* `bernoulli` is `ProbabilityTheory.bernoulliMeasure`, `binomial` is `ProbabilityTheory.binomial`
  and `geometric` is `ProbabilityTheory.geometricMeasure`, with the probability clamped to
  `[0, 1]`.
* `poisson` is `ProbabilityTheory.poissonMeasure`, with a negative rate clamped to `0`.
* `gaussian` is `ProbabilityTheory.gaussianReal`.
* `exponential` is `ProbabilityTheory.expMeasure`.
* `uniform` is `MeasureTheory.volume` conditioned on the set, or `ProbabilityTheory.uniformOn` on a
  countable type, and `uniformInterval` is `uniform` on `[a, b)`.

Each distribution is a probability measure or zero. The exponential distribution is a probability
measure for a positive rate, and the uniform distribution on a real interval `[a, b)` for `a < b`.

The `@[fun_prop]` lemmas prove measurability in the parameters, including the endpoints of
`uniformInterval`. We do not consider measurability in the set argument of `uniform`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

variable {γ : Type*} [MeasurableSpace γ]

-- For Bernoulli and binomial draws with `p : unitInterval`, simplify the projection of `↑p`
-- back to `p` in verification conditions.
attribute [vcgen_simp] Set.projIcc_val

section Bernoulli

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := bernoulliMeasure true false <| Set.projIcc 0 1 zero_le_one p

instance (p : ℝ) : IsProbabilityMeasure (HasBernoulli.bernoulli p : Measure Bool) :=
  inferInstanceAs <| IsProbabilityMeasure (bernoulliMeasure true false _)

@[fun_prop]
lemma Measurable.bernoulli {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasBernoulli.bernoulli (p c) : Measure Bool) :=
  .bernoulliMeasure measurable_const measurable_const (by fun_prop)

@[simp, spec] lemma HasBernoulli.bernoulli_measure (p : ℝ) :
    HasBernoulli.bernoulli p = bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) := rfl

end Bernoulli

section Binomial

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := ProbabilityTheory.binomial n <| Set.projIcc 0 1 zero_le_one p

instance (n : ℕ) (p : ℝ) : IsProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) :=
  inferInstanceAs <| IsProbabilityMeasure (ProbabilityTheory.binomial _ _)

@[fun_prop]
lemma Measurable.binomial {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (HasBinomial.binomial (n c) (p c) : Measure ℕ) :=
  measurable_binomial.comp (f := fun c ↦ (n c, Set.projIcc 0 1 zero_le_one (p c)))
    (hn.prodMk (by fun_prop))

@[simp, spec] lemma HasBinomial.binomial_measure (n : ℕ) (p : ℝ) :
    HasBinomial.binomial n p = ProbabilityTheory.binomial n (Set.projIcc 0 1 zero_le_one p) := rfl

end Binomial

section Geometric

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasGeometric Measure ℝ where
  geometric p := geometricMeasure <| Set.projIcc 0 1 zero_le_one p

instance (p : ℝ) : IsProbabilityMeasure (HasGeometric.geometric p : Measure ℕ) :=
  inferInstanceAs <| IsProbabilityMeasure (geometricMeasure _)

@[fun_prop]
lemma Measurable.geometric {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasGeometric.geometric (p c) : Measure ℕ) :=
  measurable_geometricMeasure.comp (by fun_prop)

@[simp, spec] lemma HasGeometric.geometric_measure (p : ℝ) :
    HasGeometric.geometric p = geometricMeasure (Set.projIcc 0 1 zero_le_one p) := rfl

end Geometric

section Poisson

/-- A negative rate is clamped to `0`. -/
noncomputable instance : HasPoisson Measure ℝ where
  poisson r := poissonMeasure r.toNNReal

instance (r : ℝ) : IsProbabilityMeasure (HasPoisson.poisson r : Measure ℕ) :=
  inferInstanceAs <| IsProbabilityMeasure (poissonMeasure _)

@[fun_prop]
lemma Measurable.poisson {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasPoisson.poisson (r c) : Measure ℕ) :=
  measurable_poissonMeasure.comp hr.real_toNNReal

@[simp, spec] lemma HasPoisson.poisson_measure (r : ℝ) :
    HasPoisson.poisson r = poissonMeasure r.toNNReal := rfl

end Poisson

section Gaussian

noncomputable instance : HasGaussian Measure ℝ ℝ≥0 ℝ where
  gaussian μ v := gaussianReal μ v

instance (μ : ℝ) (v : ℝ≥0) : IsProbabilityMeasure (HasGaussian.gaussian μ v : Measure ℝ) :=
  inferInstanceAs <| IsProbabilityMeasure (gaussianReal μ v)

@[fun_prop]
lemma Measurable.gaussian {μ : γ → ℝ} {v : γ → ℝ≥0} (hμ : Measurable μ) (hv : Measurable v) :
    Measurable fun c ↦ (HasGaussian.gaussian (μ c) (v c) : Measure ℝ) :=
  measurable_gaussianReal.comp (hμ.prodMk hv)

@[simp, spec] lemma HasGaussian.gaussian_measure (μ : ℝ) (v : ℝ≥0) :
    HasGaussian.gaussian μ v = gaussianReal μ v := rfl

end Gaussian

section Exponential

noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential r := expMeasure r

instance (r : ℝ) : IsZeroOrProbabilityMeasure (HasExponential.exponential r : Measure ℝ) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (expMeasure r)

lemma HasExponential.isProbabilityMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (HasExponential.exponential r : Measure ℝ) :=
  isProbabilityMeasure_expMeasure hr

@[fun_prop]
lemma Measurable.exponential {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasExponential.exponential (r c) : Measure ℝ) :=
  measurable_expMeasure.comp hr

@[simp, spec] lemma HasExponential.exponential_measure (r : ℝ) :
    HasExponential.exponential r = expMeasure r := rfl

end Exponential

variable {α : Type*}

section Uniform

/-- The uniform distribution on `s` is `volume` conditioned on `s`. Its priority is low so that
`uniformOn` is used on a type that is both a measure space and countable. -/
noncomputable instance (priority := low) [MeasureSpace α] : HasUniform Measure α where
  uniform s := volume[|s]

instance [MeasureSpace α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (volume[|s])

lemma HasUniform.isProbabilityMeasure [MeasureSpace α] {s : Set α} (hs₀ : volume s ≠ 0)
    (hs₁ : volume s ≠ ⊤) : IsProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  cond_isProbabilityMeasure_of_finite hs₀ hs₁

/-- On a countable type, the uniform distribution on `s` is `uniformOn s`, the counting measure
conditioned on `s`. The assumption `Countable α` only selects this instance. -/
@[nolint unusedArguments]
noncomputable instance [MeasurableSpace α] [Countable α] : HasUniform Measure α where
  uniform s := uniformOn s

instance [MeasurableSpace α] [Countable α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (Measure.count[|s])

lemma HasUniform.isProbabilityMeasure_of_countable [Countable α] [m : MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hsf : s.Finite) (hsne : s.Nonempty) :
    IsProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  isProbabilityMeasure_uniformOn hsf hsne

@[simp, spec] lemma HasUniform.uniform_measure [MeasureSpace α] (s : Set α) :
    HasUniform.uniform s = volume[|s] := rfl

@[simp, spec] lemma HasUniform.uniform_measure_of_countable [MeasurableSpace α] [Countable α]
    (s : Set α) : HasUniform.uniform s = uniformOn s := rfl

end Uniform

section UniformInterval

noncomputable instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α] :
    HasUniformInterval Measure α where
  uniformInterval a b := HasUniform.uniform (Set.Ico a b)

instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α]
    [∀ s : Set α, IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α)] (a b : α) :
    IsZeroOrProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (HasUniform.uniform (Set.Ico a b) : Measure α)

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_real {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure ℝ) :=
  HasUniform.isProbabilityMeasure (by simp [h]) (by simp)

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_of_countable [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Preorder α] [LocallyFiniteOrder α] {a b : α}
    (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure α) :=
  HasUniform.isProbabilityMeasure_of_countable (Set.finite_Ico a b) (Set.nonempty_Ico.2 h)

@[fun_prop]
lemma Measurable.uniformInterval [MeasureSpace α] [SFinite (volume : Measure α)]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] {a b : γ → α} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) :=
  (measurable_cond_Ico volume).comp (f := fun c ↦ (a c, b c)) (ha.prodMk hb)

@[fun_prop]
lemma Measurable.uniformInterval_of_countable [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [HasUniformInterval Measure α] {a b : γ → α} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) :=
  (Measurable.of_discrete
    (f := fun q : α × α ↦ (HasUniformInterval.uniformInterval q.1 q.2 : Measure α))).comp
    (f := fun c ↦ (a c, b c)) (ha.prodMk hb)

@[simp, spec] lemma HasUniformInterval.uniformInterval_measure [MeasurableSpace α]
    [Preorder α] [HasUniform Measure α] (a b : α) :
    (HasUniformInterval.uniformInterval a b : Measure α) = HasUniform.uniform (Set.Ico a b) := rfl

end UniformInterval

noncomputable instance : HasDistributions Measure ℝ ℝ≥0 where
