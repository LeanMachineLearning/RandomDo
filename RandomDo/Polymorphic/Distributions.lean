/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn

/-!
# Distributions of polymorphic programs

Each typeclass of this file equips a measurable space monad `m` with a way to sample from a known
distribution, that is a function which takes the parameters of the distribution and returns an
element of `m R`, where `R` is the type of the samples. On `Measure`, these functions are the
distributions of Mathlib.

## Main definitions

* `HasGaussian`: the Gaussian distribution of given mean and variance, `gaussianReal` on `Measure`.
* `HasExponential`: the exponential distribution of given mean, `expMeasure` on `Measure`.
* `HasUniform`: the uniform distribution on a real interval `[a, b)`, the Lebesgue measure
  conditioned on it on `Measure`.
* `HasUniformInt`: the uniform distribution on an integer interval `[a, b)`, `uniformOn` on
  `Measure`.
* `HasBernoulli`: the Bernoulli distribution of given probability, `bernoulliMeasure` on
  `Measure`.
* `HasBinomial`: the binomial distribution of given number of trials and probability, `binomial`
  on `Measure`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v

variable (m : (α : Type u) → [MeasurableSpace α] → Type v)

/-- A typeclass for measurable space monads that can draw from a Gaussian distribution. -/
class HasGaussian (α β : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Gaussian distribution with mean `μ` and variance `v`. -/
  gaussian : α → β → m R

noncomputable instance : HasGaussian Measure ℝ NNReal ℝ where
  gaussian μ v := gaussianReal μ v

/-- A typeclass for monads that can draw from an exponential distribution. -/
class HasExponential (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from an exponential distribution of mean `s`. -/
  exponential : α → m R

/-- The mean `s` is the inverse of the rate of `expMeasure`. -/
noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential s := expMeasure s⁻¹

/-- A typeclass for monads that can draw from a uniform distribution on an interval. -/
class HasUniform (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample uniformly in `[a, b)`. -/
  uniform : R → R → m R

noncomputable instance : HasUniform Measure ℝ where
  uniform a b := volume[|Set.Ico a b]

/-- A typeclass for monads that can draw from a uniform distribution on an integer interval. -/
class HasUniformInt (m : (α : Type) → [MeasurableSpace α] → Type v) where
  /-- Draw an integer uniformly in `[a, b)`. -/
  uniformInt : ℤ → ℤ → m ℤ

noncomputable instance : HasUniformInt Measure where
  uniformInt a b := uniformOn (Set.Ico a b)

/-- A typeclass for monads that can draw from a Bernoulli distribution. -/
class HasBernoulli (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw `true` with probability `p`, and `false` otherwise. -/
  bernoulli : P → m Bool

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := bernoulliMeasure true false <| Set.projIcc 0 1 zero_le_one p

/-- A typeclass for monads that can draw from a binomial distribution. -/
class HasBinomial (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw the number of successes in `n` independent trials of probability `p`. -/
  binomial : ℕ → P → m ℕ

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := ProbabilityTheory.binomial n <| Set.projIcc 0 1 zero_le_one p
