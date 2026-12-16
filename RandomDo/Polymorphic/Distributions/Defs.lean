/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Distributions of polymorphic programs

Each typeclass of this file equips a measurable space monad `m` with a way to sample from a known
distribution, that is a function which takes the parameters of the distribution and returns an
element of `m R`, where `R` is the type of the samples. On `Measure`, these functions are the
distributions of Mathlib, given in `RandomDo.Polymorphic.Distributions.Measure`. On `VariatesIO`,
they are the samplers of Variates, given in `RandomDo.Polymorphic.Distributions.VariatesIO`.

The functions `HasGaussian.gaussian`, `HasExponential.exponential`, `HasUniform.uniform`,
`HasUniformInterval.uniformInterval`, `HasBernoulli.bernoulli`, `HasBinomial.binomial`,
`HasGeometric.geometric` and `HasPoisson.poisson` are not exported to the root namespace, so that
they do not clash with the Bernoulli numbers `bernoulli`, with `ProbabilityTheory.binomial` or with
the samplers of Variates. `open Distributions` gives their short names.

## Main definitions

* `HasGaussian`: the Gaussian distribution of given mean and variance.
* `HasExponential`: the exponential distribution of given rate.
* `HasUniform`: the uniform distribution on a set.
* `HasUniformInterval`: the uniform distribution on an interval `[a, b)`.
* `HasBernoulli`: the Bernoulli distribution of given probability.
* `HasBinomial`: the binomial distribution of given number of trials and probability.
* `HasGeometric`: the geometric distribution of given probability, of the number of failures
  before the first success.
* `HasPoisson`: the Poisson distribution of given rate.
* `HasDistributions`: all these distributions on a type of scalars, except `HasUniform`, so that a
  program asks for them at once.

## Implementation notes

`HasBernoulli`, `HasBinomial`, `HasGeometric`, `HasPoisson` and `HasDistributions` take a monad on
`Type` rather than on `Type u`, as their samples are in `Bool` or `ℕ`.

There is no instance from the seven parent classes to `HasDistributions`: with the projections to
the parent classes, it would make instance search loop. Each monad declares its instance with an
empty `where`.
-/

@[expose] public section

universe u v

variable (m : (α : Type u) → [MeasurableSpace α] → Type v)

/-- A typeclass for measurable space monads that can draw from a Gaussian distribution. -/
class HasGaussian (α β : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Gaussian distribution with mean `μ` and variance `v`. -/
  gaussian (μ : α) (v : β) : m R

/-- A typeclass for measurable space monads that can draw from an exponential distribution. -/
class HasExponential (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from an exponential distribution of rate `r`, that is of mean `1 / r`. -/
  exponential (r : α) : m R

/-- A typeclass for measurable space monads that can draw from a uniform distribution on a set. -/
class HasUniform (R : Type u) [outParam (MeasurableSpace R)] where
  /-- Draw a sample uniformly in `s`. -/
  uniform (s : Set R) : m R

/-- A typeclass for measurable space monads that can draw from a uniform distribution on an
interval. -/
class HasUniformInterval (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample uniformly in `[a, b)`. -/
  uniformInterval (a b : R) : m R

/-- A typeclass for measurable space monads that can draw from a Bernoulli distribution. -/
class HasBernoulli (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw `true` with probability `p`, and `false` otherwise. -/
  bernoulli (p : P) : m Bool

/-- A typeclass for measurable space monads that can draw from a binomial distribution. -/
class HasBinomial (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw the number of successes in `n` independent trials of probability `p`. -/
  binomial (n : ℕ) (p : P) : m ℕ

/-- A typeclass for measurable space monads that can draw from a geometric distribution. -/
class HasGeometric (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type u) where
  /-- Draw the number of failures before the first success in independent trials of
  probability `p`. -/
  geometric (p : R) : m ℕ

/-- A typeclass for measurable space monads that can draw from a Poisson distribution. -/
class HasPoisson (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type u) where
  /-- Draw a sample from a Poisson distribution of rate `r`. -/
  poisson (r : R) : m ℕ

/-- A typeclass for measurable space monads that can draw from each distribution of this file but
`HasUniform`, which a sampler cannot provide on an arbitrary set. The parameters are in `R`, except
the variance of the Gaussian distribution, in `V`, and the number of trials of the binomial
distribution. -/
class HasDistributions (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type)
    (V : outParam Type) [MeasurableSpace R] extends HasGaussian m R V R, HasExponential m R R,
    HasUniformInterval m R, HasBernoulli m R, HasBinomial m R, HasGeometric m R, HasPoisson m R

namespace Distributions

export HasGaussian (gaussian)

export HasExponential (exponential)

export HasUniform (uniform)

export HasUniformInterval (uniformInterval)

export HasBernoulli (bernoulli)

export HasBinomial (binomial)

export HasGeometric (geometric)

export HasPoisson (poisson)

end Distributions
