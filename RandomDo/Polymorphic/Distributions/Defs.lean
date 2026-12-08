/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Distributions of polymorphic programs

Each typeclass of this file lets a measurable space monad `m` draw from a known distribution: a
function maps its parameters to a draw in `m`. On `Measure`, these are the distributions of
Mathlib, and on `VariatesIO` the samplers of Variates.

These functions are not exported to the root namespace, so that they do not clash with the
Bernoulli numbers, `ProbabilityTheory.binomial` or the samplers of Variates. `open Distributions`
gives their short names.

## Main definitions

* `HasGaussian`, `HasExponential`, `HasUniform`, `HasUniformInterval`, `HasBernoulli`,
  `HasBinomial`: one distribution each.
* `HasDistributions`: all of them but `HasUniform`.

## Implementation notes

`HasBernoulli`, `HasBinomial` and `HasDistributions` take a monad on `Type`, as their samples are
in `Bool` or `ℕ`. An instance from the parent classes to `HasDistributions` would make instance
search loop, so each monad declares it with an empty `where`.
-/

@[expose] public section

universe u v

variable (m : (α : Type u) → [MeasurableSpace α] → Type v)

/-- A monad that draws from a Gaussian distribution. -/
class HasGaussian (α β : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw from the Gaussian distribution of mean `μ` and variance `v`. -/
  gaussian (μ : α) (v : β) : m R

/-- A monad that draws from an exponential distribution. -/
class HasExponential (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw from the exponential distribution of rate `r`, that is of mean `1 / r`. -/
  exponential (r : α) : m R

/-- A monad that draws from a uniform distribution on a set. -/
class HasUniform (R : Type u) [MeasurableSpace R] where
  /-- Draw uniformly in `s`. -/
  uniform (s : Set R) : m R

/-- A monad that draws from a uniform distribution on an interval. -/
class HasUniformInterval (R : Type u) [MeasurableSpace R] where
  /-- Draw uniformly in `[a, b)`. -/
  uniformInterval (a b : R) : m R

/-- A monad that draws from a Bernoulli distribution. -/
class HasBernoulli (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw `true` with probability `p`, and `false` otherwise. -/
  bernoulli (p : P) : m Bool

/-- A monad that draws from a binomial distribution. -/
class HasBinomial (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw the number of successes in `n` independent trials of probability `p`. -/
  binomial (n : ℕ) (p : P) : m ℕ

/-- A monad with all the classes of this file but `HasUniform`, which a sampler cannot provide on
an arbitrary set. The parameters are in `R`, except the variance, in `V`, and the
number of trials, in `ℕ`. -/
class HasDistributions (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type)
    (V : outParam Type) [MeasurableSpace R] extends HasGaussian m R V R, HasExponential m R R,
    HasUniformInterval m R, HasBernoulli m R, HasBinomial m R

namespace Distributions

export HasGaussian (gaussian)
export HasExponential (exponential)
export HasUniform (uniform)
export HasUniformInterval (uniformInterval)
export HasBernoulli (bernoulli)
export HasBinomial (binomial)

end Distributions
