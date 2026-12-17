/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Distributions typeclasses for polymorphic programs

Each typeclass of this file equips a measurable space monad `m` with a way to sample from a known
distribution, that is, a function which takes the parameters of the distribution and returns an
element of `m α`, where `α` is the type of the samples. On `Measure`, these functions are the
distributions of Mathlib for valid parameters and the zero measure otherwise. On `VariatesIO`,
these functions are pseudorandom samplers for valid parameters and throw an error otherwise.

The functions in each distribution typeclass are not exported to the root namespace, so that
they do not clash with the distributions of Mathlib or the samplers of Variates. Instead, they are
exported in the namespace `Distributions` of this file.

## Main definitions

* `HasGaussian`: the Gaussian distribution of given mean and nonnegative variance.
* `HasExponential`: the exponential distribution of given positive rate.
* `HasGamma`: the gamma distribution of given positive shape and rate.
* `HasBeta`: the beta distribution of given positive parameters.
* `HasCauchy`: the Cauchy distribution of given location and nonnegative scale.
* `HasPareto`: the Pareto distribution of given positive scale and shape.
* `HasUniform`: the uniform distribution on a set.
* `HasUniformInterval`: the uniform distribution on an interval `[a, b)`.
* `HasBernoulli`: the Bernoulli distribution of given probability.
* `HasBinomial`: the binomial distribution of given number of trials and probability.
* `HasGeometric`: the geometric distribution of given positive probability, of the number of
  failures before the first success.
* `HasPoisson`: the Poisson distribution of given nonnegative rate.
* `HasDistributions`: all these distributions on a type of scalars, except `HasUniform`, so that a
  program asks for them at once.

## Implementation details

For each polymorphic parameter in the distribution typeclasses we give a recommended space
that the parameter type should model (often `ℝ`) and a recommended subset of valid parameters.
For example, `HasBernoulli.bernoulli` should take a success probability `p : R` where `R` is
recommended to be an appropriate model of the reals (like `ℝ` or `Float`), but the distribution
should only be valid when the parameter is in the range `0 ≤ p ≤ 1` (a statement whose precise
meaning depends on the type `R`). For invalid parameters the functions should have some identifiable
and consistent failure behavior that depends on the monad (for `Measure` they should return the zero
measure and for `VariatesIO` they should throw an error). The reason that we don't recommend
the type of parameters to be precisely the set that it's valid for (such as `v : ℝ≥0` for the
variance of the `Measure` interpretation of `HasGaussian.gaussian`) is that composing such inputs
and outputs in polymorphic `rdo` programs would be difficult.

To illustrate the point, consider the following example:

```lean
open MeasureTheory Distributions

def gaussianWithRandomVariance {m : (α : Type) → [MeasurableSpace α] → Type*}
    [MeasurableSpaceMonad m] {R : Type} [MeasurableSpace R] [Zero R] [One R]
    [HasUniformInterval m R] [HasGaussian m R R R] : m R := rdo
  let v ← uniformInterval (0 : R) 1
  gaussian (0 : R) v
```

If the output of `uniformInterval 0 1` were in a type modelling `ℝ` or `[0,1]`, and the variance
parameter of `gaussian` expected a type modelling `ℝ≥0`, then using the output `v` of
`uniformInterval` as the variance of `gaussian` would require a polymorphic type conversion
(possibly requiring a proof of validity) which is hard to accommodate.
-/

@[expose] public section

universe u v

variable (m : (α : Type u) → [MeasurableSpace α] → Type v)

/--
A typeclass for measurable space monads that can draw from a Bernoulli distribution.

`R` should be an appropriate "model" of the reals (`ℝ`, `Float`, etc.). The distribution
should only be valid for `0 ≤ p ≤ 1`.
-/
class HasBernoulli (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type*) where
  /-- Draw `true` with probability `p` and `false` with probability `1 - p`. -/
  bernoulli (p : R) : m Bool

/-- A typeclass for measurable space monads that can draw from a binomial distribution.

`R` should be an appropriate "model" of the reals (`ℝ`, `Float`, etc.). The distribution
should only be valid for `0 ≤ p ≤ 1`.
-/
class HasBinomial (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type*) where
  /-- Draw a sample from a binomial distribution with `n` trials and success probability
  `p ∈ [0, 1]`. -/
  binomial (n : ℕ) (p : R) : m ℕ

/-- A typeclass for measurable space monads that can draw from a Gaussian distribution.

`α`, `β` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `v ∈ [0, ∞)`. For `v = 0`, it corresponds to `dirac μ`. -/
class HasGaussian (α β : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Gaussian distribution with mean `μ` and variance `v`. -/
  gaussian (μ : α) (v : β) : m R

/-- A typeclass for measurable space monads that can draw from an exponential distribution.

`α` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `r ∈ (0, ∞)`. -/
class HasExponential (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from an exponential distribution of rate `r`. -/
  exponential (r : α) : m R

/-- A typeclass for measurable space monads that can draw from a gamma distribution.

`α` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `a ∈ (0, ∞)` and `r ∈ (0, ∞)`. -/
class HasGamma (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a gamma distribution of shape `a` and rate `r`. -/
  gamma (a r : α) : m R

/-- A typeclass for measurable space monads that can draw from a beta distribution.

`α` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `a ∈ (0, ∞)` and `b ∈ (0, ∞)`. -/
class HasBeta (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a beta distribution of parameters `a` and `b`. -/
  beta (a b : α) : m R

/-- A typeclass for measurable space monads that can draw from a Cauchy distribution.

`α` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `γ ∈ [0, ∞)`. For `γ = 0`, it corresponds to `dirac x₀`. -/
class HasCauchy (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Cauchy distribution of location `x₀` and scale `γ`. -/
  cauchy (x₀ γ : α) : m R

/-- A typeclass for measurable space monads that can draw from a Pareto distribution.

`α` and `R` should each model the reals (`ℝ`, `Float`, etc.). The distribution should only be
valid for `t ∈ (0, ∞)` and `r ∈ (0, ∞)`. -/
class HasPareto (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Pareto distribution of scale `t`, its minimum, and shape `r`. -/
  pareto (t r : α) : m R

/-- A typeclass for measurable space monads that can draw from a uniform distribution on a set.

`R` should be a type with a canonical reference measure (such as `ℝ` or `Fin n → ℝ` with Lebesgue
measure, or any countable type with counting measure). The distribution should only be valid
when `s` has positive finite measure. -/
class HasUniform (R : Type u) [outParam (MeasurableSpace R)] where
  /-- Draw a sample uniformly in `s` (with respect to the canonical reference measure on `R`). -/
  uniform (s : Set R) : m R

/-- A typeclass for measurable space monads that can draw from a uniform distribution on an
interval.

`R` should model an ordered type with a canonical reference measure. The distribution should
only be valid when `[a, b)` has positive finite measure. In particular, it should be invalid
unless `a < b`. -/
class HasUniformInterval (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample uniformly in `[a, b)`. -/
  uniformInterval (a b : R) : m R

/-- A typeclass for measurable space monads that can draw from a geometric distribution.

`R` should be an appropriate "model" of the reals (`ℝ`, `Float`, etc.). The distribution
should only be valid for `0 < p ≤ 1`.
-/
class HasGeometric (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type*) where
  /-- Draw the number of failures before the first success in independent trials of success
  probability `p ∈ (0, 1]`. -/
  geometric (p : R) : m ℕ

/-- A typeclass for measurable space monads that can draw from a Poisson distribution.

`R` should be an appropriate "model" of the reals (`ℝ`, `Float`, etc.). The distribution
should only be valid for `r ∈ [0, ∞)`. For `r = 0`, it corresponds to `dirac 0`.
-/
class HasPoisson (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type*) where
  /-- Draw a sample from a Poisson distribution of rate `r`. -/
  poisson (r : R) : m ℕ

/-- A typeclass for measurable space monads that can draw from each distribution of this file but
`HasUniform`, which a sampler cannot provide on an arbitrary set. All parameters except the
number of binomial trials are in `R`, so a draw can be used directly as a Gaussian variance. -/
class HasDistributions (m : (α : Type) → [MeasurableSpace α] → Type v) (R : Type)
    [MeasurableSpace R] extends HasGaussian m R R R, HasExponential m R R, HasGamma m R R,
    HasBeta m R R, HasCauchy m R R, HasPareto m R R, HasUniformInterval m R, HasBernoulli m R,
    HasBinomial m R, HasGeometric m R, HasPoisson m R

namespace Distributions

export HasBernoulli (bernoulli)

export HasBinomial (binomial)

export HasGaussian (gaussian)

export HasExponential (exponential)

export HasGamma (gamma)

export HasBeta (beta)

export HasCauchy (cauchy)

export HasPareto (pareto)

export HasUniform (uniform)

export HasUniformInterval (uniformInterval)

export HasGeometric (geometric)

export HasPoisson (poisson)

end Distributions
