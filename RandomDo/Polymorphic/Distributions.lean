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
public import RandomDo.Utils.Probability.ConditionalProbability
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.Distributions.Binomial
public import RandomDo.Utils.Probability.Distributions.Exponential

/-!
# Distributions of polymorphic programs

Each typeclass of this file equips a measurable space monad `m` with a way to sample from a known
distribution, that is a function which takes the parameters of the distribution and returns an
element of `m R`, where `R` is the type of the samples. On `Measure`, these functions are the
distributions of Mathlib.

## Main definitions

* `HasGaussian`: the Gaussian distribution of given mean and variance, `gaussianReal` on `Measure`.
* `HasExponential`: the exponential distribution of given mean, `expMeasure` on `Measure`.
* `HasUniform`: the uniform distribution on a set, `volume` conditioned on it on `Measure`, or
  `uniformOn` on a countable type.
* `HasUniformInterval`: the uniform distribution on an interval `[a, b)`, given by `HasUniform` on
  `Measure`.
* `HasBernoulli`: the Bernoulli distribution of given probability, `bernoulliMeasure` on
  `Measure`.
* `HasBinomial`: the binomial distribution of given number of trials and probability, `binomial`
  on `Measure`.

On `Measure`, each distribution is a probability measure or zero, and a measurable function of its
parameters. These facts let `rdo_measurable` and `rdo_subprob` go through the draws of a program.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

universe u v

variable (m : (α : Type u) → [MeasurableSpace α] → Type v)

/-- A typeclass for measurable space monads that can draw from a Gaussian distribution. -/
class HasGaussian (α β : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from a Gaussian distribution with mean `μ` and variance `v`. -/
  gaussian : α → β → m R

export HasGaussian (gaussian)

noncomputable instance : HasGaussian Measure ℝ NNReal ℝ where
  gaussian μ v := gaussianReal μ v

instance (μ : ℝ) (v : NNReal) : IsProbabilityMeasure (gaussian (m := Measure) (R := ℝ) μ v) :=
  inferInstanceAs <| IsProbabilityMeasure (gaussianReal μ v)

/-- A typeclass for monads that can draw from an exponential distribution. -/
class HasExponential (α : Type*) (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample from an exponential distribution of mean `s`. -/
  exponential : α → m R

export HasExponential (exponential)

/-- The mean `s` is the inverse of the rate of `expMeasure`. -/
noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential s := expMeasure s⁻¹

instance (s : ℝ) : IsZeroOrProbabilityMeasure (exponential (m := Measure) (R := ℝ) s) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (expMeasure s⁻¹)

/-- A typeclass for monads that can draw from a uniform distribution on a set. -/
class HasUniform (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample uniformly in `s`. -/
  uniform : Set R → m R

export HasUniform (uniform)

/-- The uniform distribution on `s` is `volume` conditioned on `s`. Its priority is low so that
`uniformOn` is used on a type that is both a measure space and countable. -/
noncomputable instance (priority := low) {α : Type*} [MeasureSpace α] :
    HasUniform Measure α where
  uniform s := volume[|s]

instance {α : Type*} [MeasureSpace α] (s : Set α) :
    IsZeroOrProbabilityMeasure (uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (volume[|s])

/-- On a countable type, the uniform distribution on `s` is `uniformOn s`, the counting measure
conditioned on `s`. The assumption `Countable α` only selects this instance. -/
@[nolint unusedArguments]
noncomputable instance {α : Type*} [MeasurableSpace α] [Countable α] :
    HasUniform Measure α where
  uniform s := uniformOn s

instance {α : Type*} [MeasurableSpace α] [Countable α] (s : Set α) :
    IsZeroOrProbabilityMeasure (uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (Measure.count[|s])

/-- A typeclass for monads that can draw from a uniform distribution on an interval. -/
class HasUniformInterval (R : Type u) [MeasurableSpace R] where
  /-- Draw a sample uniformly in `[a, b)`. -/
  uniformInterval : R → R → m R

export HasUniformInterval (uniformInterval)

noncomputable instance {α : Type*} [MeasurableSpace α] [Preorder α] [HasUniform Measure α] :
    HasUniformInterval Measure α where
  uniformInterval a b := HasUniform.uniform (Set.Ico a b)

instance {α : Type*} [MeasurableSpace α] [Preorder α] [HasUniform Measure α]
    [∀ s : Set α, IsZeroOrProbabilityMeasure (uniform s : Measure α)] (a b : α) :
    IsZeroOrProbabilityMeasure (uniformInterval a b : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (uniform (Set.Ico a b) : Measure α)

/-- A typeclass for monads that can draw from a Bernoulli distribution. -/
class HasBernoulli (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw `true` with probability `p`, and `false` otherwise. -/
  bernoulli : P → m Bool

export HasBernoulli (bernoulli)

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := bernoulliMeasure true false <| Set.projIcc 0 1 zero_le_one p

instance (p : ℝ) : IsProbabilityMeasure (bernoulli (m := Measure) p) :=
  inferInstanceAs <| IsProbabilityMeasure (bernoulliMeasure true false _)

/-- A typeclass for monads that can draw from a binomial distribution. -/
class HasBinomial (m : (α : Type) → [MeasurableSpace α] → Type v) (P : Type*) where
  /-- Draw the number of successes in `n` independent trials of probability `p`. -/
  binomial : ℕ → P → m ℕ

export HasBinomial (binomial)

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := ProbabilityTheory.binomial n <| Set.projIcc 0 1 zero_le_one p

instance (n : ℕ) (p : ℝ) : IsProbabilityMeasure (binomial (m := Measure) n p) :=
  inferInstanceAs <| IsProbabilityMeasure (ProbabilityTheory.binomial _ _)

/-!
### Measurability in the parameters

On `Measure`, each distribution is a measurable function of its parameters. These lemmas let
`fun_prop`, hence `rdo_measurable`, go through the draws of a program. A uniform distribution on a
set that depends on the parameter is not covered: `Set R` has no measurable space structure.
-/

section Measurable

variable {γ : Type*} [MeasurableSpace γ]

@[fun_prop]
lemma Measurable.gaussian {μ : γ → ℝ} {v : γ → NNReal} (hμ : Measurable μ) (hv : Measurable v) :
    Measurable fun c ↦ (gaussian (μ c) (v c) : Measure ℝ) :=
  measurable_gaussianReal.comp (hμ.prodMk hv)

@[fun_prop]
lemma Measurable.exponential {s : γ → ℝ} (hs : Measurable s) :
    Measurable fun c ↦ (exponential (s c) : Measure ℝ) :=
  measurable_expMeasure.comp hs.inv

@[fun_prop]
lemma Measurable.uniformInterval {α : Type*} [MeasureSpace α] [SFinite (volume : Measure α)]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] {a b : γ → α} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c ↦ (uniformInterval (a c) (b c) : Measure α) :=
  (measurable_cond_Ico volume).comp (f := fun c ↦ (a c, b c)) (ha.prodMk hb)

@[fun_prop]
lemma Measurable.uniformInterval_of_countable {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [HasUniformInterval Measure α] {a b : γ → α} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) :=
  (Measurable.of_discrete
    (f := fun q : α × α ↦ (HasUniformInterval.uniformInterval q.1 q.2 : Measure α))).comp
    (f := fun c ↦ (a c, b c)) (ha.prodMk hb)

@[fun_prop]
lemma Measurable.bernoulli {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (bernoulli (p c) : Measure Bool) :=
  .bernoulliMeasure measurable_const measurable_const (by fun_prop)

@[fun_prop]
lemma Measurable.binomial {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (binomial (n c) (p c) : Measure ℕ) :=
  measurable_binomial.comp (f := fun c ↦ (n c, Set.projIcc 0 1 zero_le_one (p c)))
    (hn.prodMk (by fun_prop))

end Measurable
