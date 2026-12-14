/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, Rémy Degenne
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.ConditionalProbability
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.Distributions.Binomial
public import RandomDo.Utils.Probability.Distributions.Exponential
public import RandomDo.Utils.Probability.UniformOn

/-!
# Distributions on `Measure`

This file gives the distributions of `RandomDo.Polymorphic.Distributions.Defs` on `Measure`, so that
a polymorphic program read at `m := Measure` denotes the measure of its outputs. They are the
distributions of Mathlib:

* `gaussian` is `ProbabilityTheory.gaussianReal`;
* `exponential` is `ProbabilityTheory.expMeasure`;
* `uniform` is `MeasureTheory.volume` conditioned on the set, or `ProbabilityTheory.uniformOn` on a
  countable type, and `uniformInterval` is `uniform` on `[a, b)`;
* `bernoulli` is `ProbabilityTheory.bernoulliMeasure`, and `binomial` is
  `ProbabilityTheory.binomial`, with the probability clamped to `[0, 1]`.

On `Measure`, each distribution is a probability measure or zero, and a measurable function of its
parameters. These facts let `rdo_measurable` and `rdo_subprob` go through the draws of a program.
The exponential distribution is a probability measure for a positive rate, and the uniform
distribution on `[a, b)` for `a < b`.

The lemmas `HasBernoulli.lintegral_bernoulli` and `HasUniformInterval.lintegral_uniformInterval`
compute the expectation of a function under a distribution with finitely many outcomes. They apply
to the integrals that `vcgen` leaves for the draws of a program.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

noncomputable instance : HasGaussian Measure ℝ NNReal ℝ where
  gaussian μ v := gaussianReal μ v

instance (μ : ℝ) (v : NNReal) :
    IsProbabilityMeasure (HasGaussian.gaussian (m := Measure) (R := ℝ) μ v) :=
  inferInstanceAs <| IsProbabilityMeasure (gaussianReal μ v)

noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential r := expMeasure r

instance (r : ℝ) :
    IsZeroOrProbabilityMeasure (HasExponential.exponential (m := Measure) (R := ℝ) r) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (expMeasure r)

lemma HasExponential.isProbabilityMeasure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (HasExponential.exponential (m := Measure) r : Measure ℝ) :=
  isProbabilityMeasure_expMeasure hr

variable {α : Type*}

/-- The uniform distribution on `s` is `volume` conditioned on `s`. Its priority is low so that
`uniformOn` is used on a type that is both a measure space and countable. -/
noncomputable instance (priority := low) [MeasureSpace α] : HasUniform Measure α where
  uniform s := volume[|s]

instance [MeasureSpace α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (volume[|s])

/-- On a countable type, the uniform distribution on `s` is `uniformOn s`, the counting measure
conditioned on `s`. The assumption `Countable α` only selects this instance. -/
@[nolint unusedArguments]
noncomputable instance [MeasurableSpace α] [Countable α] : HasUniform Measure α where
  uniform s := uniformOn s

instance [MeasurableSpace α] [Countable α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (Measure.count[|s])

noncomputable instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α] :
    HasUniformInterval Measure α where
  uniformInterval a b := HasUniform.uniform (Set.Ico a b)

instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α]
    [∀ s : Set α, IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α)] (a b : α) :
    IsZeroOrProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (HasUniform.uniform (Set.Ico a b) : Measure α)

lemma HasUniform.isProbabilityMeasure [MeasureSpace α] {s : Set α} (hs₀ : volume s ≠ 0)
    (hs₁ : volume s ≠ ⊤) : IsProbabilityMeasure (HasUniform.uniform (m := Measure) s) :=
  cond_isProbabilityMeasure_of_finite hs₀ hs₁

lemma HasUniform.isProbabilityMeasure_of_countable [Countable α] [m : MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hsf : s.Finite) (hsne : s.Nonempty) :
    IsProbabilityMeasure (@HasUniform.uniform Measure α m _ s) :=
  isProbabilityMeasure_uniformOn hsf hsne

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_real {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval (m := Measure) a b : Measure ℝ) :=
  HasUniform.isProbabilityMeasure (by simp [h]) (by simp)

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_of_countable [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Preorder α] [LocallyFiniteOrder α] {a b : α}
    (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval (m := Measure) a b : Measure α) :=
  HasUniform.isProbabilityMeasure_of_countable (Set.finite_Ico a b) (Set.nonempty_Ico.2 h)

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := bernoulliMeasure true false <| Set.projIcc 0 1 zero_le_one p

instance (p : ℝ) : IsProbabilityMeasure (HasBernoulli.bernoulli (m := Measure) p) :=
  inferInstanceAs <| IsProbabilityMeasure (bernoulliMeasure true false _)

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := ProbabilityTheory.binomial n <| Set.projIcc 0 1 zero_le_one p

instance (n : ℕ) (p : ℝ) : IsProbabilityMeasure (HasBinomial.binomial (m := Measure) n p) :=
  inferInstanceAs <| IsProbabilityMeasure (ProbabilityTheory.binomial _ _)

noncomputable instance : HasDistributions Measure ℝ NNReal where

@[simp] lemma HasGaussian.gaussian_measure (μ : ℝ) (v : NNReal) :
    HasGaussian.gaussian (m := Measure) μ v = gaussianReal μ v :=
  rfl

@[simp] lemma HasExponential.exponential_measure (r : ℝ) :
    HasExponential.exponential (m := Measure) r = expMeasure r :=
  rfl

@[simp] lemma HasUniform.uniform_measure [MeasureSpace α] (s : Set α) :
    HasUniform.uniform (m := Measure) s = volume[|s] :=
  rfl

@[simp] lemma HasUniform.uniform_measure_of_countable [MeasureSpace α] [Countable α]
    (s : Set α) : HasUniform.uniform (m := Measure) s = uniformOn s := rfl

@[simp] lemma HasUniformInterval.uniformInterval_measure [MeasurableSpace α]
    [Preorder α] [HasUniform Measure α] (a b : α) :
    HasUniformInterval.uniformInterval (m := Measure) a b =
      HasUniform.uniform (m := Measure) (Set.Ico a b) :=
  rfl

@[simp] lemma HasBernoulli.bernoulli_measure (p : ℝ) :
    HasBernoulli.bernoulli (m := Measure) p =
      bernoulliMeasure true false (Set.projIcc 0 1 zero_le_one p) :=
  rfl

@[simp] lemma HasBinomial.binomial_measure (n : ℕ) (p : ℝ) :
    HasBinomial.binomial (m := Measure) n p =
      ProbabilityTheory.binomial n (Set.projIcc 0 1 zero_le_one p) :=
  rfl

/-!
### Expectations
-/

section Expectation

namespace HasBernoulli

variable {p : ℝ}

lemma lintegral_bernoulli (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bernoulli p : Measure Bool) =
      ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  rw [bernoulli_measure, Set.projIcc_of_mem _ ⟨h0, h1⟩, lintegral_bernoulliMeasure]

lemma bernoulli_singleton_true (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {true} = ENNReal.ofReal p := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1, -bernoulli_measure]

lemma bernoulli_singleton_false (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1, -bernoulli_measure]

end HasBernoulli

/-- On a countable type, the expectation of `f` under the uniform distribution on `[a, b)` is the
mean of its values. If the interval is empty, the distribution is zero, and so are both sides. -/
lemma HasUniformInterval.lintegral_uniformInterval [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [Preorder α] [LocallyFiniteOrder α] (a b : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformInterval a b : Measure α) =
      (∑ x ∈ Finset.Ico a b, f x) / #(Finset.Ico a b) := by
  rw [← lintegral_uniformOn_finset, Finset.coe_Ico]
  rfl

end Expectation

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
    Measurable fun c ↦ (HasGaussian.gaussian (μ c) (v c) : Measure ℝ) :=
  measurable_gaussianReal.comp (hμ.prodMk hv)

@[fun_prop]
lemma Measurable.exponential {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasExponential.exponential (r c) : Measure ℝ) :=
  measurable_expMeasure.comp hr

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

@[fun_prop]
lemma Measurable.bernoulli {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasBernoulli.bernoulli (p c) : Measure Bool) :=
  .bernoulliMeasure measurable_const measurable_const (by fun_prop)

@[fun_prop]
lemma Measurable.binomial {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (HasBinomial.binomial (n c) (p c) : Measure ℕ) :=
  measurable_binomial.comp (f := fun c ↦ (n c, Set.projIcc 0 1 zero_le_one (p c)))
    (hn.prodMk (by fun_prop))

end Measurable
