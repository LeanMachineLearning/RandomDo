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
public import RandomDo.Polymorphic.Distributions.Defs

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
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

noncomputable instance : HasGaussian Measure ℝ NNReal ℝ where
  gaussian μ v := gaussianReal μ v

noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential r := expMeasure r

/-- The uniform distribution on `s` is `volume` conditioned on `s`. Its priority is low so that
`uniformOn` is used on a type that is both a measure space and countable. -/
noncomputable instance (priority := low) {α : Type*} [MeasureSpace α] :
    HasUniform Measure α where
  uniform s := volume[|s]

/-- On a countable type, the uniform distribution on `s` is `uniformOn s`, the counting measure
conditioned on `s`. The assumption `Countable α` only selects this instance. -/
@[nolint unusedArguments]
noncomputable instance {α : Type*} [MeasurableSpace α] [Countable α] :
    HasUniform Measure α where
  uniform s := uniformOn s

noncomputable instance {α : Type*} [MeasurableSpace α] [Preorder α] [HasUniform Measure α] :
    HasUniformInterval Measure α where
  uniformInterval a b := HasUniform.uniform (Set.Ico a b)

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := bernoulliMeasure true false <| Set.projIcc 0 1 zero_le_one p

/-- A probability outside `[0, 1]` is clamped to it. -/
noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := ProbabilityTheory.binomial n <| Set.projIcc 0 1 zero_le_one p

noncomputable instance : HasDistributions Measure ℝ NNReal where

@[simp] lemma HasGaussian.gaussian_measure (μ : ℝ) (v : NNReal) :
    HasGaussian.gaussian (m := Measure) μ v = gaussianReal μ v :=
  rfl

@[simp] lemma HasExponential.exponential_measure (r : ℝ) :
    HasExponential.exponential (m := Measure) r = expMeasure r :=
  rfl

@[simp] lemma HasUniformInterval.uniformInterval_measure {α : Type*} [MeasurableSpace α]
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
