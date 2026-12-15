/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.UniformOn
public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.ConditionalProbability
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.Distributions.Binomial
public import RandomDo.Utils.Probability.Distributions.Exponential

/-!
# Distribution instances on `Measure`

This file gives the distribution instances for `Measure`. For valid parameters the distributions
are defined to be their Mathlib counterparts. For invalid parameters they are defined to be the
zero measure.

-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

variable {γ : Type*} [MeasurableSpace γ]

section Bernoulli

noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := if hp : p ∈ unitInterval then bernoulliMeasure true false ⟨p, hp⟩ else 0

instance (p : ℝ) : IsZeroOrProbabilityMeasure (HasBernoulli.bernoulli p : Measure Bool) := by
  simp only [HasBernoulli.bernoulli]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.bernoulli_measure {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasBernoulli.bernoulli (p c) : Measure Bool) := by
  dsimp [HasBernoulli.bernoulli]
  measurability

@[simp] lemma HasBernoulli.bernoulli_measure_undef {p : ℝ} (hp : p ∉ unitInterval) :
    (HasBernoulli.bernoulli p : Measure Bool) = 0 :=
  dite_eq_right hp

@[simp] lemma HasBernoulli.bernoulli_measure_def {p : ℝ} (hp : p ∈ unitInterval) :
    HasBernoulli.bernoulli p = bernoulliMeasure true false ⟨p, hp⟩ :=
  dite_eq_left hp

lemma HasBernoulli.isProbabilityMeasure {p : ℝ} (hp : p ∈ unitInterval) :
    IsProbabilityMeasure (HasBernoulli.bernoulli p : Measure Bool) := by
  rw [bernoulli_measure_def hp]
  infer_instance

@[spec] lemma HasBernoulli.bernoulli_measure_def_coe (p : unitInterval) :
    HasBernoulli.bernoulli (p : ℝ) = bernoulliMeasure true false p :=
  bernoulli_measure_def p.property

end Bernoulli

section Binomial

noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := if hp : p ∈ unitInterval then ProbabilityTheory.binomial n ⟨p, hp⟩ else 0

instance (n : ℕ) (p : ℝ) : IsZeroOrProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) := by
  simp only [HasBinomial.binomial]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.binomial_measure {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (HasBinomial.binomial (n c) (p c) : Measure ℕ) := by
  dsimp [HasBinomial.binomial]
  measurability

@[simp] lemma HasBinomial.binomial_measure_undef (n : ℕ) {p : ℝ} (hp : p ∉ unitInterval) :
    (HasBinomial.binomial n p : Measure ℕ) = 0 :=
  dite_eq_right hp

@[simp] lemma HasBinomial.binomial_measure_def (n : ℕ) {p : ℝ} (hp : p ∈ unitInterval) :
    HasBinomial.binomial n p = ProbabilityTheory.binomial n ⟨p, hp⟩ :=
  dite_eq_left hp

lemma HasBinomial.isProbabilityMeasure {n : ℕ} {p : ℝ} (hp : p ∈ unitInterval) :
    IsProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) := by
  rw [binomial_measure_def n hp]
  infer_instance

@[spec] lemma HasBinomial.binomial_measure_def_coe (n : ℕ) (p : unitInterval) :
    HasBinomial.binomial n (p : ℝ) = ProbabilityTheory.binomial n p :=
  binomial_measure_def n p.property

end Binomial

section Gaussian

noncomputable instance : HasGaussian Measure ℝ ℝ ℝ where
  gaussian μ v := if 0 ≤ v then gaussianReal μ v.toNNReal else 0

instance (μ v : ℝ) : IsZeroOrProbabilityMeasure (HasGaussian.gaussian μ v : Measure ℝ) := by
  simp only [HasGaussian.gaussian]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.gaussian_measure {μ v : γ → ℝ} (hμ : Measurable μ) (hv : Measurable v) :
    Measurable fun c ↦ (HasGaussian.gaussian (μ c) (v c) : Measure ℝ) := by
  dsimp [HasGaussian.gaussian]
  measurability

@[simp] lemma HasGaussian.gaussian_measure_undef (μ : ℝ) {v : ℝ} (hv : v < 0) :
    (HasGaussian.gaussian μ v : Measure ℝ) = 0 :=
  ite_eq_right hv.not_ge

@[simp] lemma HasGaussian.gaussian_measure_def (μ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasGaussian.gaussian μ v = gaussianReal μ v.toNNReal :=
  ite_eq_left hv

lemma HasGaussian.isProbabilityMeasure {μ v : ℝ} (hv : 0 ≤ v) :
    IsProbabilityMeasure (HasGaussian.gaussian μ v : Measure ℝ) := by
  rw [gaussian_measure_def μ hv]
  infer_instance

@[spec] lemma HasGaussian.gaussian_measure_def_coe (μ : ℝ) (v : ℝ≥0) :
    HasGaussian.gaussian μ (v : ℝ) = gaussianReal μ v := by
  simp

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
lemma Measurable.exponential_measure {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasExponential.exponential (r c) : Measure ℝ) :=
  measurable_expMeasure.comp hr

@[simp, spec] lemma HasExponential.exponential_measure_def (r : ℝ) :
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

@[simp, spec] lemma HasUniform.uniform_measure_def [MeasureSpace α] (s : Set α) :
    HasUniform.uniform s = volume[|s] := rfl

@[simp, spec] lemma HasUniform.uniform_measure_def_of_countable [MeasurableSpace α] [Countable α]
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
lemma Measurable.uniformInterval_measure [MeasureSpace α] [SFinite (volume : Measure α)]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] {a b : γ → α} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) :=
  (measurable_cond_Ico volume).comp (ha.prodMk hb)

@[fun_prop]
lemma Measurable.uniformInterval_measure_of_countable [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [HasUniformInterval Measure α] {a b : γ → α} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) := by
  fun_prop

@[simp, spec] lemma HasUniformInterval.uniformInterval_measure_def [MeasurableSpace α]
    [Preorder α] [HasUniform Measure α] (a b : α) :
    (HasUniformInterval.uniformInterval a b : Measure α) = HasUniform.uniform (Set.Ico a b) := rfl

end UniformInterval

noncomputable instance : HasDistributions Measure ℝ where
