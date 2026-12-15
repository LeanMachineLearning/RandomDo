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

/-!
# Distributions on `Measure`

For valid parameters the distributions in `RandomDo.Polymorphic.Distributions.Defs` agree with
their counterparts in Mathlib. An invalid draw returns the zero measure. In a program this
removes the mass of precisely the executions that reach the invalid draw.

* `bernoulli` and `binomial` require a probability in `[0, 1]`.
* `gaussian` takes a real mean and a real variance. A variance of zero gives a point mass
  at the mean. A negative variance gives the zero measure.
* `exponential` requires a positive rate.
* `uniform` conditions volume on the given set, or counting measure on a countable type.
  The set must have positive finite measure. `uniformInterval a b` uses `[a, b)`, which
  is empty when `b ≤ a`.

The `@[fun_prop]` lemmas prove measurability in the parameters, including the endpoints of
`uniformInterval`. We do not consider measurability in the set argument of `uniform`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

open scoped NNReal

variable {γ : Type*} [MeasurableSpace γ]

section Bernoulli

noncomputable instance : HasBernoulli Measure ℝ where
  bernoulli p := if hp : p ∈ unitInterval then bernoulliMeasure true false ⟨p, hp⟩ else 0

lemma HasBernoulli.bernoulli_apply_univ (p : ℝ) :
    (HasBernoulli.bernoulli p : Measure Bool) Set.univ = if p ∈ unitInterval then 1 else 0 := by
  by_cases hp : p ∈ unitInterval <;> simp [HasBernoulli.bernoulli, hp]

instance (p : ℝ) : IsZeroOrProbabilityMeasure (HasBernoulli.bernoulli p : Measure Bool) := by
  simp only [HasBernoulli.bernoulli]
  split <;> infer_instance

-- Simplify before `simp` rewrites `Set.univ : Set Bool` to `{false, true}`.
@[simp↓, vcgen_simp] lemma HasBernoulli.bernoulli_apply_univ_eq_one (p : ℝ) :
    (HasBernoulli.bernoulli p : Measure Bool) Set.univ = 1 ↔ p ∈ unitInterval := by
  simp [↓bernoulli_apply_univ]

lemma HasBernoulli.isProbabilityMeasure {p : ℝ} (hp : p ∈ unitInterval) :
    IsProbabilityMeasure (HasBernoulli.bernoulli p : Measure Bool) :=
  ⟨(bernoulli_apply_univ_eq_one _).2 hp⟩

@[fun_prop]
lemma Measurable.bernoulli {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasBernoulli.bernoulli (p c) : Measure Bool) :=
  (Measurable.dite (s := unitInterval) (f := ProbabilityTheory.bernoulliMeasure true false)
    (g := fun _ ↦ 0) (by fun_prop) measurable_const measurableSet_Icc).comp hp

@[simp] lemma HasBernoulli.bernoulli_of_notMem {p : ℝ} (hp : p ∉ unitInterval) :
    (HasBernoulli.bernoulli p : Measure Bool) = 0 :=
  dite_eq_right hp

@[simp] lemma HasBernoulli.bernoulli_of_mem {p : ℝ} (hp : p ∈ unitInterval) :
    HasBernoulli.bernoulli p = bernoulliMeasure true false ⟨p, hp⟩ :=
  dite_eq_left hp

@[spec] lemma HasBernoulli.bernoulli_measure (p : unitInterval) :
    HasBernoulli.bernoulli (p : ℝ) = bernoulliMeasure true false p :=
  bernoulli_of_mem p.property

end Bernoulli

section Binomial

noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := if hp : p ∈ unitInterval then ProbabilityTheory.binomial n ⟨p, hp⟩ else 0

lemma HasBinomial.binomial_apply_univ (n : ℕ) (p : ℝ) :
    (HasBinomial.binomial n p : Measure ℕ) Set.univ = if p ∈ unitInterval then 1 else 0 := by
  by_cases hp : p ∈ unitInterval <;> simp [HasBinomial.binomial, hp]

instance (n : ℕ) (p : ℝ) : IsZeroOrProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) := by
  simp only [HasBinomial.binomial]
  split <;> infer_instance

@[simp, vcgen_simp] lemma HasBinomial.binomial_apply_univ_eq_one (n : ℕ) (p : ℝ) :
    (HasBinomial.binomial n p : Measure ℕ) Set.univ = 1 ↔ p ∈ unitInterval := by
  simp [binomial_apply_univ]

lemma HasBinomial.isProbabilityMeasure {n : ℕ} {p : ℝ} (hp : p ∈ unitInterval) :
    IsProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) :=
  ⟨(binomial_apply_univ_eq_one _ _).2 hp⟩

@[fun_prop]
lemma Measurable.binomial {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (HasBinomial.binomial (n c) (p c) : Measure ℕ) := by
  suffices Measurable fun t : ℕ × ℝ ↦ (HasBinomial.binomial t.1 t.2 : Measure ℕ) from
    this.comp (hn.prodMk hp)
  refine measurable_from_prod_countable_right fun k ↦ ?_
  exact Measurable.dite (s := unitInterval) (f := ProbabilityTheory.binomial k)
    (g := fun _ ↦ 0) (by fun_prop) measurable_const measurableSet_Icc

@[simp] lemma HasBinomial.binomial_of_notMem (n : ℕ) {p : ℝ} (hp : p ∉ unitInterval) :
    (HasBinomial.binomial n p : Measure ℕ) = 0 :=
  dite_eq_right hp

@[simp] lemma HasBinomial.binomial_of_mem (n : ℕ) {p : ℝ} (hp : p ∈ unitInterval) :
    HasBinomial.binomial n p = ProbabilityTheory.binomial n ⟨p, hp⟩ :=
  dite_eq_left hp

@[spec] lemma HasBinomial.binomial_measure (n : ℕ) (p : unitInterval) :
    HasBinomial.binomial n (p : ℝ) = ProbabilityTheory.binomial n p :=
  binomial_of_mem n p.property

end Binomial

section Gaussian

noncomputable instance : HasGaussian Measure ℝ ℝ ℝ where
  gaussian μ v := if 0 ≤ v then gaussianReal μ v.toNNReal else 0

lemma HasGaussian.gaussian_apply_univ (μ v : ℝ) :
    (HasGaussian.gaussian μ v : Measure ℝ) Set.univ = if 0 ≤ v then 1 else 0 := by
  by_cases hv : 0 ≤ v <;> simp [HasGaussian.gaussian, hv]

instance (μ v : ℝ) : IsZeroOrProbabilityMeasure (HasGaussian.gaussian μ v : Measure ℝ) := by
  simp only [HasGaussian.gaussian]
  split <;> infer_instance

@[simp, vcgen_simp] lemma HasGaussian.gaussian_apply_univ_eq_one (μ v : ℝ) :
    (HasGaussian.gaussian μ v : Measure ℝ) Set.univ = 1 ↔ 0 ≤ v := by
  simp [gaussian_apply_univ]

lemma HasGaussian.isProbabilityMeasure {μ v : ℝ} (hv : 0 ≤ v) :
    IsProbabilityMeasure (HasGaussian.gaussian μ v : Measure ℝ) :=
  ⟨(gaussian_apply_univ_eq_one _ _).2 hv⟩

@[fun_prop]
lemma Measurable.gaussian {μ v : γ → ℝ} (hμ : Measurable μ) (hv : Measurable v) :
    Measurable fun c ↦ (HasGaussian.gaussian (μ c) (v c) : Measure ℝ) :=
  Measurable.ite (measurableSet_le measurable_const hv)
    (measurable_gaussianReal.comp (hμ.prodMk hv.real_toNNReal)) measurable_const

@[simp] lemma HasGaussian.gaussian_of_neg (μ : ℝ) {v : ℝ} (hv : v < 0) :
    (HasGaussian.gaussian μ v : Measure ℝ) = 0 :=
  ite_eq_right hv.not_ge

@[simp] lemma HasGaussian.gaussian_of_nonneg (μ : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    HasGaussian.gaussian μ v = gaussianReal μ v.toNNReal :=
  ite_eq_left hv

@[spec] lemma HasGaussian.gaussian_measure (μ : ℝ) (v : ℝ≥0) :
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

noncomputable instance : HasDistributions Measure ℝ where
