/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.Distributions.Bernoulli

/-!
# The Bernoulli distribution on `Measure`

This file gives the instance of `HasBernoulli` on `Measure`. For a probability `p ∈ [0, 1]`, it is
`ProbabilityTheory.bernoulliMeasure` on `true` and `false`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

variable {γ : Type*} [MeasurableSpace γ]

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
