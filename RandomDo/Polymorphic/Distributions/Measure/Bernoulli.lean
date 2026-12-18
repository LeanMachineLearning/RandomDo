/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.WP.Measure.WP

/-!
# The Bernoulli distribution on `Measure`

This file gives the instance of `HasBernoulli` on `Measure`. For a probability `p ∈ [0, 1]`, it is
`ProbabilityTheory.bernoulliMeasure` on `true` and `false`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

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

theorem HasBernoulli.prob_spec {p : ℝ} (hp : p ∈ unitInterval) :
    ⦃ exactly 1 ⦄ (HasBernoulli.bernoulli p : Measure Bool) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [bernoulli_measure_def hp]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasBernoulli.prob_spec

@[spec] lemma HasBernoulli.bernoulli_measure_def_coe (p : unitInterval) :
    HasBernoulli.bernoulli (p : ℝ) = bernoulliMeasure true false p :=
  bernoulli_measure_def p.property
