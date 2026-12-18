/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.Distributions.Cauchy
public import RandomDo.WP.Measure.WP

/-!
# The Cauchy distribution on `Measure`

This file gives the instance of `HasCauchy` on `Measure`. For a scale `γ ≥ 0`, it is
`ProbabilityTheory.cauchyMeasure`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

open scoped NNReal

variable {β : Type*} [MeasurableSpace β]

noncomputable instance : HasCauchy Measure ℝ ℝ where
  cauchy x₀ γ := if 0 ≤ γ then cauchyMeasure x₀ γ.toNNReal else 0

@[simp] lemma HasCauchy.cauchy_measure_def (x₀ : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    HasCauchy.cauchy x₀ γ = cauchyMeasure x₀ γ.toNNReal :=
  ite_eq_left hγ

@[simp] lemma HasCauchy.cauchy_measure_undef (x₀ : ℝ) {γ : ℝ} (hγ : γ < 0) :
    (HasCauchy.cauchy x₀ γ : Measure ℝ) = 0 :=
  ite_eq_right hγ.not_ge

instance (x₀ γ : ℝ) : IsZeroOrProbabilityMeasure (HasCauchy.cauchy x₀ γ : Measure ℝ) := by
  simp only [HasCauchy.cauchy]
  split <;> infer_instance

theorem HasCauchy.prob_spec {x₀ γ : ℝ} (hγ : 0 ≤ γ) :
    ⦃ exactly 1 ⦄ (HasCauchy.cauchy x₀ γ : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [cauchy_measure_def x₀ hγ]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasCauchy.prob_spec

@[fun_prop]
lemma Measurable.cauchy_measure {x₀ γ : β → ℝ} (hx₀ : Measurable x₀) (hγ : Measurable γ) :
    Measurable fun c ↦ (HasCauchy.cauchy (x₀ c) (γ c) : Measure ℝ) :=
  Measurable.ite (by measurability) (by fun_prop) measurable_const

@[spec] lemma HasCauchy.cauchy_measure_def_coe (x₀ : ℝ) (γ : ℝ≥0) :
    HasCauchy.cauchy x₀ (γ : ℝ) = cauchyMeasure x₀ γ := by
  simp
