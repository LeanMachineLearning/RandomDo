/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.Distributions.Pareto
public import RandomDo.WP.Measure.WP

/-!
# The Pareto distribution on `Measure`

This file gives the instance of `HasPareto` on `Measure`. For a positive scale and a positive shape,
it is `ProbabilityTheory.paretoMeasure`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasPareto Measure ℝ ℝ where
  pareto t r := if 0 < t ∧ 0 < r then paretoMeasure t r else 0

@[simp] lemma HasPareto.pareto_measure_def {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    HasPareto.pareto t r = paretoMeasure t r :=
  ite_eq_left ⟨ht, hr⟩

@[simp] lemma HasPareto.pareto_measure_undef_left {t : ℝ} (r : ℝ) (ht : t ≤ 0) :
    (HasPareto.pareto t r : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ ht.not_gt h.1

@[simp] lemma HasPareto.pareto_measure_undef_right (t : ℝ) {r : ℝ} (hr : r ≤ 0) :
    (HasPareto.pareto t r : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ hr.not_gt h.2

instance (t r : ℝ) : IsZeroOrProbabilityMeasure (HasPareto.pareto t r : Measure ℝ) := by
  simp only [HasPareto.pareto]
  split_ifs with h
  · have := isProbabilityMeasure_paretoMeasure h.1 h.2
    infer_instance
  · infer_instance

theorem HasPareto.prob_spec {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    ⦃ exactly 1 ⦄ (HasPareto.pareto t r : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [pareto_measure_def ht hr]
  exact isProbabilityMeasure_paretoMeasure ht hr

scoped[RDo.Prob] attribute [spec default + 100] HasPareto.prob_spec

@[fun_prop]
lemma Measurable.pareto_measure {t r : γ → ℝ} (ht : Measurable t) (hr : Measurable r) :
    Measurable fun c ↦ (HasPareto.pareto (t c) (r c) : Measure ℝ) :=
  Measurable.ite (by measurability) (by fun_prop) measurable_const
