/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.Distributions.Gamma
public import RandomDo.WP.Measure.WP

/-!
# The gamma distribution on `Measure`

This file gives the instance of `HasGamma` on `Measure`. For a positive shape and a positive rate,
it is `ProbabilityTheory.gammaMeasure`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasGamma Measure ℝ ℝ where
  gamma a r := if 0 < a ∧ 0 < r then gammaMeasure a r else 0

@[simp] lemma HasGamma.gamma_measure_def {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasGamma.gamma a r = gammaMeasure a r :=
  ite_eq_left ⟨ha, hr⟩

@[simp] lemma HasGamma.gamma_measure_undef_left {a : ℝ} (r : ℝ) (ha : a ≤ 0) :
    (HasGamma.gamma a r : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ ha.not_gt h.1

@[simp] lemma HasGamma.gamma_measure_undef_right (a : ℝ) {r : ℝ} (hr : r ≤ 0) :
    (HasGamma.gamma a r : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ hr.not_gt h.2

instance (a r : ℝ) : IsZeroOrProbabilityMeasure (HasGamma.gamma a r : Measure ℝ) := by
  simp only [HasGamma.gamma]
  split_ifs with h
  · have := isProbabilityMeasure_gammaMeasure h.1 h.2
    infer_instance
  · infer_instance

theorem HasGamma.prob_spec {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ⦃ exactly 1 ⦄ (HasGamma.gamma a r : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [gamma_measure_def ha hr]
  exact isProbabilityMeasure_gammaMeasure ha hr

scoped[RDo.Prob] attribute [spec default + 100] HasGamma.prob_spec

@[fun_prop]
lemma Measurable.gamma_measure {a r : γ → ℝ} (ha : Measurable a) (hr : Measurable r) :
    Measurable fun c ↦ (HasGamma.gamma (a c) (r c) : Measure ℝ) :=
  Measurable.ite (by measurability) (by fun_prop) measurable_const
