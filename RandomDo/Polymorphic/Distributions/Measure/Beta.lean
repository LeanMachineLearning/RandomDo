/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.Distributions.Beta
public import RandomDo.WP.Measure.WP

/-!
# The beta distribution on `Measure`

This file gives the instance of `HasBeta` on `Measure`. For positive parameters, it is
`ProbabilityTheory.betaMeasure`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasBeta Measure ℝ ℝ where
  beta a b := if 0 < a ∧ 0 < b then betaMeasure a b else 0

@[simp] lemma HasBeta.beta_measure_def {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasBeta.beta a b = betaMeasure a b :=
  ite_eq_left ⟨ha, hb⟩

@[simp] lemma HasBeta.beta_measure_undef_left {a : ℝ} (b : ℝ) (ha : a ≤ 0) :
    (HasBeta.beta a b : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ ha.not_gt h.1

@[simp] lemma HasBeta.beta_measure_undef_right (a : ℝ) {b : ℝ} (hb : b ≤ 0) :
    (HasBeta.beta a b : Measure ℝ) = 0 :=
  ite_eq_right fun h ↦ hb.not_gt h.2

instance (a b : ℝ) : IsZeroOrProbabilityMeasure (HasBeta.beta a b : Measure ℝ) := by
  simp only [HasBeta.beta]
  split_ifs with h
  · have := isProbabilityMeasureBeta h.1 h.2
    infer_instance
  · infer_instance

theorem HasBeta.prob_spec {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ⦃ exactly 1 ⦄ (HasBeta.beta a b : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [beta_measure_def ha hb]
  exact isProbabilityMeasureBeta ha hb

scoped[RDo.Prob] attribute [spec default + 100] HasBeta.prob_spec

@[fun_prop]
lemma Measurable.beta_measure {a b : γ → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c ↦ (HasBeta.beta (a c) (b c) : Measure ℝ) :=
  Measurable.ite (by measurability) (by fun_prop) measurable_const
