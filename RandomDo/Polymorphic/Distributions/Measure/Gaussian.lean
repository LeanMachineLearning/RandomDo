/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.WP.Measure.WP

/-!
# The Gaussian distribution on `Measure`

This file gives the instance of `HasGaussian` on `Measure`. For a variance `v ≥ 0`, it is
`ProbabilityTheory.gaussianReal`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

open scoped NNReal

variable {γ : Type*} [MeasurableSpace γ]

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

theorem HasGaussian.prob_spec {μ v : ℝ} (hv : 0 ≤ v) :
    ⦃ exactly 1 ⦄ (HasGaussian.gaussian μ v : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [gaussian_measure_def μ hv]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasGaussian.prob_spec

@[spec] lemma HasGaussian.gaussian_measure_def_coe (μ : ℝ) (v : ℝ≥0) :
    HasGaussian.gaussian μ (v : ℝ) = gaussianReal μ v := by
  simp
