/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.Distributions.Poisson
public import RandomDo.WP.Measure.WP

/-!
# The Poisson distribution on `Measure`

This file gives the instance of `HasPoisson` on `Measure`. For a rate `r ≥ 0`, it is
`ProbabilityTheory.poissonMeasure`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

open scoped NNReal

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasPoisson Measure ℝ where
  poisson r := if 0 ≤ r then poissonMeasure r.toNNReal else 0

instance (r : ℝ) : IsZeroOrProbabilityMeasure (HasPoisson.poisson r : Measure ℕ) := by
  simp only [HasPoisson.poisson]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.poisson_measure {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasPoisson.poisson (r c) : Measure ℕ) := by
  dsimp [HasPoisson.poisson]
  measurability

@[simp] lemma HasPoisson.poisson_measure_undef {r : ℝ} (hr : r < 0) :
    (HasPoisson.poisson r : Measure ℕ) = 0 :=
  ite_eq_right hr.not_ge

@[simp] lemma HasPoisson.poisson_measure_def {r : ℝ} (hr : 0 ≤ r) :
    HasPoisson.poisson r = poissonMeasure r.toNNReal :=
  ite_eq_left hr

theorem HasPoisson.prob_spec {r : ℝ} (hr : 0 ≤ r) :
    ⦃ exactly 1 ⦄ (HasPoisson.poisson r : Measure ℕ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [poisson_measure_def hr]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasPoisson.prob_spec

@[spec] lemma HasPoisson.poisson_measure_def_coe (r : ℝ≥0) :
    HasPoisson.poisson (r : ℝ) = poissonMeasure r := by
  simp
