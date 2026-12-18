/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.Distributions.Exponential
public import RandomDo.WP.Measure.WP

/-!
# The exponential distribution on `Measure`

This file gives the instance of `HasExponential` on `Measure`: it is
`ProbabilityTheory.expMeasure`, which is already the zero measure for a rate `r ≤ 0`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasExponential Measure ℝ ℝ where
  exponential r := expMeasure r

instance (r : ℝ) : IsZeroOrProbabilityMeasure (HasExponential.exponential r : Measure ℝ) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (expMeasure r)

theorem HasExponential.prob_spec {r : ℝ} (hr : 0 < r) :
    ⦃ exactly 1 ⦄ (HasExponential.exponential r : Measure ℝ) ⦃ fun _ ↦ exactly 1 ⦄ :=
  (Measure.isProbabilityMeasure_iff_triple_one _ _).1 (isProbabilityMeasure_expMeasure hr)

scoped[RDo.Prob] attribute [spec default + 100] HasExponential.prob_spec

@[fun_prop]
lemma Measurable.exponential_measure {r : γ → ℝ} (hr : Measurable r) :
    Measurable fun c ↦ (HasExponential.exponential (r c) : Measure ℝ) :=
  measurable_expMeasure.comp hr

@[simp, spec] lemma HasExponential.exponential_measure_def (r : ℝ) :
    HasExponential.exponential r = expMeasure r := rfl
