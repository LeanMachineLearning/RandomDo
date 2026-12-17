/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Cauchy

/-!
# Measurability of the Cauchy distribution

The Cauchy distribution is a measurable function of its location and scale.
-/

@[expose] public section

open MeasureTheory

open scoped NNReal

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_cauchyMeasure : Measurable cauchyMeasure.uncurry :=
  Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) (by fun_prop) <|
    measurable_withDensity (f := fun p : ℝ × ℝ≥0 ↦ cauchyPDF p.1 p.2) <| by
      unfold cauchyPDF cauchyPDFReal
      fun_prop

end ProbabilityTheory
