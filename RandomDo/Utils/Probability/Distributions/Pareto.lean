/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Pareto

/-!
# Measurability of the Pareto distribution

The Pareto distribution is a measurable function of its scale and shape.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_paretoMeasure : Measurable paretoMeasure.uncurry :=
  measurable_withDensity (f := fun p : ℝ × ℝ ↦ paretoPDF p.1 p.2) <| Measurable.ennreal_ofReal <|
    Measurable.ite (measurableSet_le (by fun_prop) measurable_snd) (by fun_prop) measurable_const

end ProbabilityTheory
