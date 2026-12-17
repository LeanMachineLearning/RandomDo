/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Beta
public import RandomDo.Utils.Analysis.SpecialFunctions.Gamma

/-!
# Measurability of the beta distribution

The beta distribution is a measurable function of its two parameters.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_betaMeasure : Measurable betaMeasure.uncurry :=
  measurable_withDensity (f := fun p : ℝ × ℝ ↦ betaPDF p.1 p.2) <| Measurable.ennreal_ofReal <|
    Measurable.ite (by measurability) (by unfold beta; fun_prop) measurable_const

end ProbabilityTheory
