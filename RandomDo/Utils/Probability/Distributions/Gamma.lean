/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.Distributions.Gamma
public import RandomDo.Utils.Analysis.SpecialFunctions.Gamma

/-!
# Measurability of the gamma distribution

The gamma distribution is a measurable function of its shape and rate.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_gammaMeasure : Measurable gammaMeasure.uncurry :=
  measurable_withDensity (f := fun p : ℝ × ℝ ↦ gammaPDF p.1 p.2) <| Measurable.ennreal_ofReal <|
    Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop) measurable_const

end ProbabilityTheory
