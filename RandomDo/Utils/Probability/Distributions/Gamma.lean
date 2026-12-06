/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Probability.Distributions.Gamma

/-!
# Measurability of the gamma distribution in its rate

For a fixed shape, the gamma distribution is a measurable function of its rate.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_gammaMeasure (a : ℝ) : Measurable (gammaMeasure a) :=
  measurable_withDensity (f := gammaPDF a) <| Measurable.ennreal_ofReal <|
    Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop) measurable_const

end ProbabilityTheory
