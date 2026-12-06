/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Measurability of the Bernoulli distribution in its parameters

A Bernoulli distribution whose two outcomes and probability depend measurably on a parameter is a
measurable family of measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

variable {γ α : Type*} [MeasurableSpace γ] [MeasurableSpace α]

@[fun_prop]
lemma Measurable.bernoulliMeasure {x y : γ → α} {p : γ → unitInterval} (hx : Measurable x)
    (hy : Measurable y) (hp : Measurable p) :
    Measurable fun c ↦ bernoulliMeasure (x c) (y c) (p c) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [bernoulliMeasure_def, add_apply, smul_apply, Measure.dirac_apply' _ hs,
    ENNReal.smul_def, smul_eq_mul]
  fun_prop
