/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Probability.UniformOn
public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.Probability.ConditionalProbability
public import RandomDo.WP.Measure.WP

/-!
# The uniform distribution on a set on `Measure`

This file gives the instances of `HasUniform` on `Measure`. On a measure space, the uniform
distribution on `s` is `volume` conditioned on `s`. On a countable type, it is
`ProbabilityTheory.uniformOn s`. Both are the zero measure when `s` has measure zero or infinite
measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {α : Type*}

/-- The uniform distribution on `s` is `volume` conditioned on `s`. Its priority is low so that
`uniformOn` is used on a type that is both a measure space and countable. -/
noncomputable instance (priority := low) [MeasureSpace α] : HasUniform Measure α where
  uniform s := volume[|s]

instance [MeasureSpace α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (volume[|s])

theorem HasUniform.prob_spec [MeasureSpace α] {s : Set α} (hs₀ : volume s ≠ 0)
    (hs₁ : volume s ≠ ⊤) :
    ⦃ exactly 1 ⦄ (HasUniform.uniform s : Measure α) ⦃ fun _ ↦ exactly 1 ⦄ :=
  (Measure.isProbabilityMeasure_iff_triple_one _ _).1 (cond_isProbabilityMeasure_of_finite hs₀ hs₁)

/-- On a countable type, the uniform distribution on `s` is `uniformOn s`, the counting measure
conditioned on `s`. The assumption `Countable α` only selects this instance. -/
@[nolint unusedArguments]
noncomputable instance [MeasurableSpace α] [Countable α] : HasUniform Measure α where
  uniform s := uniformOn s

instance [MeasurableSpace α] [Countable α] (s : Set α) :
    IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (Measure.count[|s])

theorem HasUniform.prob_spec_of_countable [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} (hsf : s.Finite) (hsne : s.Nonempty) :
    ⦃ exactly 1 ⦄ (HasUniform.uniform s : Measure α) ⦃ fun _ ↦ exactly 1 ⦄ :=
  (Measure.isProbabilityMeasure_iff_triple_one _ _).1 (isProbabilityMeasure_uniformOn hsf hsne)

scoped[RDo.Prob] attribute [spec default + 100] HasUniform.prob_spec
  HasUniform.prob_spec_of_countable

@[simp, spec] lemma HasUniform.uniform_measure_def [MeasureSpace α] (s : Set α) :
    HasUniform.uniform s = volume[|s] := rfl

@[simp, spec] lemma HasUniform.uniform_measure_def_of_countable [MeasurableSpace α] [Countable α]
    (s : Set α) : HasUniform.uniform s = uniformOn s := rfl
