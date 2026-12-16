/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import RandomDo.Polymorphic.Distributions.Measure.Uniform

/-!
# The uniform distribution on an interval on `Measure`

This file gives the instance of `HasUniformInterval` on `Measure`: the uniform distribution on
`[a, b)` is the uniform distribution of `HasUniform` on `Set.Ico a b`. On `ℝ` and on a countable
locally finite order, it is a probability measure for `a < b`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

variable {γ : Type*} [MeasurableSpace γ] {α : Type*}

noncomputable instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α] :
    HasUniformInterval Measure α where
  uniformInterval a b := HasUniform.uniform (Set.Ico a b)

instance [MeasurableSpace α] [Preorder α] [HasUniform Measure α]
    [∀ s : Set α, IsZeroOrProbabilityMeasure (HasUniform.uniform s : Measure α)] (a b : α) :
    IsZeroOrProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure α) :=
  inferInstanceAs <| IsZeroOrProbabilityMeasure (HasUniform.uniform (Set.Ico a b) : Measure α)

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_real {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure ℝ) :=
  HasUniform.isProbabilityMeasure (by simp [h]) (by simp)

lemma HasUniformInterval.isProbabilityMeasure_uniformInterval_of_countable [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [Preorder α] [LocallyFiniteOrder α] {a b : α}
    (h : a < b) :
    IsProbabilityMeasure (HasUniformInterval.uniformInterval a b : Measure α) :=
  HasUniform.isProbabilityMeasure_of_countable (Set.finite_Ico a b) (Set.nonempty_Ico.2 h)

@[fun_prop]
lemma Measurable.uniformInterval_measure [MeasureSpace α] [SFinite (volume : Measure α)]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] {a b : γ → α} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) :=
  (measurable_cond_Ico volume).comp (ha.prodMk hb)

@[fun_prop]
lemma Measurable.uniformInterval_measure_of_countable [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [HasUniformInterval Measure α] {a b : γ → α} (ha : Measurable a)
    (hb : Measurable b) :
    Measurable fun c ↦ (HasUniformInterval.uniformInterval (a c) (b c) : Measure α) := by
  fun_prop

@[simp, spec] lemma HasUniformInterval.uniformInterval_measure_def [MeasurableSpace α]
    [Preorder α] [HasUniform Measure α] (a b : α) :
    (HasUniformInterval.uniformInterval a b : Measure α) = HasUniform.uniform (Set.Ico a b) := rfl
