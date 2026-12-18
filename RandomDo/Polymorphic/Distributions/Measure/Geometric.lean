/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.Distributions.Geometric
public import RandomDo.WP.Measure.WP

/-!
# The geometric distribution on `Measure`

This file gives the instance of `HasGeometric` on `Measure`. For a probability `p ∈ (0, 1]`, it is
`ProbabilityTheory.geometricMeasure`, the distribution of the number of failures before the first
success. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

/-- The probability `0` is invalid, although `geometricMeasure 0` is `dirac 0`, as no trial ever
succeeds. -/
noncomputable instance : HasGeometric Measure ℝ where
  geometric p :=
    if hp : p ∈ Set.Ioc 0 1 then geometricMeasure ⟨p, Set.Ioc_subset_Icc_self hp⟩ else 0

instance (p : ℝ) : IsZeroOrProbabilityMeasure (HasGeometric.geometric p : Measure ℕ) := by
  simp only [HasGeometric.geometric]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.geometric_measure {p : γ → ℝ} (hp : Measurable p) :
    Measurable fun c ↦ (HasGeometric.geometric (p c) : Measure ℕ) := by
  dsimp [HasGeometric.geometric]
  measurability

@[simp] lemma HasGeometric.geometric_measure_undef {p : ℝ} (hp : p ∉ Set.Ioc 0 1) :
    (HasGeometric.geometric p : Measure ℕ) = 0 :=
  dite_eq_right hp

@[simp] lemma HasGeometric.geometric_measure_def {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    HasGeometric.geometric p = geometricMeasure ⟨p, Set.Ioc_subset_Icc_self hp⟩ :=
  dite_eq_left hp

theorem HasGeometric.prob_spec {p : ℝ} (hp : p ∈ Set.Ioc 0 1) :
    ⦃ exactly 1 ⦄ (HasGeometric.geometric p : Measure ℕ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [geometric_measure_def hp]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasGeometric.prob_spec

@[spec] lemma HasGeometric.geometric_measure_def_coe (p : Set.Ioc (0 : ℝ) 1) :
    HasGeometric.geometric (p : ℝ) = geometricMeasure ⟨p, Set.Ioc_subset_Icc_self p.property⟩ :=
  geometric_measure_def p.property
