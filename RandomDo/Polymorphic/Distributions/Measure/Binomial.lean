/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.Probability.Distributions.Binomial
public import RandomDo.WP.Measure.WP

/-!
# The binomial distribution on `Measure`

This file gives the instance of `HasBinomial` on `Measure`. For a probability `p ∈ [0, 1]`, it is
`ProbabilityTheory.binomial`. Otherwise, it is the zero measure.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds

variable {γ : Type*} [MeasurableSpace γ]

noncomputable instance : HasBinomial Measure ℝ where
  binomial n p := if hp : p ∈ unitInterval then ProbabilityTheory.binomial n ⟨p, hp⟩ else 0

instance (n : ℕ) (p : ℝ) : IsZeroOrProbabilityMeasure (HasBinomial.binomial n p : Measure ℕ) := by
  simp only [HasBinomial.binomial]
  split <;> infer_instance

@[fun_prop]
lemma Measurable.binomial_measure {n : γ → ℕ} {p : γ → ℝ} (hn : Measurable n) (hp : Measurable p) :
    Measurable fun c ↦ (HasBinomial.binomial (n c) (p c) : Measure ℕ) := by
  dsimp [HasBinomial.binomial]
  measurability

@[simp] lemma HasBinomial.binomial_measure_undef (n : ℕ) {p : ℝ} (hp : p ∉ unitInterval) :
    (HasBinomial.binomial n p : Measure ℕ) = 0 :=
  dite_eq_right hp

@[simp] lemma HasBinomial.binomial_measure_def (n : ℕ) {p : ℝ} (hp : p ∈ unitInterval) :
    HasBinomial.binomial n p = ProbabilityTheory.binomial n ⟨p, hp⟩ :=
  dite_eq_left hp

theorem HasBinomial.prob_spec {n : ℕ} {p : ℝ} (hp : p ∈ unitInterval) :
    ⦃ exactly 1 ⦄ (HasBinomial.binomial n p : Measure ℕ) ⦃ fun _ ↦ exactly 1 ⦄ := by
  refine (Measure.isProbabilityMeasure_iff_triple_one _ _).1 ?_
  rw [binomial_measure_def n hp]
  infer_instance

scoped[RDo.Prob] attribute [spec default + 100] HasBinomial.prob_spec

@[spec] lemma HasBinomial.binomial_measure_def_coe (n : ℕ) (p : unitInterval) :
    HasBinomial.binomial n (p : ℝ) = ProbabilityTheory.binomial n p :=
  binomial_measure_def n p.property
