/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability

/-!
# Measurability of a conditioned measure in its conditioning set

Conditioning an s-finite measure on the sections of a measurable set of a product gives a
measurable family of measures. In particular, conditioning on `[a, b)` is measurable in `(a, b)`.
-/

@[expose] public section

open MeasureTheory Set

namespace ProbabilityTheory

variable {γ Ω : Type*} [MeasurableSpace γ] [MeasurableSpace Ω]

lemma measurable_cond_prodMk_left (μ : Measure Ω) [SFinite μ] {S : Set (γ × Ω)}
    (hS : MeasurableSet S) : Measurable fun c ↦ μ[|Prod.mk c ⁻¹' S] := by
  refine Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_
  simp_rw [cond_apply (measurable_prodMk_left hS)]
  exact (measurable_measure_prodMk_left hS).inv.mul
    (measurable_measure_prodMk_left (hS.inter (measurable_snd ht)))

lemma measurable_cond_Ico [LinearOrder Ω] [TopologicalSpace Ω] [OrderClosedTopology Ω]
    [SecondCountableTopology Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] :
    Measurable fun p : Ω × Ω ↦ μ[|Ico p.1 p.2] :=
  measurable_cond_prodMk_left μ (S := {q : (Ω × Ω) × Ω | q.1.1 ≤ q.2 ∧ q.2 < q.1.2})
    ((measurableSet_le (by fun_prop) (by fun_prop)).inter
      (measurableSet_lt (by fun_prop) (by fun_prop)))

end ProbabilityTheory
