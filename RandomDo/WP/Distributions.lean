/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import RandomDo.Polymorphic.Distributions.Measure
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.UniformOn
public import RandomDo.WP.Measure

/-!
# Expectations under the distributions of polymorphic programs

This file computes expectations under the distributions of
`RandomDo.Polymorphic.Distributions.Measure` with finitely many outcomes. They are the weakest
preexpectations of the corresponding draws.

## Main statements

* `lintegral_bernoulli`: the expectation of a function under `bernoulli p`.
* `lintegral_uniformInterval`: the expectation of a function under `uniformInterval a b`, on a
  countable type in which intervals are finite, such as `ℕ` or `ℤ`, is its mean on `[a, b)`.
* `uniformInterval_spec`: the specification of `uniformInterval a b`, which `vcgen` uses.
-/

@[expose] public section

open ProbabilityTheory Distributions Std.WP
open scoped ENNReal Finset

namespace MeasureTheory.Measure

section Bernoulli

variable {p : ℝ}

theorem lintegral_bernoulli (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : Bool → ℝ≥0∞) :
    ∫⁻ b, f b ∂(bernoulli p : Measure Bool) =
      ENNReal.ofReal p * f true + ENNReal.ofReal (1 - p) * f false := by
  rw [HasBernoulli.bernoulli_measure, Set.projIcc_of_mem _ ⟨h0, h1⟩, lintegral_bernoulliMeasure]

theorem bernoulli_singleton_true (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {true} = ENNReal.ofReal p := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1, -HasBernoulli.bernoulli_measure]

theorem bernoulli_singleton_false (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (bernoulli p : Measure Bool) {false} = ENNReal.ofReal (1 - p) := by
  simp [← lintegral_indicator_one, lintegral_bernoulli h0 h1, -HasBernoulli.bernoulli_measure]

end Bernoulli

section UniformInterval

variable {α : Type*} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [Preorder α]
  [LocallyFiniteOrder α]

/-- On a countable type, the expectation of `f` under the uniform distribution on `[a, b)` is the
mean of its values. If the interval is empty, the distribution is zero, and so are both sides. -/
theorem lintegral_uniformInterval (a b : α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(uniformInterval a b : Measure α) =
      (∑ x ∈ Finset.Ico a b, f x) / #(Finset.Ico a b) := by
  rw [← lintegral_uniformOn_finset, Finset.coe_Ico]
  rfl

/-- The specification of a uniform draw in `[a, b)`, on a countable type. -/
@[spec] theorem uniformInterval_spec (a b : α) (Q : α → ℝ≥0∞) (E : EStack⟨⟩) :
    Triple (uniformInterval a b : Measure α)
      ((∑ x ∈ Finset.Ico a b, Q x) / #(Finset.Ico a b)) Q E := by
  rw [triple_iff, lintegral_uniformInterval]

end UniformInterval

end MeasureTheory.Measure
