/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Probability.Distributions.Binomial

/-!
# Measurability of the binomial distribution in its parameters

The binomial distribution is a measurable function of its number of trials and of its probability
of success.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

@[fun_prop]
lemma measurable_binomial : Measurable (Function.uncurry binomial) := by
  refine measurable_from_prod_countable_right fun n ↦ ?_
  simp only [Function.uncurry_apply_pair, binomial_eq_sum_dirac]
  fun_prop

end ProbabilityTheory
