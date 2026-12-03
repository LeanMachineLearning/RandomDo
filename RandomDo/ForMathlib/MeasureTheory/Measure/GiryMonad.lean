/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measurability of measure evaluation and countable sums

This file adds `fun_prop` rules for evaluating a measurable family of measures on a fixed
measurable set and for taking a countable sum of measures.
-/

@[expose] public section

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

-- Compositional form of mathlib's evaluation lemma, so `fun_prop` can follow the coercion
-- from a measure-valued function to its value on a measurable set.
#check Measure.measurable_coe

@[fun_prop]
theorem Measurable.measure_apply {β : Type*} [MeasurableSpace β] {μ : β → Measure α}
    (hμ : Measurable μ) {s : Set α} (hs : MeasurableSet s) :
    Measurable (fun b => μ b s) :=
  (Measure.measurable_coe hs).comp hμ

namespace MeasureTheory.Measure

-- No existing measure-valued analogue: after evaluation on a measurable set,
-- this is measurability of a scalar countable sum.
#check Measurable.tsum

@[fun_prop]
theorem measurable_sum {ι : Type*} [Countable ι] :
    Measurable (sum : (ι → Measure α) → Measure α) := by
  refine measurable_of_measurable_coe _ fun s hs => ?_
  simp only [Measure.sum_apply _ hs]
  fun_prop

end MeasureTheory.Measure
