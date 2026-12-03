/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Numeric types of polymorphic programs

The arithmetic and the functions `exp`, `log`, `sqrt` of polymorphic `rdo` programs, instantiated
on `ℝ`, where programs denote measures, and on `Float`, where they run.
-/

@[expose] public section

/-- A natural number as a `Float`, which core does not provide as a `NatCast` instance. -/
instance instNatCastFloat : NatCast Float := ⟨Nat.toFloat⟩

/-- `Numeric R` bundles a measurable space structure on `R` with `+`, `-`, `*`, `/`, negation,
numerals and the functions `exp`, `log`, `sqrt`, but none of their axioms, so that it applies to
both `ℝ` and `Float`. -/
class Numeric (R : Type*) extends MeasurableSpace R, Add R, Sub R, Mul R, Div R, Neg R, Zero R,
    One R, NatCast R, OfScientific R where
  /-- The exponential. -/
  exp : R → R
  /-- The logarithm. -/
  log : R → R
  /-- The square root. -/
  sqrt : R → R

noncomputable instance : Numeric ℝ where
  exp := Real.exp
  log := Real.log
  sqrt := Real.sqrt

@[fun_prop]
lemma Numeric.measurable_exp_real : Measurable (Numeric.exp : ℝ → ℝ) := Real.measurable_exp

@[fun_prop]
lemma Numeric.measurable_log_real : Measurable (Numeric.log : ℝ → ℝ) := Real.measurable_log

@[fun_prop]
lemma Numeric.measurable_sqrt_real : Measurable (Numeric.sqrt : ℝ → ℝ) :=
  Real.continuous_sqrt.measurable

noncomputable instance : Numeric NNReal where
  -- `NNReal` has no negation, so `-x` is `0 - x`, that is `0` by truncated subtraction.
  neg x := 0 - x
  exp := Real.toNNReal ∘ Real.exp ∘ NNReal.toReal
  log := Real.toNNReal ∘ Real.log ∘ NNReal.toReal
  sqrt := NNReal.sqrt

@[fun_prop]
lemma Numeric.measurable_exp_nnreal : Measurable (Numeric.exp : NNReal → NNReal) := by
  simp only [exp]
  fun_prop

@[fun_prop]
lemma Numeric.measurable_log_nnreal : Measurable (Numeric.log : NNReal → NNReal) := by
  simp only [log]
  fun_prop

@[fun_prop]
lemma Numeric.measurable_sqrt_nnreal : Measurable (Numeric.sqrt : NNReal → NNReal) := by
  simp only [sqrt]
  fun_prop

instance : Numeric Float where
  exp := Float.exp
  log := Float.log
  sqrt := Float.sqrt
