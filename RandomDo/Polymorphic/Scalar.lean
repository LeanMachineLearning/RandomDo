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
# Scalars of polymorphic programs

The typeclasses of this file give the operations that polymorphic `rdo` programs use on numbers,
namely the arithmetic, the numerals and the functions `exp`, `log` and `sqrt`. They have instances
on `ℝ`, to compute the distribution of a program, and on `Float`, to run it. None of these classes
has axioms, so that both types are instances.

## Main definitions

* `ScalarArith`: a measurable space with `+`, `-`, `*`, `/`, negation and numerals.
* `HasExp`, `HasLog`, `HasSqrt`: a type with an exponential, a logarithm or a square root function.
* `Scalar`: `ScalarArith` with the functions `exp`, `log` and `sqrt`.
-/

@[expose] public section

/-- A natural number as a `Float`, which core does not provide as a `NatCast` instance. -/
instance instNatCastFloat : NatCast Float := ⟨Nat.toFloat⟩

/-- `ScalarArith R` equips `R` with a measurable space structure, `+`, `-`, `*`, `/`, negation and
numerals, without any of their axioms. -/
class ScalarArith (R : Type*) extends MeasurableSpace R, Add R, Sub R, Mul R, Div R, Neg R, Zero R,
    One R, NatCast R, OfScientific R

noncomputable instance : ScalarArith NNReal where
  -- `NNReal` has no negation, so `-x` is `0 - x`, that is `0` by truncated subtraction.
  neg x := 0 - x

/-- A type with an exponential function. -/
class HasExp (R : Type*) where
  /-- The exponential function. -/
  exp : R → R

export HasExp (exp)

noncomputable instance : HasExp ℝ := ⟨Real.exp⟩

@[fun_prop]
lemma HasExp.measurable_exp_real : Measurable (exp : ℝ → ℝ) := by
  simp only [exp]
  fun_prop

noncomputable instance : HasExp NNReal := ⟨fun x => (Real.exp x.val).toNNReal⟩

@[fun_prop]
lemma HasExp.measurable_exp_nnreal : Measurable (exp : NNReal → NNReal) := by
  simp only [exp]
  fun_prop

instance : HasExp Float := ⟨Float.exp⟩

/-- A type with a logarithm function. -/
class HasLog (R : Type*) where
  /-- The logarithm function. -/
  log : R → R

export HasLog (log)

noncomputable instance : HasLog ℝ := ⟨Real.log⟩

@[fun_prop]
lemma HasLog.measurable_log_real : Measurable (log : ℝ → ℝ) := by
  simp only [log]
  fun_prop

noncomputable instance : HasLog NNReal := ⟨fun x => (Real.log x.val).toNNReal⟩

@[fun_prop]
lemma HasLog.measurable_log_nnreal : Measurable (log : NNReal → NNReal) := by
  simp only [log]
  fun_prop

instance : HasLog Float := ⟨Float.log⟩

/-- A type with a square root function. -/
class HasSqrt (R : Type*) where
  /-- The square root function. -/
  sqrt : R → R

export HasSqrt (sqrt)

noncomputable instance : HasSqrt ℝ := ⟨Real.sqrt⟩

@[fun_prop]
lemma HasSqrt.measurable_sqrt_real : Measurable (sqrt : ℝ → ℝ) := by
  simp only [sqrt]
  fun_prop

noncomputable instance : HasSqrt NNReal := ⟨fun x => (Real.sqrt x.val).toNNReal⟩

@[fun_prop]
lemma HasSqrt.measurable_sqrt_nnreal : Measurable (sqrt : NNReal → NNReal) := by
  simp only [sqrt]
  fun_prop

instance : HasSqrt Float := ⟨Float.sqrt⟩

/-- `Scalar R` is `ScalarArith R` with the functions `exp`, `log` and `sqrt`. -/
class Scalar (R : Type*) extends ScalarArith R, HasExp R, HasLog R, HasSqrt R

noncomputable instance : Scalar ℝ where

noncomputable instance : Scalar NNReal where

instance : Scalar Float where
