/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import RandomDo.Polymorphic.Numeric.Arith

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Real scalars

This file specifies the `ℝ` instances for `HasExp`, `HasLog`, `HasSqrt` and `Scalar`
using the definitions from Mathlib.
-/

@[expose] public section

noncomputable instance : HasExp ℝ := ⟨Real.exp⟩

noncomputable instance : HasLog ℝ := ⟨Real.log⟩

noncomputable instance : HasSqrt ℝ := ⟨Real.sqrt⟩

noncomputable instance : Scalar ℝ where

@[simp] lemma HasExp.exp_real (x : ℝ) : HasExp.exp x = Real.exp x := rfl

@[simp] lemma HasLog.log_real (x : ℝ) : HasLog.log x = Real.log x := rfl

@[simp] lemma HasSqrt.sqrt_real (x : ℝ) : HasSqrt.sqrt x = Real.sqrt x := rfl

@[fun_prop]
lemma HasExp.measurable_exp_real : Measurable (HasExp.exp : ℝ → ℝ) :=
  Real.measurable_exp

@[fun_prop]
lemma HasLog.measurable_log_real : Measurable (HasLog.log : ℝ → ℝ) :=
  Real.measurable_log

@[fun_prop]
lemma HasSqrt.measurable_sqrt_real : Measurable (HasSqrt.sqrt : ℝ → ℝ) :=
  Real.continuous_sqrt.measurable
