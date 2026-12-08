/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import RandomDo.Polymorphic.Scalar.Defs

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Real scalars

This file makes `ℝ` and `NNReal` instances of `Scalar`, with the functions of Mathlib, and proves
these functions measurable.

On `NNReal`, the subtraction, the negation and the logarithm are truncated at `0`. Mathlib gives
no negation to `NNReal`, so `ScalarArith NNReal` and `Scalar NNReal` are scoped: they need
`open Scalar`.
-/

@[expose] public section

noncomputable instance : HasExp ℝ := ⟨Real.exp⟩

noncomputable instance : HasExp NNReal := ⟨fun x ↦ (Real.exp x).toNNReal⟩

noncomputable instance : HasLog ℝ := ⟨Real.log⟩

noncomputable instance : HasLog NNReal := ⟨fun x ↦ (Real.log x).toNNReal⟩

noncomputable instance : HasSqrt ℝ := ⟨Real.sqrt⟩

noncomputable instance : HasSqrt NNReal := ⟨⇑NNReal.sqrt⟩

noncomputable instance : Scalar ℝ where

namespace Scalar

/-- `NNReal` has no negation, so `-x` is `0 - x`, that is `0`. -/
noncomputable scoped instance : Scalar NNReal where
  neg _ := 0

@[simp] lemma neg_nnreal (x : NNReal) : -x = 0 := rfl

end Scalar

@[simp] lemma HasExp.exp_real (x : ℝ) : HasExp.exp x = Real.exp x := rfl

@[simp] lemma HasExp.exp_nnreal (x : NNReal) : HasExp.exp x = (Real.exp x).toNNReal := rfl

@[simp] lemma HasLog.log_real (x : ℝ) : HasLog.log x = Real.log x := rfl

@[simp] lemma HasLog.log_nnreal (x : NNReal) : HasLog.log x = (Real.log x).toNNReal := rfl

@[simp] lemma HasSqrt.sqrt_real (x : ℝ) : HasSqrt.sqrt x = Real.sqrt x := rfl

@[simp] lemma HasSqrt.sqrt_nnreal (x : NNReal) : HasSqrt.sqrt x = NNReal.sqrt x := rfl

@[fun_prop]
lemma HasExp.measurable_exp_real : Measurable (HasExp.exp : ℝ → ℝ) :=
  Real.measurable_exp

@[fun_prop]
lemma HasExp.measurable_exp_nnreal : Measurable (HasExp.exp : NNReal → NNReal) :=
  show Measurable fun x : NNReal ↦ (Real.exp x).toNNReal by fun_prop

@[fun_prop]
lemma HasLog.measurable_log_real : Measurable (HasLog.log : ℝ → ℝ) :=
  Real.measurable_log

@[fun_prop]
lemma HasLog.measurable_log_nnreal : Measurable (HasLog.log : NNReal → NNReal) :=
  show Measurable fun x : NNReal ↦ (Real.log x).toNNReal by fun_prop

@[fun_prop]
lemma HasSqrt.measurable_sqrt_real : Measurable (HasSqrt.sqrt : ℝ → ℝ) :=
  Real.continuous_sqrt.measurable

@[fun_prop]
lemma HasSqrt.measurable_sqrt_nnreal : Measurable (HasSqrt.sqrt : NNReal → NNReal) :=
  NNReal.continuous_sqrt.measurable
