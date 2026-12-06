/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import RandomDo.Polymorphic.Scalar.Defs

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Real scalars

This file makes `ℝ` and `NNReal` instances of `Scalar`, with the functions of Mathlib, so that a
polymorphic program on them denotes a measure. Each function is measurable, so that `fun_prop` goes
through it.

On `NNReal`, each function is that of `ℝ` truncated at `0`, which only changes the subtraction, the
negation, always `0`, and the logarithm, `0` on `[0, 1]`. Mathlib gives no negation to `NNReal`, so
the instances `ScalarArith NNReal` and `Scalar NNReal` are scoped: they need `open scoped Scalar`,
or `open Scalar`.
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

/-- `NNReal` has no negation, so `-x` is `0 - x`, that is `0` by truncated subtraction. -/
noncomputable scoped instance : ScalarArith NNReal where
  neg x := 0 - x

/-- `NNReal` is a `Scalar` once `Scalar` is open, as it is a `ScalarArith` only then. -/
noncomputable scoped instance : Scalar NNReal where

@[simp] lemma neg_nnreal (x : NNReal) : -x = 0 :=
  zero_tsub x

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
