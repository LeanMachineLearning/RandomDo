/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Scalar.Real
public import RandomDo.Polymorphic.Vector.Pi
public import RandomDo.Utils.Analysis.Normed.Lp.MeasurableSpace

/-!
# `Lᵖ` products of reals as vectors

This file makes `WithLp p (ι → ℝ)` an instance of `Arith`, `HasExp`, `HasLog` and `HasSqrt`, and
`fun n ↦ WithLp p (Fin n → ℝ)` an instance of `VecArith` and `Vec`, and proves their functions
measurable. `EuclideanSpace ℝ ι` is `WithLp 2 (ι → ℝ)` by definition.

`+`, `-`, the negation and the measurable space are those of Mathlib, so that its lemmas apply.
Mathlib has no `*` or `/` on `WithLp`: they apply entry by entry, like `exp`, `log` and `sqrt`.
-/

@[expose] public section

open WithLp
open scoped ENNReal

variable {p : ℝ≥0∞} {ι : Type*}

noncomputable instance : Arith (WithLp p (ι → ℝ)) where
  mul x y := toLp p (ofLp x * ofLp y)
  div x y := toLp p (ofLp x / ofLp y)

noncomputable instance : VecArith (fun n ↦ WithLp p (Fin n → ℝ)) ℝ where
  ofFn _ f := toLp p f
  get x i := ofLp x i
  set x i a := toLp p (Function.update (ofLp x) i a)

noncomputable instance : HasExp (WithLp p (ι → ℝ)) := ⟨fun x ↦ toLp p (HasExp.exp (ofLp x))⟩

noncomputable instance : HasLog (WithLp p (ι → ℝ)) := ⟨fun x ↦ toLp p (HasLog.log (ofLp x))⟩

noncomputable instance : HasSqrt (WithLp p (ι → ℝ)) := ⟨fun x ↦ toLp p (HasSqrt.sqrt (ofLp x))⟩

noncomputable instance : HasDot (fun n ↦ WithLp p (Fin n → ℝ)) ℝ where
  dot a b := HasDot.dot (V := (fun n ↦ Fin n → ℝ)) (ofLp a) (ofLp b)

noncomputable instance : Vec (fun n ↦ WithLp p (Fin n → ℝ)) ℝ where

namespace PiLp

variable (x y : WithLp p (ι → ℝ)) (f g : ι → ℝ) (i : ι)

@[simp] lemma ofLp_mul : ofLp (x * y) = ofLp x * ofLp y := rfl

@[simp] lemma ofLp_div : ofLp (x / y) = ofLp x / ofLp y := rfl

@[simp] lemma ofLp_exp : ofLp (HasExp.exp x) = HasExp.exp (ofLp x) := rfl

@[simp] lemma ofLp_log : ofLp (HasLog.log x) = HasLog.log (ofLp x) := rfl

@[simp] lemma ofLp_sqrt : ofLp (HasSqrt.sqrt x) = HasSqrt.sqrt (ofLp x) := rfl

@[simp] lemma toLp_mul : toLp p (f * g) = toLp p f * toLp p g := rfl

@[simp] lemma toLp_div : toLp p (f / g) = toLp p f / toLp p g := rfl

@[simp] lemma toLp_exp : toLp p (HasExp.exp f) = HasExp.exp (toLp p f) := rfl

@[simp] lemma toLp_log : toLp p (HasLog.log f) = HasLog.log (toLp p f) := rfl

@[simp] lemma toLp_sqrt : toLp p (HasSqrt.sqrt f) = HasSqrt.sqrt (toLp p f) := rfl

@[simp] lemma mul_apply : (x * y) i = x i * y i := rfl

@[simp] lemma div_apply : (x / y) i = x i / y i := rfl

instance : MeasurableMul₂ (WithLp p (ι → ℝ)) where
  measurable_mul := by
    change Measurable fun q : WithLp p (ι → ℝ) × WithLp p (ι → ℝ) ↦ toLp p (ofLp q.1 * ofLp q.2)
    fun_prop

instance : MeasurableDiv₂ (WithLp p (ι → ℝ)) where
  measurable_div := by
    change Measurable fun q : WithLp p (ι → ℝ) × WithLp p (ι → ℝ) ↦ toLp p (ofLp q.1 / ofLp q.2)
    fun_prop

end PiLp

@[fun_prop]
lemma HasExp.measurable_exp_piLp : Measurable (HasExp.exp : WithLp p (ι → ℝ) → _) :=
  show Measurable fun x : WithLp p (ι → ℝ) ↦ toLp p (HasExp.exp (ofLp x)) by fun_prop

@[fun_prop]
lemma HasLog.measurable_log_piLp : Measurable (HasLog.log : WithLp p (ι → ℝ) → _) :=
  show Measurable fun x : WithLp p (ι → ℝ) ↦ toLp p (HasLog.log (ofLp x)) by fun_prop

@[fun_prop]
lemma HasSqrt.measurable_sqrt_piLp : Measurable (HasSqrt.sqrt : WithLp p (ι → ℝ) → _) :=
  show Measurable fun x : WithLp p (ι → ℝ) ↦ toLp p (HasSqrt.sqrt (ofLp x)) by fun_prop

namespace VecArith

variable {n : ℕ}

@[simp] lemma ofFn_piLp (f : Fin n → ℝ) :
    ofFn (V := fun n ↦ WithLp p (Fin n → ℝ)) n f = toLp p f := rfl

@[simp] lemma get_piLp (x : WithLp p (Fin n → ℝ)) (i : Fin n) :
    get (V := fun n ↦ WithLp p (Fin n → ℝ)) x i = x i := rfl

@[simp] lemma set_piLp (x : WithLp p (Fin n → ℝ)) (i : Fin n) (a : ℝ) :
    set (V := fun n ↦ WithLp p (Fin n → ℝ)) x i a = toLp p (Function.update (ofLp x) i a) := rfl

@[simp] lemma replicate_piLp (a : ℝ) :
    replicate (V := fun n ↦ WithLp p (Fin n → ℝ)) n a = toLp p fun _ ↦ a := rfl

variable {α : Type*} [MeasurableSpace α]

@[fun_prop]
lemma measurable_ofFn_piLp {f : α → Fin n → ℝ} (hf : ∀ i, Measurable fun a ↦ f a i) :
    Measurable fun a ↦ ofFn (V := fun n ↦ WithLp p (Fin n → ℝ)) n (f a) :=
  (measurable_toLp p _).comp (measurable_ofFn_pi hf)

@[fun_prop]
lemma measurable_get_piLp {f : α → WithLp p (Fin n → ℝ)} (hf : Measurable f) (i : Fin n) :
    Measurable fun a ↦ get (V := fun n ↦ WithLp p (Fin n → ℝ)) (f a) i :=
  measurable_get_pi ((measurable_ofLp p _).comp hf) i

@[fun_prop]
lemma measurable_set_piLp {f : α → WithLp p (Fin n → ℝ)} {g : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (i : Fin n) :
    Measurable fun a ↦ set (V := fun n ↦ WithLp p (Fin n → ℝ)) (f a) i (g a) :=
  (measurable_toLp p _).comp (measurable_set_pi ((measurable_ofLp p _).comp hf) hg i)

@[fun_prop]
lemma measurable_replicate_piLp {f : α → ℝ} (hf : Measurable f) :
    Measurable fun a ↦ replicate (V := fun n ↦ WithLp p (Fin n → ℝ)) n (f a) :=
  (measurable_toLp p _).comp (measurable_replicate_pi hf)

end VecArith
