/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Polymorphic.Vector.Defs

import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions

/-!
# Functions as vectors

This file makes `ι → R` an instance of `Arith`, `HasExp`, `HasLog` and `HasSqrt`, entry by entry,
and `fun n ↦ Fin n → R` an instance of `VecArith` and `Vec`, and proves their functions
measurable.
-/

@[expose] public section

variable {ι R : Type*}

instance [Arith R] : Arith (ι → R) where

instance [ScalarArith R] : VecArith (fun n ↦ Fin n → R) R where
  ofFn _ f := f
  get x i := x i
  set x i a := Function.update x i a

instance [HasExp R] : HasExp (ι → R) := ⟨fun x i ↦ HasExp.exp (x i)⟩

instance [HasLog R] : HasLog (ι → R) := ⟨fun x i ↦ HasLog.log (x i)⟩

instance [HasSqrt R] : HasSqrt (ι → R) := ⟨fun x i ↦ HasSqrt.sqrt (x i)⟩

instance [Scalar R] : HasDot (fun n ↦ Fin n → R) R :=
  ⟨fun a b ↦ (Fin.sum fun i ↦ a i * b i)⟩

instance [Scalar R] : Vec (fun n ↦ Fin n → R) R where

@[simp] lemma HasExp.exp_apply [HasExp R] (x : ι → R) (i : ι) :
    HasExp.exp x i = HasExp.exp (x i) := rfl

@[simp] lemma HasLog.log_apply [HasLog R] (x : ι → R) (i : ι) :
    HasLog.log x i = HasLog.log (x i) := rfl

@[simp] lemma HasSqrt.sqrt_apply [HasSqrt R] (x : ι → R) (i : ι) :
    HasSqrt.sqrt x i = HasSqrt.sqrt (x i) := rfl

namespace VecArith

variable [ScalarArith R] {n : ℕ}

@[simp] lemma ofFn_pi (f : Fin n → R) : ofFn (V := fun n ↦ Fin n → R) n f = f := rfl

@[simp] lemma get_pi (x : Fin n → R) (i : Fin n) : get (V := fun n ↦ Fin n → R) x i = x i := rfl

@[simp] lemma set_pi (x : Fin n → R) (i : Fin n) (a : R) :
    set (V := fun n ↦ Fin n → R) x i a = Function.update x i a := rfl

@[simp] lemma replicate_pi (a : R) : replicate (V := fun n ↦ Fin n → R) n a = fun _ ↦ a := rfl

variable {α : Type*} [MeasurableSpace α]

@[fun_prop]
lemma measurable_ofFn_pi {f : α → Fin n → R} (hf : ∀ i, Measurable fun a ↦ f a i) :
    Measurable fun a ↦ ofFn (V := fun n ↦ Fin n → R) n (f a) :=
  .of_eval hf

@[fun_prop]
lemma measurable_get_pi {f : α → Fin n → R} (hf : Measurable f) (i : Fin n) :
    Measurable fun a ↦ get (V := fun n ↦ Fin n → R) (f a) i :=
  hf.eval

@[fun_prop]
lemma measurable_set_pi {f : α → Fin n → R} {g : α → R} (hf : Measurable f) (hg : Measurable g)
    (i : Fin n) : Measurable fun a ↦ set (V := fun n ↦ Fin n → R) (f a) i (g a) :=
  measurable_update'.comp (hf.prodMk hg)

@[fun_prop]
lemma measurable_replicate_pi {f : α → R} (hf : Measurable f) :
    Measurable fun a ↦ replicate (V := fun n ↦ Fin n → R) n (f a) :=
  .of_eval fun _ ↦ hf

end VecArith

variable [MeasurableSpace R]

@[fun_prop]
lemma HasExp.measurable_exp_pi [HasExp R] (h : Measurable (HasExp.exp : R → R)) :
    Measurable (HasExp.exp : (ι → R) → ι → R) :=
  .piMap fun _ ↦ h

@[fun_prop]
lemma HasLog.measurable_log_pi [HasLog R] (h : Measurable (HasLog.log : R → R)) :
    Measurable (HasLog.log : (ι → R) → ι → R) :=
  .piMap fun _ ↦ h

@[fun_prop]
lemma HasSqrt.measurable_sqrt_pi [HasSqrt R] (h : Measurable (HasSqrt.sqrt : R → R)) :
    Measurable (HasSqrt.sqrt : (ι → R) → ι → R) :=
  .piMap fun _ ↦ h
