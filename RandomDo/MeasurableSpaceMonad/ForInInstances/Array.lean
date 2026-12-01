/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.Collections
public import RandomDo.MeasurableSpaceMonad.ForIn
public import RandomDo.RDo.Core

/-!
# Iteration over arrays and vectors

The direct `MeasurableSpaceForIn'` implementations for arrays and vectors. The array loop has
an optimized implementation using machine-word indices; the vector instance delegates to it.
-/

@[expose] public section

universe u v

open MeasureTheory

variable {α : Type u} [mα : MeasurableSpace α] {m : (α : Type u) → [MeasurableSpace α] → Type v}

/-- Compiler implementation for `mForIn` -/
@[inline] unsafe def Array.measurableSpaceForIn'Unsafe [MeasurableSpaceMonad m]
  {β : Type u} [mβ : MeasurableSpace β]
  (as : Array α) (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β :=
  let sz := as.usize
  let rec @[specialize, nolint docBlame] loop (i : USize) (b : β) : m β := rdo
    if i < sz then
      let a := as.uget i lcProof
      match (← f a lcProof b) with
      | ForInStep.done  b => mPure b
      | ForInStep.yield b => loop (i+1) b
    else
      mPure b
  loop 0 b

/-- Reference implementation for `mForIn'` -/
@[implemented_by Array.measurableSpaceForIn'Unsafe]
protected def Array.measurableSpaceForIn' [MeasurableSpaceMonad m]
  {β : Type u} [mβ : MeasurableSpace β]
  (as : Array α) (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β :=
  let rec @[nolint docBlame] loop (i : Nat) (h : i ≤ as.size) (b : β) : m β := rdo
    match i, h with
    | 0,   _ => mPure b
    | i+1, h =>
      have h' : i < as.size            := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
      have : as.size - 1 < as.size     := Nat.sub_lt (Nat.zero_lt_of_lt h') (by decide)
      have : as.size - 1 - i < as.size := Nat.lt_of_le_of_lt (Nat.sub_le (as.size - 1) i) this
      match (← f as[as.size - 1 - i] (getElem_mem this) b) with
      | ForInStep.done b  => mPure b
      | ForInStep.yield b => loop i (Nat.le_of_lt h') b
  loop as.size (Nat.le_refl _) b

instance [MeasurableSpaceMonad m] : MeasurableSpaceForIn' m (Array α) α inferInstance where
  mForIn' := Array.measurableSpaceForIn'

instance {n : ℕ} [MeasurableSpaceMonad m] :
    MeasurableSpaceForIn' m (Vector α n) α inferInstance where
  mForIn' xs b f := Array.measurableSpaceForIn' xs.toArray b (fun a h b => f a (by simpa using h) b)
