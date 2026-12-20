/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Data/Array/Basic.lean`
* `Init/Data/Array/Lemmas.lean`
* `Init/Data/List/ToArray.lean`
* `Init/Data/Vector/Basic.lean`

Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison

Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro

Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Kim Morrison
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.List

/-!
# Array and vector iteration on measurable spaces

This file defines the `MeasurableSpaceForIn'` instances for looping over `Array`s and `Vector`s in
`rdo` notation, together with their laws. Mirroring core Lean, these operations have optimized
unsafe implementations which are used at runtime.
-/

@[expose] public section

open MeasureTheory

universe u v w

variable {α : Type u} {β : Type v} [MeasurableSpace β]
  {m : (γ : Type v) → [MeasurableSpace γ] → Type w} [MeasurableSpaceMonad m]

namespace Array

/-- Compiler implementation of `Array.mForIn'`. Analogue of core's `Array.forIn'Unsafe`. -/
@[inline] unsafe def mForIn'Unsafe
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

/-- Reference implementation for `Array.mForIn'`. Analogue of core's `Array.forIn'`. -/
@[implemented_by Array.mForIn'Unsafe]
protected def mForIn'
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

instance : MeasurableSpaceForIn' m (Array α) α inferInstance where
  mForIn' := Array.mForIn'

@[simp] theorem mForIn'_eq_mForIn' :
    Array.mForIn' (m := m) (α := α) (β := β) = mForIn' := rfl

end Array

namespace Vector

instance {n : ℕ} : MeasurableSpaceForIn' m (Vector α n) α inferInstance where
  mForIn' xs b f := Array.mForIn' xs.toArray b (fun a h b ↦ f a (by simpa using h) b)

@[simp, grind =] theorem mForIn_toArray {n : ℕ} (xs : Vector α n) (b : β)
    (f : α → β → m (ForInStep β)) : mForIn xs.toArray b f = mForIn xs b f :=
  rfl

end Vector

namespace List

@[simp] theorem mForIn'_loop_toArray (l : List α)
    (f : (a : α) → a ∈ l.toArray → β → m (ForInStep β)) (i : Nat)
    (h : i ≤ l.length) (b : β) :
    Array.mForIn'.loop l.toArray f i h b =
      mForIn' (l.drop (l.length - i)) b (fun a ha b ↦ f a (by grind) b) := by
  induction i generalizing l b with
  | zero => simp [Array.mForIn'.loop]
  | succ i ih =>
    simp only [Array.mForIn'.loop, size_toArray, getElem_toArray, ih]
    have t : l.drop (l.length - (i + 1)) =
        l[l.length - i - 1] :: l.drop (l.length - i) := by
      rw [Nat.sub_add_eq, drop_eq_getElem_cons (by omega), Nat.sub_add_cancel (by omega)]
    simp only [t, mForIn'_cons, Nat.sub_sub, Nat.add_comm]
    congr

@[simp, grind =] theorem mForIn'_toArray {l : List α} {b : β}
    {f : (a : α) → a ∈ l.toArray → β → m (ForInStep β)} :
    mForIn' l.toArray b f = mForIn' l b (fun a ha b ↦ f a (mem_toArray.mpr ha) b) := by
  simp [← Array.mForIn'_eq_mForIn', Array.mForIn']

@[simp, grind =] theorem mForIn_toArray {l : List α} {b : β} {f : α → β → m (ForInStep β)} :
    mForIn l.toArray b f = mForIn l b f := mForIn'_toArray

end List

namespace Array

@[simp, grind =] theorem mForIn'_toList {xs : Array α} {b : β}
    {f : (a : α) → a ∈ xs.toList → β → m (ForInStep β)} :
    mForIn' xs.toList b f = mForIn' xs b fun a h b ↦ f a (mem_toList_iff.mpr h) b := by
  cases xs
  simp

@[simp, grind =] theorem mForIn_toList {xs : Array α} {b : β} {f : α → β → m (ForInStep β)} :
    mForIn xs.toList b f = mForIn xs b f := mForIn'_toList

end Array

variable {n : ℕ}

namespace Std.Internal

-- Remove if added to core
@[simp, grind =] theorem ForIn.toList_vector (xs : Vector α n) :
    ForIn.toList xs = xs.toList :=
  ForIn.toList_array xs.toArray

-- Remove if added to core
instance : LawfulMemForInId (Vector α n) α where
  mem_toList_iff {_a _xs} := by rw [ForIn.toList_vector, Vector.mem_toList_iff]

@[fun_prop] theorem ForIn.measurable_toList_array [MeasurableSpace α] :
    Measurable (ForIn.toList : Array α → List α) :=
  measurable_toList.congr fun xs ↦ (ForIn.toList_array xs).symm

@[fun_prop] theorem ForIn.measurable_toList_vector [MeasurableSpace α] :
    Measurable (ForIn.toList : Vector α n → List α) :=
  (measurable_toList.comp measurable_toArray).congr fun xs ↦ (ForIn.toList_vector xs).symm

end Std.Internal

namespace MeasureTheory.Internal

open Std.Internal

variable [∀ δ, [MeasurableSpace δ] → MeasurableSpace (m δ)]

instance : PureMeasurableSpaceForIn' m (Array α) α where
  mForIn'_eq xs init f _ := by cases xs; simp

instance : PureMeasurableSpaceForIn m (Array α) α where
  mForIn_eq xs init f _ := by rw [ForIn.toList_array, Array.mForIn_toList]

instance : PureMeasurableSpaceForIn' m (Vector α n) α where
  mForIn'_eq xs init f hf :=
    PureMeasurableSpaceForIn'.mForIn'_eq xs.toArray init
      (fun a ha ↦ f a ((Vector.mem_toArray_iff a xs).mp ha)) (fun a _ ↦ hf a _)

instance : PureMeasurableSpaceForIn m (Vector α n) α where
  mForIn_eq xs init f hf := PureMeasurableSpaceForIn.mForIn_eq xs.toArray init f hf

end MeasureTheory.Internal
