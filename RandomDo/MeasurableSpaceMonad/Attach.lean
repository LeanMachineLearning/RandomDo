/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0) and
modified to work with measurable space monads. The original code is in
`src/Init/Control/MonadAttach.lean`, `src/Init/Control/Lawful/MonadAttach/Lemmas.lean` and
`src/Init/Control/Lawful/MonadAttach/Instances.lean`.

Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

public import RandomDo.MeasurableSpaceMonad.Lift

/-!
# Attaching proofs to return values in measurable space monads

This file defines `MeasurableSpaceMonadAttach`, the measurable space analogue of Lean core's
`MonadAttach`.

## Main definitions

* `MeasurableSpaceMonadAttach m` provides a predicate `CanReturn x` for each `x : m α` and an
  operation `mAttach x : m { a : α // CanReturn x a }`.
* `MeasurableSpaceMonadAttach.mPBind` is a version of `mBind` in which the second computation
  can depend on both the return value `a` of `x` and a proof of `CanReturn x a`.
* `WeaklyLawfulMeasurableSpaceMonadAttach m` asserts that forgetting the attached proof recovers
  the original computation, i.e. `Subtype.val <$>ₘ mAttach x = x`.
* `LawfulMeasurableSpaceMonadAttach m` further asserts that `CanReturn x` is the strongest
  postcondition of `x`.
-/

@[expose] public section

namespace MeasureTheory

universe u v w

/--
A typeclass for measurable space monads that can attach proofs to the results of computations.

For each computation `x : m α`, a `MeasurableSpaceMonadAttach m` instance provides a predicate
`CanReturn x : α → Prop` and a computation `mAttach x : m { a : α // CanReturn x a }`.

`WeaklyLawfulMeasurableSpaceMonadAttach` asserts that forgetting the attached proofs recovers `x`.
`LawfulMeasurableSpaceMonadAttach` further asserts that `CanReturn x` is the strongest such
predicate, i.e. `CanReturn x a` implies `P a` whenever `x = Subtype.val <$>ₘ y` for some
`y : m { a : α // P a }`. Analogue of core's `MonadAttach`.
-/
class MeasurableSpaceMonadAttach (m : (α : Type u) → [MeasurableSpace α] → Type v) where
  /-- A predicate that can be assumed to be true for all return values `a` of actions `x`
  in `m`, in all situations. -/
  CanReturn {α : Type u} [MeasurableSpace α] (x : m α) (a : α) : Prop
  /-- Attaches a proof of `CanReturn` to the return value of `x`. This proof can be used to
  prove the termination of well-founded recursive functions. -/
  mAttach {α : Type u} [MeasurableSpace α] (x : m α) : m (Subtype (CanReturn x))

open MeasurableSpaceMonadAttach

/-- A `MeasurableSpaceMonadAttach` instance is weakly lawful if forgetting the proofs attached by
`mAttach` recovers the original computation. Analogue of core's `WeaklyLawfulMonadAttach`. -/
class WeaklyLawfulMeasurableSpaceMonadAttach
    (m : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpaceMonad m]
    [MeasurableSpaceMonadAttach m] : Prop where
  /-- Forgetting the attached proof recovers the original action. -/
  mMap_mAttach {α : Type u} [MeasurableSpace α] {x : m α} : Subtype.val <$>ₘ mAttach x = x

/-- A `MeasurableSpaceMonadAttach` instance is lawful if it is weakly lawful and `CanReturn x` is
the strongest postcondition of each computation `x`. Analogue of core's `LawfulMonadAttach`. -/
class LawfulMeasurableSpaceMonadAttach
    (m : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpaceMonad m]
    [MeasurableSpaceMonadAttach m] : Prop extends WeaklyLawfulMeasurableSpaceMonadAttach m where
  /-- If every result carries a proof of `P`, every possible result satisfies `P`. -/
  canReturn_mMap_imp {α : Type u} [MeasurableSpace α] {P : α → Prop} {x : m (Subtype P)} {a : α} :
    CanReturn (Subtype.val <$>ₘ x) a → P a

instance {m : Type u → Type v} [MonadAttach m] :
    MeasurableSpaceMonadAttach (Monad.toMeasurableSpaceMonad m) where
  CanReturn := MonadAttach.CanReturn
  mAttach := MonadAttach.attach

instance {m : Type u → Type v} [Monad m] [MonadAttach m] [WeaklyLawfulMonadAttach m] :
    WeaklyLawfulMeasurableSpaceMonadAttach (Monad.toMeasurableSpaceMonad m) where
  mMap_mAttach := WeaklyLawfulMonadAttach.map_attach

instance {m : Type u → Type v} [Monad m] [MonadAttach m] [LawfulMonadAttach m] :
    LawfulMeasurableSpaceMonadAttach (Monad.toMeasurableSpaceMonad m) where
  canReturn_mMap_imp := LawfulMonadAttach.canReturn_map_imp

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/--
Like `mBind`, `mPBind` sequences two computations `x : m α` and `f`, allowing the second to
depend on the value computed by the first. The second computation can also depend on a proof
that the return value `a` of `x` satisfies `CanReturn x a`. Analogue of core's `MonadAttach.pbind`.
-/
def MeasurableSpaceMonadAttach.mPBind [MeasurableSpaceMonadAttach m]
    (x : m α) (f : (a : α) → CanReturn x a → m β) : m β :=
  mAttach x >>=ₘ fun ⟨a, ha⟩ ↦ f a ha

/--
A `MeasurableSpaceMonadAttach` instance where all return values are possible and `mAttach`
adds only a trivial proof of `True`. This instance can be used whenever no more useful
`MeasurableSpaceMonadAttach` instance can be implemented. Analogue of core's `MonadAttach.trivial`.
-/
@[instance_reducible]
protected def MeasurableSpaceMonadAttach.trivial : MeasurableSpaceMonadAttach m where
  CanReturn _ _ := True
  mAttach x := (⟨·, .intro⟩) <$>ₘ x

theorem MeasurableSpaceMonadAttach.mAttach_mBind_eq_mPBind [MeasurableSpaceMonadAttach m]
    {x : m α} {f : Subtype (CanReturn x) → m β} :
    mAttach x >>=ₘ f = mPBind x (fun a ha ↦ f ⟨a, ha⟩) := rfl

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceMonad m]

section

attribute [local instance] MeasurableSpaceMonadAttach.trivial

instance : WeaklyLawfulMeasurableSpaceMonadAttach m where
  mMap_mAttach := by simp (disch := fun_prop) [mAttach, CanReturn]

end

variable [MeasurableSpaceMonadAttach m]

namespace WeaklyLawfulMeasurableSpaceMonadAttach

variable [WeaklyLawfulMeasurableSpaceMonadAttach m]

theorem mAttach_mBind_val {x : m α} {f : α → m β} (hf : Measurable f) :
    mAttach x >>=ₘ (fun a ↦ f a.val) = x >>=ₘ f := by
  rw [← mBind_mMap_left measurable_subtypeVal _ hf, mMap_mAttach]

open scoped Classical in
theorem mBind_mAttach_of_nonempty [Nonempty (m β)] {x : m α} {f : Subtype (CanReturn x) → m β}
    (hf : Measurable fun a ↦ if ha : CanReturn x a then f ⟨a, ha⟩ else Classical.ofNonempty) :
    mAttach x >>=ₘ f =
      x >>=ₘ fun a ↦ if ha : CanReturn x a then f ⟨a, ha⟩ else Classical.ofNonempty := by
  simpa [Subtype.property] using mAttach_mBind_val (x := x) hf

theorem mPBind_eq_mBind {x : m α} {f : α → m β} (hf : Measurable f) :
    mPBind x (fun a _ ↦ f a) = x >>=ₘ f :=
  mAttach_mBind_val hf

end WeaklyLawfulMeasurableSpaceMonadAttach

namespace LawfulMeasurableSpaceMonadAttach

open WeaklyLawfulMeasurableSpaceMonadAttach

variable [LawfulMeasurableSpaceMonadAttach m]

theorem canReturn_mBind_imp' {x : m α} {f : α → m β} {b : β} (hf : Measurable f)
    (hg : Measurable fun a : Subtype (CanReturn x) ↦
      (fun y ↦ (⟨y.val, a.val, a.property, y.property⟩ :
        { b // ∃ a, CanReturn x a ∧ CanReturn (f a) b })) <$>ₘ mAttach (f a.val)) :
    CanReturn (x >>=ₘ f) b → ∃ a, CanReturn x a ∧ CanReturn (f a) b := by
  intro h
  rw [← mAttach_mBind_val hf] at h
  have eq := mMap_mBind measurable_subtypeVal (mAttach x) hg
  simp (disch := fun_prop) only [mMap_mMap, mMap_mAttach] at eq
  rw [← eq] at h
  exact canReturn_mMap_imp (a := b) h

theorem eq_of_canReturn_mPure {a b : α} (h : CanReturn (mPure a : m α) b) : a = b := by
  let x : m { b // a = b } := mPure ⟨a, rfl⟩
  have hx : mPure a = Subtype.val <$>ₘ x := by simp (disch := fun_prop) [x]
  rw [hx] at h
  exact canReturn_mMap_imp h

theorem canReturn_mMap_imp' {x : m α} {f : α → β} {b : β} (hf : Measurable f)
    (h : CanReturn (f <$>ₘ x) b) : ∃ a, CanReturn x a ∧ f a = b := by
  let g (a : Subtype (CanReturn x)) : { b // ∃ a, CanReturn x a ∧ f a = b } :=
    ⟨f a, a, a.property, rfl⟩
  have hg : Measurable g := by unfold g; fun_prop
  apply canReturn_mMap_imp (a := b) (x := g <$>ₘ mAttach x)
  rw [mMap_mMap _ hg measurable_subtypeVal, ← mMap_mMap _ measurable_subtypeVal hf,
    mMap_mAttach]
  exact h

theorem canReturn_mLiftM_imp' {n : (α : Type u) → [MeasurableSpace α] → Type w}
    [MeasurableSpaceMonad n] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)]
    [LawfulMeasurableSpaceMonad n] [MeasurableSpaceMonadAttach n]
    [LawfulMeasurableSpaceMonadAttach n] [MeasurableSpaceMonadLiftT m n]
    [LawfulMeasurableSpaceMonadLiftT m n] {x : m α} {a : α}
    (h : CanReturn (mLiftM (n := n) x) a) : CanReturn x a := by
  apply canReturn_mMap_imp (x := mLiftM (n := n) (mAttach x))
  rw [← mLiftM_mMap _ _ measurable_subtypeVal, mMap_mAttach]
  exact h

end LawfulMeasurableSpaceMonadAttach

end MeasureTheory
