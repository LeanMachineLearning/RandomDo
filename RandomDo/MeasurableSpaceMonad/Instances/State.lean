/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Prelude.lean`
* `Init/Control/State.lean`
* `Init/Control/Lawful/Instances.lean`
* `Init/Control/Lawful/MonadAttach/Instances.lean`

Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro

Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import RandomDo.MeasurableSpaceMonad.Attach
public import RandomDo.MeasurableSpaceMonad.Except
public import RandomDo.MeasurableSpaceMonad.ForIn

import RandomDo.RDo.Core

/-!
# Measurable space state monads

This file defines the measurable space monads `MStateT` and `MStateM` which are the
measurable space analogues of `StateT` and `StateM`.

## Main definitions

* `MStateT σ m`: a measurable space state monad transformer with state `σ` and base
  measurable space monad `m`.
* `MStateM σ`: a measurable space state monad with state `σ`.
* `MStateT.run`, `MStateM.run`: run from an initial state, returning the result and final state.
* `MStateT.run'`, `MStateM.run'`: run from an initial state, returning only the result.

## Implementation details

In addition to all of the analogues from core Lean's `StateT` API, we provide:

* `MStateT.mkWith`: interpret a function `τ → m (α × τ)` as an element of `MStateT σ m α`,
  using `encode : σ → τ` on the initial state and `decode : τ → σ` on the final state.
* `MStateT.runWith`: interpret an element of `MStateT σ m α` as a function `τ → m (α × τ)`,
  using `decode : τ → σ` on the initial state and `encode : σ → τ` on the final state.

The main use of these functions is to define an API for our `PseudoRandT` monad (which is a
wrapper around `MStateT (ULift σ) m`) that lets users work directly with states of type `σ`,
even when `σ` lives in a smaller universe than the result type.
-/

@[expose] public section

universe u v w

namespace MeasureTheory

/--
Adds a mutable state of type `σ` to a measurable space monad.

Actions in the resulting monad are functions that take an initial state and return, in `m`, a tuple
of a value and a state.
Analogue of core's `StateT`.
-/
@[implicit_reducible] def MStateT (σ : Type u) [MeasurableSpace σ]
    (m : (α : Type u) → [MeasurableSpace α] → Type v) (α : Type u) [MeasurableSpace α] :
    Type (max u v) :=
  σ → m (α × σ)

/--
A tuple-based measurable space state monad.

Actions in `MStateM σ` are functions that take an initial state and return a value paired with a
final state.
Analogue of core's `StateM`.
-/
abbrev MStateM (σ : Type u) [MeasurableSpace σ] := MStateT σ MId

namespace MStateT

variable {σ : Type u} [MeasurableSpace σ]
  {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

/--
Interpret `σ → m (α × σ)` as an element of `MStateT σ m α`.
Analogue of core's `StateT.mk`.
-/
@[always_inline, inline] def mk (x : σ → m (α × σ)) : MStateT σ m α := x

/--
Executes an action from a measurable space monad with added state in the underlying monad `m`.
Given an initial state, it returns a value paired with the final state.
Analogue of core's `StateT.run`.
-/
@[always_inline, inline] def run (x : MStateT σ m α) (s : σ) : m (α × σ) := x s

/--
Executes an action from a measurable space monad with added state in the underlying monad `m`.
Given an initial state, it returns a value, discarding the final state.
Analogue of core's `StateT.run'`.
-/
@[always_inline, inline] def run' [MeasurableSpaceFunctor m] (x : MStateT σ m α) (s : σ) : m α :=
  (·.1) <$>ₘ x s

@[ext, grind ext] theorem ext {x y : MStateT σ m α} (h : ∀ s, x.run s = y.run s) : x = y :=
  funext h

@[simp, grind =] theorem run_mk (x : σ → m (α × σ)) (s : σ) : (mk x).run s = x s := rfl

@[simp, grind =] theorem run'_eq [MeasurableSpaceFunctor m] (x : MStateT σ m α) (s : σ) :
    x.run' s = (·.1) <$>ₘ x.run s := rfl

section

variable [MeasurableSpaceMonad m]

/--
Returns the given value without modifying the state. Typically used via `MeasurableSpacePure.mPure`.
Analogue of core's `StateT.pure`.
-/
@[always_inline, inline] protected def mPure (a : α) : MStateT σ m α :=
  fun s ↦ mPure (a, s)

/-- Sequences two actions. Typically used via the `>>=ₘ` operator.
Analogue of core's `StateT.bind`. -/
@[always_inline, inline] protected def mBind (x : MStateT σ m α) (f : α → MStateT σ m β) :
    MStateT σ m β :=
  fun s ↦ x s >>=ₘ fun (a, s) ↦ f a s

/-- Modifies the value returned by a computation. Typically used via the `<$>ₘ` operator.
Analogue of core's `StateT.map`. -/
@[always_inline, inline] protected def mMap (f : α → β) (x : MStateT σ m α) : MStateT σ m β :=
  fun s ↦ x s >>=ₘ fun (a, s) ↦ mPure (f a, s)

@[always_inline] instance : MeasurableSpaceMonad (MStateT σ m) where
  mPure := MStateT.mPure
  mBind := MStateT.mBind
  mMap := MStateT.mMap

/--
Retrieves the current value of the monad's mutable state.

This increments the reference count of the state, which may inhibit in-place updates.
Analogue of core's `StateT.get`.
-/
@[always_inline, inline] protected def get : MStateT σ m σ :=
  fun s ↦ mPure (s, s)

/-- Replaces the mutable state with a new value. Analogue of core's `StateT.set`. -/
@[always_inline, inline] protected def set (s : σ) : MStateT σ m PUnit :=
  fun _ ↦ mPure (⟨⟩, s)

/--
Applies a function to the current state that both computes a new state and a value. The new state
replaces the current state, and the value is returned.

If `m` is lawful and `f` is measurable, it is equivalent to `rdo let (a, s) := f (← MStateT.get);
MStateT.set s; mPure a`. However, using `MStateT.modifyGet` may lead to better performance because
it doesn't add a new reference to the state value, and additional references can inhibit in-place
updates of data.
Analogue of core's `StateT.modifyGet`.
-/
@[always_inline, inline] protected def modifyGet (f : σ → α × σ) : MStateT σ m α :=
  fun s ↦ mPure (f s)

/--
Mutates the current state, replacing its value with the result of applying `f` to it.

If `m` is lawful and `f` is measurable, it is equivalent to `rdo MStateT.set (f (← MStateT.get))`.
However, using `MStateT.modify` may lead to higher performance because it doesn't add a new
reference to the state value. Additional references can inhibit in-place updates of data.
Analogue of core's `modify`.
-/
@[always_inline, inline] protected def modify (f : σ → σ) : MStateT σ m PUnit :=
  MStateT.modifyGet fun s ↦ (⟨⟩, f s)

/--
Runs an action from the underlying monad in the monad with state. The state is not modified.

This function is typically accessed via `mMonadLift` using a `MeasurableSpaceMonadLiftT` instance.
Analogue of core's `StateT.lift`.
-/
@[always_inline, inline] protected def lift (x : m α) : MStateT σ m α :=
  fun s ↦ x >>=ₘ fun a ↦ mPure (a, s)

instance : MeasurableSpaceMonadLift m (MStateT σ m) := ⟨MStateT.lift⟩

@[always_inline]
instance : MeasurableSpaceMonadFunctor m (MStateT σ m) := ⟨fun f x s ↦ f (x s)⟩

@[always_inline]
instance (ε) [MeasurableSpaceMonadExceptOf ε m] : MeasurableSpaceMonadExceptOf ε (MStateT σ m) where
  mThrow := MStateT.lift ∘ mThrowThe ε
  mTryCatch x c s := mTryCatchThe ε (x s) (fun e ↦ c e s)

@[always_inline]
instance : MeasurableSpaceMonadControl m (MStateT σ m) where
  mStM α := α × σ
  instMeasurableSpace α := inferInstanceAs (MeasurableSpace (α × σ))
  -- We read `s` directly so `run_mLiftWith` holds for every `f`. Using `get` as in core
  -- introduces a continuation that need not be measurable.
  mLiftWith f s := rdo
    let a ← f fun x ↦ x.run s
    return (a, s)
  mRestoreM x := rdo
    let (a, s) ← mLiftM x
    MStateT.set s
    mPure a

@[always_inline]
instance tryFinally [MeasurableSpaceMonadFinally m] :
    MeasurableSpaceMonadFinally (MStateT σ m) where
  mTryFinally' x h s := rdo
    let ((a, _), (b, s'')) ← mTryFinally' (x s) fun
      | some (a, s') => h (some a) s'
      | none => h none s
    mPure ((a, b), s'')

instance [MeasurableSpaceMonadAttach m] : MeasurableSpaceMonadAttach (MStateT σ m) where
  CanReturn x a := ∃ s s', MeasurableSpaceMonadAttach.CanReturn (x.run s) (a, s')
  mAttach x := MStateT.mk fun s ↦
    (fun ⟨⟨a, s'⟩, h⟩ ↦ (⟨a, s, s', h⟩, s')) <$>ₘ MeasurableSpaceMonadAttach.mAttach (x.run s)

@[simp, grind =] theorem run_mPure (a : α) (s : σ) :
    (mPure a : MStateT σ m α).run s = mPure (a, s) := rfl

@[simp, grind =] theorem run_mBind (x : MStateT σ m α) (f : α → MStateT σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>=ₘ fun p ↦ (f p.1).run p.2 := rfl

@[simp, grind =] theorem run_get (s : σ) :
    (MStateT.get : MStateT σ m σ).run s = mPure (s, s) := rfl

@[simp, grind =] theorem run_set (s s' : σ) :
    (MStateT.set s' : MStateT σ m PUnit).run s = mPure (⟨⟩, s') := rfl

@[simp, grind =] theorem run_modify (f : σ → σ) (s : σ) :
    (MStateT.modify f : MStateT σ m PUnit).run s = mPure (⟨⟩, f s) := rfl

@[simp, grind =] theorem run_modifyGet (f : σ → α × σ) (s : σ) :
    (MStateT.modifyGet f : MStateT σ m α).run s = mPure (f s) := rfl

@[simp, grind =] theorem run_lift (x : m α) (s : σ) :
    (MStateT.lift x).run s = x >>=ₘ fun a ↦ mPure (a, s) := rfl

@[simp, grind =] theorem run_mMonadLift
    {n : (γ : Type u) → [MeasurableSpace γ] → Type w} [MeasurableSpaceMonadLiftT n m]
    (x : n α) (s : σ) :
    (mMonadLift x : MStateT σ m α).run s = (mMonadLift x : m α) >>=ₘ fun a ↦ mPure (a, s) := rfl

end

@[simp, grind =] theorem run_mMonadMap {n : (γ : Type u) → [MeasurableSpace γ] → Type w}
    [MeasurableSpaceMonadFunctorT n m] (f : {β : Type u} → [MeasurableSpace β] → n β → n β)
    (x : MStateT σ m α) (s : σ) :
    (mMonadMap @f x : MStateT σ m α).run s = mMonadMap @f (x.run s) := rfl

section

variable [MeasurableSpace (m (α × σ))]

instance : MeasurableSpace (MStateT σ m α) :=
  inferInstanceAs (MeasurableSpace (σ → m (α × σ)))

theorem measurable_iff {δ : Type*} [MeasurableSpace δ] {f : δ → MStateT σ m α} :
    Measurable f ↔ ∀ s, Measurable fun x ↦ (f x).run s :=
  measurable_pi_iff

@[fun_prop] alias ⟨_, measurable_of_run⟩ := measurable_iff

@[fun_prop] theorem measurable_mk :
    Measurable (mk : (σ → m (α × σ)) → MStateT σ m α) := measurable_id

@[fun_prop] theorem measurable_run_apply (s : σ) :
    Measurable (fun x : MStateT σ m α ↦ x.run s) :=
  measurable_pi_apply s

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : MStateT σ m α × σ ↦ p.1.run p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run_apply s

@[fun_prop] theorem measurable_mTryCatch [MeasurableSpaceMonad m] {ε : Type*}
    [MeasurableSpaceMonadExceptOf ε m] {h : ε → MStateT σ m α}
    (hc : ∀ s, Measurable (fun x : m (α × σ) ↦ mTryCatchThe ε x fun e ↦ (h e).run s)) :
    Measurable (fun x ↦ mTryCatch x h) :=
  measurable_of_run fun s ↦ (hc s).comp (measurable_run_apply s)

end

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]

section

variable [MeasurableSpaceFunctor m] [LawfulMeasurableSpaceFunctor m]

@[fun_prop] theorem measurable_run'_apply (s : σ) :
    Measurable (fun x : MStateT σ m α ↦ x.run' s) :=
  (measurable_mMap measurable_fst).comp (measurable_run_apply s)

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : MStateT σ m α × σ ↦ p.1.run' p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run'_apply s

end

variable [MeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad m]

@[simp, grind =] theorem run_mMap (f : α → β) (x : MStateT σ m α) (s : σ)
    (hf : Measurable f) :
    (f <$>ₘ x).run s = (fun p ↦ (f p.1, p.2)) <$>ₘ x.run s := by
  rw [← mBind_mPure_comp (m := m) (by fun_prop)]
  rfl

@[fun_prop] theorem measurable_run_mPure {δ : Type*} [MeasurableSpace δ]
    {a : δ → α} {s : δ → σ} (ha : Measurable a) (hs : Measurable s) :
    Measurable (fun x ↦ (mPure (a x) : MStateT σ m α).run (s x)) := by
  simp only [run_mPure]
  fun_prop

@[fun_prop] theorem measurable_run_mBind {δ : Type*} [MeasurableSpace δ]
    {x : δ → MStateT σ m α} {s : δ → σ} {f : α → MStateT σ m β}
    (hx : Measurable fun d ↦ (x d).run (s d))
    (hf : Measurable fun p : α × σ ↦ (f p.1).run p.2) :
    Measurable (fun d ↦ (x d >>=ₘ f).run (s d)) := by
  simp only [run_mBind]
  fun_prop

@[fun_prop] theorem measurable_set : Measurable (MStateT.set : σ → MStateT σ m PUnit) := by
  fun_prop [MStateT.set]

@[fun_prop] theorem measurable_modifyGet :
    Measurable (MStateT.modifyGet : (σ → α × σ) → MStateT σ m α) := by
  fun_prop [MStateT.modifyGet]

@[fun_prop] theorem measurable_modify :
    Measurable (MStateT.modify : (σ → σ) → MStateT σ m PUnit) := by
  fun_prop [MStateT.modify]

@[fun_prop] theorem measurable_lift : Measurable (MStateT.lift : m α → MStateT σ m α) := by
  fun_prop [MStateT.lift]

@[fun_prop] theorem measurable_mThrow {ε : Type*} [MeasurableSpace ε]
    [MeasurableSpaceMonadExceptOf ε m] (ht : Measurable (mThrowThe ε : ε → m α)) :
    Measurable (mThrow : ε → MStateT σ m α) :=
  measurable_lift.comp ht

@[fun_prop] theorem measurable_mMonadLift :
    Measurable (mMonadLift : m α → MStateT σ m α) :=
  measurable_lift

instance [Countable σ] [MeasurableSingletonClass σ] :
    LawfulMeasurableSpaceMonad (MStateT σ m) where
  mMap_const := rfl
  id_mMap x := by funext s; exact mBind_mPure (x s)
  measurable_mPure := by fun_prop
  measurable_mBind := by fun_prop
  mBind_mPure_comp _ _ := rfl
  mPure_mBind a f hf := by ext s; simp (disch := fun_prop)
  mBind_assoc x f g hf hg := by ext s; simp (disch := fun_prop)

@[simp] theorem run_mRestoreM (x : mStM m (MStateT σ m) α) (s : σ) :
    MStateT.run (mRestoreM x) s = mPure x := by
  simp (disch := fun_prop) [mRestoreM, MeasurableSpaceMonadControl.mRestoreM]

@[simp] theorem run_mLiftWith
    (f : ({β : Type u} → [MeasurableSpace β] → MStateT σ m β → m (mStM m (MStateT σ m) β)) →
      m α) (s : σ) :
    MStateT.run (mLiftWith (m := m) f) s = (·, s) <$>ₘ (f fun x ↦ x.run s) :=
  mBind_mPure_comp measurable_prodMk_right _

@[simp] theorem run_mControlAt
    (f : ({β : Type u} → [MeasurableSpace β] → MStateT σ m β → m (mStM m (MStateT σ m) β)) →
      m (mStM m (MStateT σ m) α)) (s : σ) :
    MStateT.run (mControlAt m f) s = f fun x ↦ x.run s := by
  simp (disch := fun_prop) [mControlAt]

@[simp] theorem run_mControl
    (f : ({β : Type u} → [MeasurableSpace β] → MStateT σ m β → m (mStM m (MStateT σ m) β)) →
      m (mStM m (MStateT σ m) α)) (s : σ) :
    MStateT.run (mControl (m := m) f) s = f fun x ↦ x.run s :=
  run_mControlAt f s

instance [MeasurableSpaceMonadAttach m] [WeaklyLawfulMeasurableSpaceMonadAttach m] :
    WeaklyLawfulMeasurableSpaceMonadAttach (MStateT σ m) where
  mMap_mAttach {α} _ {x} := by
    ext s
    simp only [run_mMap _ _ _ measurable_subtypeVal, MeasurableSpaceMonadAttach.mAttach, run_mk]
    rw [mMap_mMap _ (by fun_prop) (by fun_prop)]
    exact WeaklyLawfulMeasurableSpaceMonadAttach.mMap_mAttach

instance [MeasurableSpaceMonadAttach m] [LawfulMeasurableSpaceMonadAttach m] :
    LawfulMeasurableSpaceMonadAttach (MStateT σ m) where
  canReturn_mMap_imp {α} _ {P x a} := by
    rintro ⟨s, s', h⟩
    rw [run_mMap _ _ _ measurable_subtypeVal] at h
    obtain ⟨b, _, hb⟩ := LawfulMeasurableSpaceMonadAttach.canReturn_mMap_imp' (by fun_prop) h
    cases hb
    exact b.1.property

instance : LawfulMeasurableSpaceMonadLiftT MId (MStateT σ m) where
  measurable_mMonadLift := by fun_prop
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind x f hf := by
    ext s
    simp (disch := fun_prop) [mMonadLift]

variable [LawfulBindProd m σ]

@[grind =] theorem run_mBind_lift (x : m α) (f : α → MStateT σ m β) (s : σ)
    (hf : Measurable f) :
    (MStateT.lift x >>=ₘ f).run s = x >>=ₘ fun a ↦ (f a).run s := by
  rw [run_mBind, run_lift, mBind_mPure_comp measurable_prodMk_right,
    mBind_mMap_prodMk x s _ (measurable_iff.mp hf)]

instance : LawfulMeasurableSpaceMonadLift m (MStateT σ m) where
  measurable_mMonadLift {_} _ := measurable_lift
  mMonadLift_mPure a := by
    ext s
    simp (disch := fun_prop) [MeasurableSpaceMonadLift.mMonadLift]
  mMonadLift_mBind x f hf := by
    ext s
    simp (disch := fun_prop) [MeasurableSpaceMonadLift.mMonadLift, run_mBind_lift x]

section

variable {σ : Type (max u w)} [MeasurableSpace σ] {τ : Type w} [MeasurableSpace τ]
  {m : (α : Type (max u w)) → [MeasurableSpace α] → Type v}
  {α β : Type (max u w)} [MeasurableSpace α] [MeasurableSpace β]
  (e : σ ≃ᵐ τ)

section

variable [MeasurableSpaceFunctor m]

/--
Interpret the function `x : τ → m (α × τ)` as an element of `MStateT σ m α`.
Given an initial state `s : σ`, run `x (encode s)` and apply `decode` to the final state.
-/
@[inline] def mkWith (encode : σ → τ) (decode : τ → σ) (x : τ → m (α × τ)) : MStateT σ m α :=
  mk fun s ↦ (fun p ↦ (p.1, decode p.2)) <$>ₘ x (encode s)

/--
Interpret the action `x : MStateT σ m α` as a function `τ → m (α × τ)`.
Given an initial state `s : τ`, run `x` from `decode s` and apply `encode` to the final state.
-/
@[inline] def runWith (encode : σ → τ) (decode : τ → σ) (x : MStateT σ m α) (s : τ) : m (α × τ) :=
  (fun p ↦ (p.1, encode p.2)) <$>ₘ x.run (decode s)

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceFunctor m]

@[simp] theorem runWith_mkWith (x : τ → m (α × τ)) (s : τ) :
    runWith e e.symm (mkWith e e.symm x) s = x s := by
  simp (disch := fun_prop) [runWith, mkWith]

@[simp] theorem mkWith_runWith (x : MStateT σ m α) :
    mkWith e e.symm (runWith e e.symm x) = x := by
  ext s
  simp (disch := fun_prop) [runWith, mkWith]

theorem run'_eq_runWith (x : MStateT σ m α) (s : τ) :
    x.run' (e.symm s) = (·.1) <$>ₘ runWith e e.symm x s := by
  simp (disch := fun_prop) [runWith]

@[fun_prop] theorem measurable_mkWith (encode : σ → τ) {decode : τ → σ}
    (hd : Measurable decode) :
    Measurable (mkWith encode decode : (τ → m (α × τ)) → MStateT σ m α) := by
  fun_prop [mkWith]

@[fun_prop] theorem measurable_runWith_apply {encode : σ → τ} (decode : τ → σ)
    (s : τ) (he : Measurable encode) :
    Measurable (fun x : MStateT σ m α ↦ runWith encode decode x s) := by
  fun_prop [runWith]

@[fun_prop] theorem measurable_runWith [Countable τ] [MeasurableSingletonClass τ]
    {encode : σ → τ} (decode : τ → σ) (he : Measurable encode) :
    Measurable (fun p : MStateT σ m α × τ ↦ runWith encode decode p.1 p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_runWith_apply decode s he

end

variable [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [LawfulMeasurableSpaceMonad m]

@[simp] theorem runWith_mPure (a : α) (s : τ) :
    runWith e e.symm (mPure a : MStateT σ m α) s = mPure (a, s) := by
  simp (disch := fun_prop) [runWith]

@[simp] theorem mkWith_mPure (a : α) :
    (mkWith e e.symm (fun s ↦ mPure (a, s)) : MStateT σ m α) = mPure a := by
  ext s
  simp (disch := fun_prop) [mkWith]

@[simp] theorem mkWith_mBind (x : τ → m (α × τ)) (f : α → τ → m (β × τ))
    (hf : Measurable fun p : α × τ ↦ f p.1 p.2) :
    mkWith e e.symm (fun s ↦ x s >>=ₘ fun p ↦ f p.1 p.2) =
      mkWith e e.symm x >>=ₘ fun a ↦ mkWith e e.symm (f a) := by
  ext s
  simp (disch := fun_prop) [mkWith]

@[simp] theorem runWith_mBind (x : MStateT σ m α) (f : α → MStateT σ m β) (s : τ)
    (hf : Measurable fun p : α × τ ↦ runWith e e.symm (f p.1) p.2) :
    runWith e e.symm (x >>=ₘ f) s =
      runWith e e.symm x s >>=ₘ fun p ↦ runWith e e.symm (f p.1) p.2 := by
  have h := mkWith_mBind e (runWith e e.symm x) (fun a ↦ runWith e e.symm (f a)) hf
  simp only [mkWith_runWith] at h
  rw [← h, runWith_mkWith]

@[simp] theorem runWith_mMap (f : α → β) (x : MStateT σ m α) (s : τ) (hf : Measurable f) :
    runWith e e.symm (f <$>ₘ x) s = (fun p ↦ (f p.1, p.2)) <$>ₘ runWith e e.symm x s := by
  simp (disch := fun_prop) [runWith]

@[simp] theorem runWith_mMonadLift
    {n : (γ : Type (max u w)) → [MeasurableSpace γ] → Type*}
    [MeasurableSpaceMonadLiftT n m] (x : n α) (s : τ) :
    runWith e e.symm (mMonadLift x : MStateT σ m α) s =
      (mMonadLift x : m α) >>=ₘ fun a ↦ mPure (a, s) := by
  simp (disch := fun_prop) [runWith]

end

end MStateT

/--
Executes an action from a measurable space monad with added state. Given an initial state, it
returns a value paired with the final state.
-/
@[simp] abbrev MStateM.run {σ α : Type u} [MeasurableSpace σ] [MeasurableSpace α]
    (x : MStateM σ α) (s : σ) : α × σ :=
  (MStateT.run x s).run

/--
Executes an action from a measurable space monad with added state. Given an initial state, it
returns a value, discarding the final state.
-/
@[simp] abbrev MStateM.run' {σ α : Type u} [MeasurableSpace σ] [MeasurableSpace α]
    (x : MStateM σ α) (s : σ) : α :=
  (MStateT.run' x s).run

namespace MStateT

variable {σ : Type u} [MeasurableSpace σ] {m : Type u → Type v}

instance [Monad m] : MeasurableSpaceLoop (MStateT σ (Monad.toMeasurableSpaceMonad m)) where
  mRepeatM := repeatM (m := StateT σ m)

instance [Monad m] [Lean.Order.MonadTail m]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (Monad.toMeasurableSpaceMonad m γ)] :
    LawfulMeasurableSpaceLoop (MStateT σ (Monad.toMeasurableSpaceMonad m)) where
  mRepeatM_eq _ _ a := repeatM.Internal.eq_of_monadTail (m := StateT σ m) a

end MStateT

end MeasureTheory
