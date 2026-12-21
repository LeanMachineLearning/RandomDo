/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Control/Except.lean`
* `Init/Control/Lawful/Instances.lean`
* `Init/Control/Lawful/MonadAttach/Instances.lean`
* `Init/Control/Lawful/MonadLift/Instances.lean`

Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jared Roesch, Sebastian Ullrich

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro

Copyright (c) 2025 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Paul Reichert

Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module

public import RandomDo.MeasurableSpaceMonad.Attach
public import RandomDo.MeasurableSpaceMonad.Except
public import RandomDo.MeasurableSpaceMonad.ForIn

import RandomDo.RDo.Core

/-!
# Measurable space exception monads

This file defines the measurable space monad `MExcept` and the measurable space monad
transformer `MExceptT` which are the measurable space analogues of `Except` and `ExceptT`
respectively.

## Main definitions

* `MExcept ε`: a measurable space monad with exceptions of type `ε`.
* `MExceptT ε m`: a measurable space monad transformer with exceptions of type `ε` and base
  measurable space monad `m`.
* `MExceptT.run`: run an action in the base monad, returning either an exception or a value.
-/

@[expose] public section

namespace MeasureTheory

universe u v w

/-- A measurable space monad with exceptions of type `ε`. Analogue of core's `Except`. -/
abbrev MExcept (ε : Type u) := Monad.toMeasurableSpaceMonad (Except ε)

instance {ε α : Type*} [MeasurableSpace ε] [MeasurableSpace α] :
    MeasurableSpace (MExcept ε α) :=
  inferInstanceAs (MeasurableSpace (Except ε α))

namespace MExcept

variable {ε : Type u} {α β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- View an `MExcept ε α` as an `Except ε α`. -/
@[always_inline, inline] def toExcept (x : MExcept ε α) : Except ε α := x

@[simp, grind =] theorem toExcept_mPure (a : α) : (mPure a : MExcept ε α).toExcept = .ok a := rfl

@[simp, grind =] theorem toExcept_mThrow (e : ε) :
    (mThrow e : MExcept ε α).toExcept = .error e := rfl

@[simp, grind =] theorem toExcept_mBind (x : MExcept ε α) (f : α → MExcept ε β) :
    (x >>=ₘ f).toExcept = x.toExcept >>= fun a ↦ (f a).toExcept := rfl

@[simp, grind =] theorem toExcept_mMap (f : α → β) (x : MExcept ε α) :
    (f <$>ₘ x).toExcept = x.toExcept.map f := rfl

variable [MeasurableSpace ε]

@[fun_prop] theorem measurable_toExcept :
    Measurable (toExcept : MExcept ε α → Except ε α) := measurable_id

@[fun_prop] theorem measurable_mThrow : Measurable (mThrow : ε → MExcept ε α) :=
  measurable_except_error

@[fun_prop] theorem measurable_mTryCatch {h : ε → MExcept ε α} (hh : Measurable h) :
    Measurable (fun x ↦ mTryCatch x h) :=
  measurable_fun_except hh measurable_except_ok

@[fun_prop] theorem measurable_orElse {δ : Type*} [MeasurableSpace δ]
    {x y : δ → MExcept ε α} (hx : Measurable x) (hy : Measurable y) :
    Measurable fun a ↦ x a <|> y a :=
  Measurable.congr (f := fun a ↦ if (x a).toExcept.toBool then x a else y a)
    (by measurability) fun a ↦ by cases x a <;> rfl

end MExcept

/-- Adds exceptions of type `ε` to a measurable space monad `m`. Analogue of core's `ExceptT`. -/
@[implicit_reducible] def MExceptT (ε : Type u) [MeasurableSpace ε]
    (m : (α : Type u) → [MeasurableSpace α] → Type v) (α : Type u) [MeasurableSpace α] : Type v :=
  m (Except ε α)

variable {ε α β : Type u} [MeasurableSpace ε] [MeasurableSpace α] [MeasurableSpace β]
  {m : (γ : Type u) → [MeasurableSpace γ] → Type v}

namespace MExceptT

/--
Use a monadic action that may return an exception's value as an action in the transformed monad that
may throw the corresponding exception.

This is the inverse of `MExceptT.run`. Analogue of core's `ExceptT.mk`.
-/
@[always_inline, inline] def mk (x : m (Except ε α)) : MExceptT ε m α := x

/--
Use a monadic action that may throw an exception as an action that may return an exception's value.

This is the inverse of `MExceptT.mk`. Analogue of core's `ExceptT.run`.
-/
@[always_inline, inline] def run (x : MExceptT ε m α) : m (Except ε α) := x

section

variable [MeasurableSpaceMonad m]

/--
Use a monadic action that may throw an exception by providing explicit success and failure
continuations. Analogue of core's `ExceptT.runK`.
-/
@[always_inline, inline] def runK (x : MExceptT ε m α) (ok : α → m β) (error : ε → m β) : m β :=
  x.run >>=ₘ (·.casesOn error ok)

/--
Returns the value of a computation, forgetting whether it was an exception or a success.

This corresponds to early return. Analogue of core's `ExceptT.runCatch`.
-/
@[always_inline, inline] def runCatch (x : MExceptT α m α) : m α :=
  x.runK mPure mPure

/-- Returns the value `a` without throwing exceptions or having any other effect.
Analogue of core's `ExceptT.pure`. -/
@[always_inline, inline] protected def mPure (a : α) : MExceptT ε m α :=
  MExceptT.mk <| mPure (Except.ok a)

/--
Handles exceptions thrown by an action that can have no effects _other_ than throwing exceptions.
Analogue of core's `ExceptT.bindCont`.
-/
@[always_inline, inline] protected def mBindCont (f : α → MExceptT ε m β) :
    Except ε α → m (Except ε β)
  | .ok a => f a
  | .error e => mPure (.error e)

/-- Sequences two actions that may throw exceptions. Typically used via `rdo`-notation or the
`>>=ₘ` operator. Analogue of core's `ExceptT.bind`. -/
@[always_inline, inline] protected def mBind (ma : MExceptT ε m α) (f : α → MExceptT ε m β) :
    MExceptT ε m β :=
  MExceptT.mk <| ma >>=ₘ MExceptT.mBindCont f

/-- Transforms a successful computation's value using `f`. Typically used via the `<$>ₘ` operator.
Analogue of core's `ExceptT.map`. -/
@[always_inline, inline] protected def mMap (f : α → β) (x : MExceptT ε m α) : MExceptT ε m β :=
  MExceptT.mk <| x >>=ₘ fun a ↦ match a with
    | .ok a => mPure (.ok (f a))
    | .error e => mPure (.error e)

/-- Runs a computation from an underlying monad in the transformed monad with exceptions.
Analogue of core's `ExceptT.lift`. -/
@[always_inline, inline] protected def lift (t : m α) : MExceptT ε m α :=
  MExceptT.mk <| Except.ok <$>ₘ t

@[always_inline]
instance : MeasurableSpaceMonadLift (MExcept ε) (MExceptT ε m) where
  mMonadLift e := MExceptT.mk <| mPure e.toExcept

instance : MeasurableSpaceMonadLift m (MExceptT ε m) := ⟨MExceptT.lift⟩

/-- Handles exceptions produced in the `MExceptT ε` transformer.
Analogue of core's `ExceptT.tryCatch`. -/
@[always_inline, inline]
protected def mTryCatch (ma : MExceptT ε m α) (handle : ε → MExceptT ε m α) :
    MExceptT ε m α :=
  MExceptT.mk <| ma >>=ₘ fun res ↦ match res with
    | .ok a => mPure (.ok a)
    | .error e => handle e

instance : MeasurableSpaceMonadFunctor m (MExceptT ε m) := ⟨fun f x ↦ f x⟩

@[always_inline]
instance : MeasurableSpaceMonad (MExceptT ε m) where
  mPure := MExceptT.mPure
  mBind := MExceptT.mBind
  mMap := MExceptT.mMap

/--
Transforms exceptions using the function `f`.

This is the `MExceptT` version of `Except.mapError`. Analogue of core's `ExceptT.adapt`.
-/
@[always_inline, inline] protected def adapt {ε' : Type u} [MeasurableSpace ε'] (f : ε → ε') :
    MExceptT ε m α → MExceptT ε' m α :=
  fun x ↦ MExceptT.mk <| Except.mapError f <$>ₘ x

end

end MExceptT

@[always_inline]
instance (m : (α : Type u) → [MeasurableSpace α] → Type v) (ε₁ : Type w) (ε₂ : Type u)
    [MeasurableSpace ε₂] [MeasurableSpaceMonadExceptOf ε₁ m] :
    MeasurableSpaceMonadExceptOf ε₁ (MExceptT ε₂ m) where
  mThrow e := MExceptT.mk <| mThrowThe ε₁ e
  mTryCatch x handle := MExceptT.mk <| mTryCatchThe ε₁ x handle

@[always_inline]
instance (m : (α : Type u) → [MeasurableSpace α] → Type v) (ε : Type u)
    [MeasurableSpace ε] [MeasurableSpaceMonad m] :
    MeasurableSpaceMonadExceptOf ε (MExceptT ε m) where
  mThrow e := MExceptT.mk <| mPure (.error e)
  mTryCatch := MExceptT.mTryCatch

instance [MeasurableSpaceMonad m] [Inhabited ε] : Inhabited (MExceptT ε m α) where
  default := mThrow default

instance [MeasurableSpaceMonad m] : MeasurableSpaceMonadControl m (MExceptT ε m) where
  mStM := Except ε
  instMeasurableSpace α := inferInstanceAs (MeasurableSpace (Except ε α))
  mLiftWith f := mLiftM <| f fun x ↦ x.run
  mRestoreM x := x

set_option backward.match.sparseCases false in
@[always_inline]
instance MExceptT.finally [MeasurableSpaceMonadFinally m] [MeasurableSpaceMonad m] :
    MeasurableSpaceMonadFinally (MExceptT ε m) where
  mTryFinally' x h := MExceptT.mk <| rdo
    let r ← mTryFinally' x fun e? ↦ match e? with
      | some (.ok a) => h (some a)
      | _ => h none
    match r with
    | (.ok a, .ok b) => mPure (.ok (a, b))
    | (_, .error e) => mPure (.error e)  -- The finalizer's error takes precedence.
    | (.error e, _) => mPure (.error e)

instance [MeasurableSpaceMonad m] [MeasurableSpaceMonadAttach m] :
    MeasurableSpaceMonadAttach (MExceptT ε m) where
  CanReturn x a := MeasurableSpaceMonadAttach.CanReturn x.run (.ok a)
  mAttach x := MExceptT.mk <|
    (fun ⟨a, h⟩ ↦ match a with
      | .ok a => .ok ⟨a, h⟩
      | .error e => .error e) <$>ₘ MeasurableSpaceMonadAttach.mAttach x.run

namespace MExceptT

@[ext, grind ext] theorem ext {x y : MExceptT ε m α} (h : x.run = y.run) : x = y := h

@[simp, grind =] theorem run_mk (x : m (Except ε α)) : (mk x).run = x := rfl

instance [MeasurableSpace (m (Except ε α))] : MeasurableSpace (MExceptT ε m α) :=
  inferInstanceAs (MeasurableSpace (m (Except ε α)))

@[fun_prop] theorem measurable_mk [MeasurableSpace (m (Except ε α))] :
    Measurable (mk : m (Except ε α) → MExceptT ε m α) := measurable_id

@[fun_prop] theorem measurable_run [MeasurableSpace (m (Except ε α))] :
    Measurable (run : MExceptT ε m α → m (Except ε α)) := measurable_id

-- Quantify over the result type so that `fun_prop` peels off one transformer at a time.
-- At `m (Except ε α)` alone, the same rule would match again by definitional equality.
@[fun_prop] theorem measurable_mTryCatchThe_of_base {δ : Type w} [MeasurableSpace δ]
    [MeasurableSpaceMonadExceptOf δ m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
    {h : δ → MExceptT ε m α} (hh : Measurable h)
    (hc : ∀ {β} [MeasurableSpace β] {g : δ → m β}, Measurable g →
      Measurable (fun x ↦ mTryCatchThe δ x g)) :
    Measurable (fun x ↦ mTryCatchThe δ x h) :=
  hc (measurable_run.comp hh)

@[simp, grind =] theorem run_mMonadMap {n : (γ : Type u) → [MeasurableSpace γ] → Type w}
    [MeasurableSpaceMonadFunctorT n m] (f : {β : Type u} → [MeasurableSpace β] → n β → n β)
    (x : MExceptT ε m α) :
    (mMonadMap @f x : MExceptT ε m α).run = mMonadMap @f x.run := rfl

variable [MeasurableSpaceMonad m]

@[simp, grind =] theorem run_mPure (a : α) :
    (mPure a : MExceptT ε m α).run = mPure (.ok a) := rfl

@[simp, grind =] theorem run_lift (x : m α) :
    (MExceptT.lift x : MExceptT ε m α).run = Except.ok <$>ₘ x := rfl

@[simp, grind =] theorem run_mThrow {e : ε} :
    (mThrow e : MExceptT ε m β).run = mPure (.error e) := rfl

section

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceMonad m]

@[fun_prop] theorem measurable_mBindCont {f : α → MExceptT ε m β} (hf : Measurable f) :
    Measurable (MExceptT.mBindCont f) := by
  fun_prop [MExceptT.mBindCont]

@[fun_prop] theorem measurable_runK {ok : α → m β} {error : ε → m β}
    (hok : Measurable ok) (he : Measurable error) :
    Measurable (fun x : MExceptT ε m α ↦ x.runK ok error) := by
  fun_prop [runK]

@[fun_prop] theorem measurable_runCatch : Measurable (runCatch : MExceptT α m α → m α) := by
  fun_prop [runCatch]

@[fun_prop] theorem measurable_lift : Measurable (MExceptT.lift : m α → MExceptT ε m α) := by
  fun_prop [MExceptT.lift]

@[fun_prop] theorem measurable_adapt {ε' : Type u} [MeasurableSpace ε'] {f : ε → ε'}
    (hf : Measurable f) : Measurable (MExceptT.adapt f : MExceptT ε m α → MExceptT ε' m α) := by
  fun_prop [MExceptT.adapt]

@[fun_prop] theorem measurable_mThrow : Measurable (mThrow : ε → MExceptT ε m α) := by
  fun_prop [mThrow, MeasurableSpaceMonadExceptOf.mThrow]

@[fun_prop] theorem measurable_mTryCatch {h : ε → MExceptT ε m α} (hh : Measurable h) :
    Measurable (fun x : MExceptT ε m α ↦ mTryCatch x h) := by
  fun_prop [mTryCatch, MeasurableSpaceMonadExceptOf.mTryCatch, MExceptT.mTryCatch]

@[simp, grind =] theorem run_mBind_lift (x : m α) (f : α → MExceptT ε m β) (hf : Measurable f) :
    (MExceptT.lift x >>=ₘ f).run = x >>=ₘ fun a ↦ (f a).run :=
  mBind_mMap_left (by fun_prop) x (by fun_prop)

@[simp, grind =] theorem mBind_mThrow {e : ε} (f : α → MExceptT ε m β) (hf : Measurable f) :
    (mThrow e >>=ₘ f) = mThrow e :=
  ext (mPure_mBind (.error e) (measurable_mBindCont hf))

end

@[grind =] theorem run_mBind (x : MExceptT ε m α) (f : α → MExceptT ε m β) :
    (x >>=ₘ f).run = x.run >>=ₘ fun
      | .ok a => (f a).run
      | .error e => mPure (.error e) := rfl

section

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceMonad m]

@[simp, grind =] theorem lift_mPure (a : α) :
    MExceptT.lift (mPure a) = (mPure a : MExceptT ε m α) :=
  ext (mMap_mPure measurable_except_ok a)

@[simp, grind =] theorem run_mMap (f : α → β) (x : MExceptT ε m α) (hf : Measurable f) :
    (f <$>ₘ x).run = Except.map f <$>ₘ x.run := by
  rw [← mBind_mPure_comp hf.exceptMap]
  exact MeasurableSpaceBind.mBind_congr fun a ↦ by cases a <;> rfl

end

protected theorem mBind_mPure_comp (f : α → β) (x : MExceptT ε m α) :
    x >>=ₘ mPure ∘ f = f <$>ₘ x := rfl

@[simp] theorem run_mRestoreM (x : mStM m (MExceptT ε m) α) :
    MExceptT.run (mRestoreM x) = mPure x := rfl

@[simp] theorem run_mLiftWith
    (f : ({β : Type u} → [MeasurableSpace β] → MExceptT ε m β → m (mStM m (MExceptT ε m) β)) →
      m α) :
    MExceptT.run (mLiftWith (m := m) f) = Except.ok <$>ₘ (f fun x ↦ x.run) := rfl

section

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceMonad m]

instance : LawfulMeasurableSpaceMonad (MExceptT ε m) where
  mMap_const := rfl
  id_mMap x := by ext; simp (disch := fun_prop)
  measurable_mPure := by
    simp only [mPure]
    fun_prop [MExceptT.mPure]
  measurable_mBind := by
    simp only [mBind, MExceptT]
    fun_prop [MExceptT.mBind]
  mBind_mPure_comp _ := MExceptT.mBind_mPure_comp _
  mPure_mBind a f hf := ext (mPure_mBind (.ok a) (measurable_mBindCont hf))
  mBind_assoc x f g hf hg := by
    apply ext
    simp (disch := fun_prop) only [run_mBind, mBind_assoc]
    apply MeasurableSpaceBind.mBind_congr
    intro a
    cases a <;> simp (disch := fun_prop)

@[simp] theorem run_mControlAt
    (f : ({β : Type u} → [MeasurableSpace β] → MExceptT ε m β → m (mStM m (MExceptT ε m) β)) →
      m (mStM m (MExceptT ε m) α)) :
    MExceptT.run (mControlAt m f) = f fun x ↦ x.run := by
  simp (disch := fun_prop) [mControlAt, run_mBind]

@[simp] theorem run_mControl
    (f : ({β : Type u} → [MeasurableSpace β] → MExceptT ε m β → m (mStM m (MExceptT ε m) β)) →
      m (mStM m (MExceptT ε m) α)) :
    MExceptT.run (mControl (m := m) f) = f fun x ↦ x.run :=
  run_mControlAt f

instance [MeasurableSpaceMonadAttach m] [WeaklyLawfulMeasurableSpaceMonadAttach m] :
    WeaklyLawfulMeasurableSpaceMonadAttach (MExceptT ε m) where
  mMap_mAttach {α} _ {x} := by
    ext
    simp (disch := fun_prop) only [MeasurableSpaceMonadAttach.mAttach, run_mMap, run_mk, mMap_mMap]
    refine Eq.trans ?_ WeaklyLawfulMeasurableSpaceMonadAttach.mMap_mAttach
    exact MeasurableSpaceFunctor.mMap_congr fun ⟨a, _⟩ ↦ by cases a <;> rfl

instance [MeasurableSpaceMonadAttach m] [LawfulMeasurableSpaceMonadAttach m] :
    LawfulMeasurableSpaceMonadAttach (MExceptT ε m) where
  canReturn_mMap_imp {α} _ {P x a} h := by
    simp (disch := fun_prop) only [MeasurableSpaceMonadAttach.CanReturn, run_mMap] at h
    rcases LawfulMeasurableSpaceMonadAttach.canReturn_mMap_imp' (by fun_prop) h with
      ⟨_ | b, _, hb⟩ <;> cases hb
    exact b.property

@[simp] theorem mMap_mThrow (f : α → β) (e : ε) (hf : Measurable f) :
    f <$>ₘ (mThrow e : MExceptT ε m α) = mThrow e := by
  rw [← MeasureTheory.mBind_mPure_comp hf, mBind_mThrow _ (by fun_prop)]

end

@[simp, grind =] theorem run_adapt {ε' : Type u} [MeasurableSpace ε'] (f : ε → ε')
    (x : MExceptT ε m α) :
    (MExceptT.adapt f x).run = Except.mapError f <$>ₘ x.run := rfl

theorem run_mTryCatch (x : MExceptT ε m α) (h : ε → MExceptT ε m α) :
    (mTryCatch x h).run = (rdo
      let r ← x.run
      match r with
      | .ok a => mPure (.ok a)
      | .error e => (h e).run) := rfl

@[simp, grind =] theorem run_mLiftM {n : (γ : Type u) → [MeasurableSpace γ] → Type w}
    [MeasurableSpaceMonadLiftT n m] (x : n α) :
    (mLiftM x : MExceptT ε m α).run = Except.ok <$>ₘ (mLiftM x : m α) := rfl

@[simp] theorem run_mLiftM_mExcept (x : MExcept ε α) :
    (mLiftM x : MExceptT ε m α).run = mPure x.toExcept := rfl

theorem run_orElse (x y : MExceptT ε m α) :
    (x <|> y).run = (rdo
      let r ← x.run
      match r with
      | .ok a => mPure (.ok a)
      | .error _ => y.run) := rfl

end MExceptT

instance {ε : Type*} [MeasurableSpace ε] : LawfulMeasurableSpaceMonad (MExcept ε) :=
  .ofLawfulMonad (Except ε) (fun {_} _ ↦ measurable_except_ok)
    (fun {_ _} _ _ _ hf ↦ measurable_fun_except measurable_except_error hf)

namespace MExceptT

section

variable [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [LawfulMeasurableSpaceMonad m]

@[simp] theorem lift_mBind (x : m α) (f : α → m β) (hf : Measurable f) :
    MExceptT.lift (ε := ε) (x >>=ₘ f) = MExceptT.lift x >>=ₘ fun a ↦ MExceptT.lift (f a) := by
  ext
  simp (disch := fun_prop)

instance : LawfulMeasurableSpaceMonadLift m (MExceptT ε m) where
  measurable_mMonadLift {_} _ := measurable_lift
  mMonadLift_mPure := lift_mPure
  mMonadLift_mBind := lift_mBind

instance : LawfulMeasurableSpaceMonadLift (MExcept ε) (MExceptT ε m) where
  measurable_mMonadLift := by fun_prop [MeasurableSpaceMonadLift.mMonadLift]
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind x f hf := by
    ext
    simp (disch := fun_prop) [run_mBind, MeasurableSpaceMonadLift.mMonadLift]
    cases x <;> rfl

end

/--
Converts the result of a loop step in `MExceptT` to the form expected by the base monad's
`mRepeatM`, treating exceptions as loop exits.
-/
@[always_inline, inline] protected def mRepeatMStep {ε α β : Type u} :
    Except ε (α ⊕ β) → α ⊕ Except ε β
  | .ok (.inl a) => .inl a
  | .ok (.inr b) => .inr (.ok b)
  | .error e => .inr (.error e)

@[fun_prop] theorem measurable_mRepeatMStep :
    Measurable (MExceptT.mRepeatMStep (ε := ε) (α := α) (β := β)) :=
  measurable_fun_except (measurable_inr.comp measurable_except_error)
    (measurable_fun_sum measurable_inl (measurable_inr.comp measurable_except_ok))

@[always_inline, inline]
instance [MeasurableSpaceFunctor m] [MeasurableSpaceLoop m] :
    MeasurableSpaceLoop (MExceptT ε m) where
  mRepeatM f a := mk (mRepeatM (fun i ↦ MExceptT.mRepeatMStep <$>ₘ (f i).run) a)

theorem run_mRepeatM [MeasurableSpaceFunctor m] [MeasurableSpaceLoop m] [Nonempty β]
    (f : α → MExceptT ε m (α ⊕ β)) (a : α) :
    (mRepeatM f a).run = mRepeatM (fun i ↦ MExceptT.mRepeatMStep <$>ₘ (f i).run) a := rfl

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]

theorem run_mRepeatM_body [MeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad m]
    (f : α → MExceptT ε m (α ⊕ β)) (recur : α → MExceptT ε m β) (a : α)
    (hrecur : Measurable recur) :
    (mRepeatM.body f recur a).run =
      mRepeatM.body (fun i ↦ MExceptT.mRepeatMStep <$>ₘ (f i).run) (fun i ↦ (recur i).run) a := by
  rw [mRepeatM.body, run_mBind, mRepeatM.body,
    mBind_mMap_left measurable_mRepeatMStep _ (by fun_prop)]
  apply MeasurableSpaceBind.mBind_congr
  rintro (_ | (a | b)) <;> rfl

instance [MeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad m]
    [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m] :
    LawfulMeasurableSpaceLoop (MExceptT ε m) where
  mRepeatM_eq hf hloop a := by
    apply ext
    rw [run_mRepeatM_body _ _ _ hloop, run_mRepeatM]
    exact LawfulMeasurableSpaceLoop.mRepeatM_eq (by fun_prop) (by fun_prop) a

end MExceptT

end MeasureTheory
