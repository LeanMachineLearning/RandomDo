/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.State
public import RandomDo.MeasurableSpaceMonad.ForIn

/-!
# Pseudorandom sampling monads

This file defines the `PseudoRandT` measurable space monad for specifying samplers for `rdo`
programs. It is simply defined as a wrapper around a `MStateT` monad with a tag
`PseudoRandT tag σ m := MStateT (ULift σ) m`, where the tag is used as an identifier for a specific
implimentation of samplers which are defined by providing instances such as `HasBernoulli`
or `HasUniform`. The tag ensures that different samplers can share the same underlying state
type but have different sampler instances.

As in mathlib’s `RandGT`, `ULift` allows the state to be used with result types in larger
universes. The public runners and state conversions use ordinary state values.

## Main definitions

* `PseudoRandT tag σ m`: a pseudorandom generator with state `σ` and base monad `m`.
* `PseudoRandM tag σ`: a pure pseudorandom generator with state `σ`.
* `ofState`, `toState`: convert between generators and functions on their state.
* `run`, `run'`: run from an initial state, returning the result with or without the final state.
* `runWithSeed`: initialize a generator from a seed and return only the result.

-/

@[expose] public section

namespace MeasureTheory

universe u v w

/-- A measurable space state monad transformer with sampling instances selected by `tag`. -/
def PseudoRandT (_tag : Type) (σ : Type w) (m : Type (max u w) → Type v)
    (α : Type (max u w)) [MeasurableSpace α] : Type (max u v w) := MStateT (ULift.{u} σ) m α

/-- A pure measurable space state monad with sampling instances selected by `tag`. -/
abbrev PseudoRandM (tag : Type) (σ : Type w) := PseudoRandT tag σ Id

variable {tag : Type} {σ : Type w} {m : Type (max u w) → Type v}

instance [Monad m] : MeasurableSpaceMonad (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonad (MStateT (ULift.{u} σ) m))

instance {α : Type (max u w)} [MeasurableSpace α] [MeasurableSpace (MStateT (ULift.{u} σ) m α)] :
    MeasurableSpace (PseudoRandT tag σ m α) :=
  inferInstanceAs (MeasurableSpace (MStateT (ULift.{u} σ) m α))

instance [Monad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (MStateT (ULift.{u} σ) m α)]
    [LawfulMeasurableSpaceMonad (MStateT (ULift.{u} σ) m)] :
    LawfulMeasurableSpaceMonad (PseudoRandT tag σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonad (MStateT (ULift.{u} σ) m))

instance [Monad m] : MeasurableSpaceLoop (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceLoop (MStateT (ULift.{u} σ) m))

instance [Monad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (MStateT (ULift.{u} σ) m α)]
    [LawfulMeasurableSpaceLoop (MStateT (ULift.{u} σ) m)] :
    LawfulMeasurableSpaceLoop (PseudoRandT tag σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceLoop (MStateT (ULift.{u} σ) m))

namespace PseudoRandT

section

variable {α β : Type (max u w)} [MeasurableSpace α] [MeasurableSpace β]

namespace Internal

-- These conversions let existing `RandGT` implementations use the lifted state directly.
/-- Wrap an action whose state already has the internal `ULift`. -/
@[inline] def ofState (x : MStateT (ULift.{u} σ) m α) : PseudoRandT tag σ m α := x

/-- Return the underlying action with its lifted state. -/
@[inline] def toState (x : PseudoRandT tag σ m α) : MStateT (ULift.{u} σ) m α := x

@[fun_prop] theorem measurable_ofState [MeasurableSpace (MStateT (ULift.{u} σ) m α)] :
    Measurable (ofState (tag := tag) : MStateT (ULift.{u} σ) m α → PseudoRandT tag σ m α) :=
  measurable_id

@[fun_prop] theorem measurable_toState [MeasurableSpace (MStateT (ULift.{u} σ) m α)] :
    Measurable (toState : PseudoRandT tag σ m α → MStateT (ULift.{u} σ) m α) := measurable_id

@[simp] theorem toState_mPure [Monad m] (a : α) :
    toState (mPure a : PseudoRandT tag σ m α) = mPure a := rfl

@[simp] theorem toState_mBind [Monad m]
    (x : PseudoRandT tag σ m α) (f : α → PseudoRandT tag σ m β) :
    toState (x >>=ₘ f) = toState x >>=ₘ fun a ↦ toState (f a) := rfl

end Internal

-- No separate core analogues: these conversions add or remove the tag and state lift.
/-- Use a stateful computation with ordinary state values in a pseudorandom generator. -/
@[inline] def ofState [Functor m] (x : σ → m (α × σ)) : PseudoRandT tag σ m α :=
  Internal.ofState fun s ↦ (fun p ↦ (p.1, ULift.up p.2)) <$> x s.down

/-- Return the generator as a function of its ordinary state. -/
@[inline] def toState [Functor m] (x : PseudoRandT tag σ m α) : σ → m (α × σ) :=
  fun s ↦ (fun p ↦ (p.1, p.2.down)) <$> MStateT.run (Internal.toState x) ⟨s⟩

/-- Run a pseudorandom generator from an initial state, returning its result and final state. -/
@[inline] def run [Functor m] (x : PseudoRandT tag σ m α) (s : σ) : m (α × σ) :=
  x.toState s

/-- Run a pseudorandom generator from an initial state, returning only its result. -/
@[inline] def run' [Functor m] (x : PseudoRandT tag σ m α) (s : σ) : m α :=
  MStateT.run' (Internal.toState x) ⟨s⟩

/-- Run a pseudorandom generator initialized by `mkState seed`, returning only its result. -/
@[inline] def runWithSeed [Functor m] (mkState : Nat → σ) (seed : Nat)
    (x : PseudoRandT tag σ m α) : m α := x.run' (mkState seed)

@[simp] theorem toState_ofState [Functor m] [LawfulFunctor m] (x : σ → m (α × σ)) :
    (ofState (tag := tag) x).toState = x := by
  funext s
  simp [ofState, toState, Internal.toState, Internal.ofState, MStateT.run, StateT.run,
    Functor.map_map]

@[simp] theorem ofState_toState [Functor m] [LawfulFunctor m]
    (x : PseudoRandT tag σ m α) : ofState x.toState = x := by
  funext s
  simp [ofState, toState, Internal.toState, Internal.ofState, MStateT.run, StateT.run,
    Functor.map_map]

theorem toState_injective [Functor m] [LawfulFunctor m] :
    Function.Injective (toState : PseudoRandT tag σ m α → _) :=
  Function.LeftInverse.injective ofState_toState

@[simp, grind =] theorem run'_eq [Functor m] [LawfulFunctor m]
    (x : PseudoRandT tag σ m α) (s : σ) : x.run' s = (·.1) <$> x.run s := by
  simp [run', run, toState, MStateT.run', StateT.run', Functor.map_map,
    MStateT.run, StateT.run]

@[simp] theorem run_ofState [Functor m] [LawfulFunctor m] (x : σ → m (α × σ)) (s : σ) :
    (ofState (tag := tag) x).run s = x s := by
  simp [run]

@[simp, grind =] theorem run_mPure [Monad m] [LawfulMonad m] (a : α) (s : σ) :
    (mPure a : PseudoRandT tag σ m α).run s = pure (a, s) := by
  simp [run, toState]

@[simp, grind =] theorem run_mBind [Monad m] [LawfulMonad m]
    (x : PseudoRandT tag σ m α) (f : α → PseudoRandT tag σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>= fun p ↦ (f p.1).run p.2 := by
  simp [run, toState, MStateT.run_mBind, ← bind_pure_comp]

@[simp] theorem toState_mPure [Monad m] [LawfulMonad m] (a : α) :
    (mPure a : PseudoRandT tag σ m α).toState = fun s ↦ pure (a, s) := by
  funext s
  exact run_mPure a s

@[simp] theorem toState_mBind [Monad m] [LawfulMonad m]
    (x : PseudoRandT tag σ m α) (f : α → PseudoRandT tag σ m β) :
    (x >>=ₘ f).toState = fun s ↦ x.toState s >>= fun p ↦ (f p.1).toState p.2 := by
  funext s
  exact run_mBind x f s

@[simp] theorem ofState_pure [Monad m] [LawfulMonad m] (a : α) :
    (ofState (fun s ↦ pure (a, s)) : PseudoRandT tag σ m α) = mPure a := by
  rw [← toState_mPure, ofState_toState]

@[simp] theorem ofState_bind [Monad m] [LawfulMonad m]
    (x : σ → m (α × σ)) (f : α → σ → m (β × σ)) :
    (ofState (fun s ↦ x s >>= fun p ↦ f p.1 p.2) : PseudoRandT tag σ m β) =
      ofState x >>=ₘ fun a ↦ ofState (f a) := by
  rw [← ofState_toState (ofState x >>=ₘ fun a ↦ ofState (f a)), toState_mBind]
  simp

instance : MeasurableSpaceMonadLift (MStateT (ULift.{u} σ) m) (PseudoRandT tag σ m) where
  mMonadLift := Internal.ofState

instance [Monad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (MStateT (ULift.{u} σ) m α)] :
    LawfulMeasurableSpaceMonadLift (MStateT (ULift.{u} σ) m) (PseudoRandT tag σ m) where
  measurable_mMonadLift := by
    intros
    exact Internal.measurable_ofState
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind _ _ _ := rfl

theorem Internal.toState_mMonadLift {n : Type (max u w) → Type*} [Monad m]
    [MonadLiftT n m] (x : Monad.toMeasurableSpaceMonad n α) :
    Internal.toState (mMonadLift x : PseudoRandT tag σ m α) = mMonadLift x := rfl

@[simp, grind =] theorem run_mMonadLift {n : Type (max u w) → Type*} [Monad m] [LawfulMonad m]
    [MonadLiftT n m] (x : Monad.toMeasurableSpaceMonad n α) (s : σ) :
    (mMonadLift x : PseudoRandT tag σ m α).run s =
      (monadLift x : m α) >>= fun a ↦ pure (a, s) := by
  simp [run, toState, Internal.toState_mMonadLift, ← bind_pure_comp]

theorem ofState_def [MeasurableSpace σ] [Monad m] [LawfulMonad m] :
    (ofState : (σ → Monad.toMeasurableSpaceMonad m (α × σ)) → PseudoRandT tag σ m α) =
      fun x ↦ Internal.ofState fun s ↦
        (x s.down >>=ₘ fun p ↦ mPure (p.1, ULift.up p.2) :
          Monad.toMeasurableSpaceMonad m (α × ULift.{u} σ)) := by
  funext x s
  exact map_eq_pure_bind _ _

variable [MeasurableSpace σ]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
  [Monad m] [LawfulMonad m] [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)]

@[fun_prop] theorem measurable_ofState :
    Measurable (α := σ → Monad.toMeasurableSpaceMonad m (α × σ))
      (ofState (tag := tag) : _ → PseudoRandT tag σ m α) := by
  rw [ofState_def]
  fun_prop

@[fun_prop] theorem measurable_run_apply (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun x : PseudoRandT tag σ m α ↦ x.run s) := by
  simp only [run, toState, map_eq_pure_bind]
  exact (measurable_mBind (measurable_mPure.comp (by fun_prop))).comp
    ((MStateT.measurable_run_apply (ULift.up s)).comp Internal.measurable_toState)

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (β := Monad.toMeasurableSpaceMonad m (α × σ))
      (fun p : PseudoRandT tag σ m α × σ ↦ p.1.run p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run_apply s

@[fun_prop] theorem measurable_toState :
    Measurable (β := σ → Monad.toMeasurableSpaceMonad m (α × σ))
      (toState : PseudoRandT tag σ m α → _) :=
  Measurable.of_eval (X := fun _ : σ ↦ Monad.toMeasurableSpaceMonad m (α × σ))
    fun s ↦ measurable_run_apply s

@[fun_prop] theorem measurable_run'_apply (s : σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun x : PseudoRandT tag σ m α ↦ x.run' s) :=
  (MStateT.measurable_run'_apply (ULift.up s)).comp Internal.measurable_toState

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun p : PseudoRandT tag σ m α × σ ↦ p.1.run' p.2) :=
  measurable_from_prod_countable_left fun s ↦ measurable_run'_apply s

@[fun_prop] theorem measurable_runWithSeed_apply (mkState : Nat → σ) (seed : Nat) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun x : PseudoRandT tag σ m α ↦ runWithSeed mkState seed x) :=
  measurable_run'_apply (mkState seed)

@[fun_prop] theorem measurable_runWithSeed (mkState : Nat → σ) :
    Measurable (β := Monad.toMeasurableSpaceMonad m α)
      (fun p : Nat × PseudoRandT tag σ m α ↦ runWithSeed mkState p.1 p.2) :=
  measurable_from_prod_countable_right fun seed ↦ measurable_runWithSeed_apply mkState seed

end

-- Prefer the direct lift from `MStateT (ULift σ) m` above; use this conversion
-- when the source uses ordinary state values.
instance (priority := low) {σ : Type u} {m : Type u → Type v} [Functor m] :
    MeasurableSpaceMonadLift (MStateT σ m) (PseudoRandT tag σ m) where
  mMonadLift := ofState

instance {σ : Type u} [MeasurableSpace σ] {m : Type u → Type v} [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)] :
    LawfulMeasurableSpaceMonadLift (MStateT σ m) (PseudoRandT tag σ m) where
  measurable_mMonadLift := by
    intros
    exact measurable_ofState
  mMonadLift_mPure a := ofState_pure a
  mMonadLift_mBind x f _ := ofState_bind x f

instance (priority := low) {σ τ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Functor m] [Functor n] [MeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)] :
    MeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag τ n) where
  mMonadLift x := ofState (mMonadLift (m := MStateT σ m) (n := MStateT τ n) x.toState)

theorem toState_mMonadLift {σ τ : Type u} {m : Type u → Type v} {n : Type u → Type w}
    [Functor m] [Functor n] [LawfulFunctor n]
    [MeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)]
    {α : Type u} [MeasurableSpace α] (x : PseudoRandT tag σ m α) :
    (mMonadLift x : PseudoRandT tag τ n α).toState =
      (mMonadLift (m := MStateT σ m) x.toState : MStateT τ n α) :=
  toState_ofState _

instance (priority := low) {σ τ : Type u} [MeasurableSpace σ] [MeasurableSpace τ]
    {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n]
    [LawfulMonad m] [LawfulMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad n α)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m)]
    [LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad n)]
    [MeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)]
    [LawfulMeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)] :
    LawfulMeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag τ n) where
  measurable_mMonadLift := by
    intros
    exact measurable_ofState.comp
      ((measurable_mMonadLift (m := MStateT σ m) (n := MStateT τ n)).comp measurable_toState)
  mMonadLift_mPure a := by
    apply toState_injective
    simp only [toState_mMonadLift, toState_mPure]
    exact mMonadLift_mPure (m := MStateT σ m) (n := MStateT τ n) a
  mMonadLift_mBind x f hf := by
    apply toState_injective
    simp only [toState_mMonadLift, toState_mBind]
    exact mMonadLift_mBind (m := MStateT σ m) (n := MStateT τ n) x.toState
      (fun a ↦ (f a).toState) (measurable_toState.comp hf)

end PseudoRandT

namespace PseudoRandM

variable {α : Type (max u w)} [MeasurableSpace α]

/-- Run a pseudorandom generator from an initial state, returning its result and final state. -/
@[simp] abbrev run (x : PseudoRandM tag σ α) (s : σ) : α × σ := (PseudoRandT.run x s).run

/-- Run a pseudorandom generator from an initial state, returning only its result. -/
@[simp] abbrev run' (x : PseudoRandM tag σ α) (s : σ) : α := (PseudoRandT.run' x s).run

/-- Run a pseudorandom generator initialized by `mkState seed`, returning only its result. -/
@[simp] abbrev runWithSeed (mkState : Nat → σ) (seed : Nat)
    (x : PseudoRandM tag σ α) : α := (PseudoRandT.runWithSeed mkState seed x).run

end PseudoRandM

end MeasureTheory
