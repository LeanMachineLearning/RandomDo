/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/

/-
The state monad and runner docstrings are adapted from Lean 4's `Init/Control/State.lean`.

Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.State

/-!
# Measurable space monads for pseudorandom sampling

This file defines the `PseudoRandT` measurable space monad for specifying samplers for `rdo`
programs. It is simply defined as a wrapper around an `MStateT` monad with a tag
`PseudoRandT tag σ m := MStateT (ULift σ) m`, where the tag is used as an identifier for a
specific implementation of samplers which are defined by providing instances such as
`HasBernoulli` or `HasUniform`. The tag ensures that different samplers can share the same
underlying state type but have different sampler instances.

For a core monad `m`, use `PseudoRandT tag σ (Monad.toMeasurableSpaceMonad m)`.

## Main definitions

* `PseudoRandT tag σ m`: a pseudorandom generator with state `σ` and base measurable space
  monad `m`.
* `PseudoRandM tag σ`: a pseudorandom generator with state `σ`.
* `PseudoRandT.mk`, `PseudoRandM.mk`: define a generator by giving its action on the state.
* `PseudoRandT.run`, `PseudoRandM.run`: run a pseudorandom generator from an initial state,
  returning its result and final state.
* `PseudoRandT.run'`, `PseudoRandM.run'`: run a pseudorandom generator from an initial state,
  returning only its result.
* `PseudoRandT.runWithSeed`, `PseudoRandM.runWithSeed`: initialize a pseudorandom generator
  from a natural number seed, run it and return the result.

-/

@[expose] public section

namespace MeasureTheory

universe u v w

/--
Adds a mutable state of type `ULift σ` to a measurable space monad. The parameter `tag` selects
the sampling instances.

Actions in the resulting measurable space monad are functions that take an initial state and
return, in `m`, a tuple of a value and a state. Analogue of core's `StateT`.
-/
def PseudoRandT (_tag : Type) (σ : Type w) [MeasurableSpace σ]
    (m : (α : Type (max u w)) → [MeasurableSpace α] → Type v)
    (α : Type (max u w)) [MeasurableSpace α] : Type (max u v w) :=
  MStateT (ULift.{u} σ) m α

/--
A tuple-based measurable space state monad for pseudorandom sampling. The parameter `tag` selects
the sampling instances.

Actions in `PseudoRandM tag σ` are functions that take an initial state and return a value paired
with a final state. Analogue of core's `StateM`.
-/
abbrev PseudoRandM (tag : Type) (σ : Type w) [MeasurableSpace σ] := PseudoRandT tag σ MId

variable {tag : Type} {σ : Type w} [MeasurableSpace σ]
  {m : (α : Type (max u w)) → [MeasurableSpace α] → Type v}

instance [MeasurableSpaceMonad m] : MeasurableSpaceMonad (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonad (MStateT (ULift.{u} σ) m))

instance : MeasurableSpaceMonadFunctor m (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonadFunctor m (MStateT (ULift.{u} σ) m))

instance (ε) [MeasurableSpaceMonadExceptOf ε (MStateT (ULift.{u} σ) m)] :
    MeasurableSpaceMonadExceptOf ε (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonadExceptOf ε (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceMonad m] : MeasurableSpaceMonadControl m (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonadControl m (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceMonadFinally (MStateT (ULift.{u} σ) m)] :
    MeasurableSpaceMonadFinally (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonadFinally (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m)] :
    MeasurableSpaceMonadAttach (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceMonad m] [MeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m)]
    [WeaklyLawfulMeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m)] :
    WeaklyLawfulMeasurableSpaceMonadAttach (PseudoRandT tag σ m) :=
  inferInstanceAs (WeaklyLawfulMeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceMonad m] [MeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m)]
    [LawfulMeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m)] :
    LawfulMeasurableSpaceMonadAttach (PseudoRandT tag σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonadAttach (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceLoop (MStateT (ULift.{u} σ) m)] :
    MeasurableSpaceLoop (PseudoRandT tag σ m) :=
  inferInstanceAs (MeasurableSpaceLoop (MStateT (ULift.{u} σ) m))

instance {α : Type (max u w)} [MeasurableSpace α]
    [MeasurableSpace (MStateT (ULift.{u} σ) m α)] :
    MeasurableSpace (PseudoRandT tag σ m α) :=
  inferInstanceAs (MeasurableSpace (MStateT (ULift.{u} σ) m α))

instance : MeasurableSpaceMonadLift (MStateT (ULift.{u} σ) m) (PseudoRandT tag σ m) where
  mMonadLift x := x

section

variable [MeasurableSpaceMonad m]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (MStateT (ULift.{u} σ) m α)]

instance [LawfulMeasurableSpaceMonad (MStateT (ULift.{u} σ) m)] :
    LawfulMeasurableSpaceMonad (PseudoRandT tag σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceMonad (MStateT (ULift.{u} σ) m))

instance [MeasurableSpaceLoop (MStateT (ULift.{u} σ) m)]
    [LawfulMeasurableSpaceLoop (MStateT (ULift.{u} σ) m)] :
    LawfulMeasurableSpaceLoop (PseudoRandT tag σ m) :=
  inferInstanceAs (LawfulMeasurableSpaceLoop (MStateT (ULift.{u} σ) m))

instance : LawfulMeasurableSpaceMonadLift (MStateT (ULift.{u} σ) m) (PseudoRandT tag σ m) where
  measurable_mMonadLift {_} _ := measurable_id
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind _ _ _ := rfl

end

namespace PseudoRandT

variable {α β : Type (max u w)} [MeasurableSpace α] [MeasurableSpace β]

section

variable [MeasurableSpaceFunctor m]

/--
Interpret `σ → m (α × σ)` as an element of `PseudoRandT tag σ m α`. Analogue of core's `StateT.mk`.
-/
@[inline] def mk (x : σ → m (α × σ)) : PseudoRandT tag σ m α :=
  MStateT.mkWith ULift.down ULift.up x

/--
Executes a pseudorandom generator in the underlying measurable space monad `m`. Given an initial
state, it returns a value paired with the final state. Analogue of core's `StateT.run`.
-/
@[inline] def run (x : PseudoRandT tag σ m α) (s : σ) : m (α × σ) :=
  MStateT.runWith ULift.down ULift.up x s

/--
Executes a pseudorandom generator in the underlying measurable space monad `m`. Given an initial
state, it returns a value, discarding the final state. Analogue of core's `StateT.run'`.
-/
@[inline] def run' (x : PseudoRandT tag σ m α) (s : σ) : m α :=
  MStateT.run' x (ULift.up s)

/-- Run a pseudorandom generator initialized by `mkState seed`, returning only its result. -/
@[inline, simp] def runWithSeed (mkState : Nat → σ) (seed : Nat)
    (x : PseudoRandT tag σ m α) : m α :=
  x.run' (mkState seed)

variable [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceFunctor m]

@[simp, grind =] theorem run_mk (x : σ → m (α × σ)) (s : σ) :
    (mk (tag := tag) x).run s = x s :=
  MStateT.runWith_mkWith .ulift x s

@[simp] theorem mk_run (x : PseudoRandT tag σ m α) : mk x.run = x :=
  MStateT.mkWith_runWith .ulift x

@[ext, grind ext] theorem ext {x y : PseudoRandT tag σ m α} (h : ∀ s, x.run s = y.run s) :
    x = y := Function.LeftInverse.injective mk_run (funext h)

@[simp, grind =] theorem run'_eq (x : PseudoRandT tag σ m α) (s : σ) :
    x.run' s = (·.1) <$>ₘ x.run s :=
  MStateT.run'_eq_runWith .ulift x s

@[fun_prop] theorem measurable_mk :
    Measurable (mk : (σ → m (α × σ)) → PseudoRandT tag σ m α) := by
  fun_prop [mk]

@[fun_prop] theorem measurable_run_apply (s : σ) :
    Measurable (fun x : PseudoRandT tag σ m α ↦ x.run s) := by
  fun_prop [run]

theorem measurable_iff {δ : Type*} [MeasurableSpace δ] {f : δ → PseudoRandT tag σ m α} :
    Measurable f ↔ ∀ s, Measurable fun x ↦ (f x).run s :=
  ⟨fun hf ↦ by fun_prop, fun h ↦ Measurable.congr (by fun_prop) fun x ↦ mk_run (f x)⟩

@[fun_prop] alias ⟨_, measurable_of_run⟩ := measurable_iff

@[fun_prop] theorem measurable_run [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : PseudoRandT tag σ m α × σ ↦ p.1.run p.2) := by
  fun_prop [run]

@[fun_prop] theorem measurable_run'_apply (s : σ) :
    Measurable (fun x : PseudoRandT tag σ m α ↦ x.run' s) :=
  MStateT.measurable_run'_apply (ULift.up s)

@[fun_prop] theorem measurable_run' [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : PseudoRandT tag σ m α × σ ↦ p.1.run' p.2) := by
  fun_prop [run']

@[fun_prop] theorem measurable_runWithSeed_apply (mkState : Nat → σ) (seed : Nat) :
    Measurable (fun x : PseudoRandT tag σ m α ↦ runWithSeed mkState seed x) := by
  fun_prop [runWithSeed]

@[fun_prop] theorem measurable_runWithSeed (mkState : Nat → σ) :
    Measurable (fun p : Nat × PseudoRandT tag σ m α ↦ runWithSeed mkState p.1 p.2) :=
  measurable_from_prod_countable_right (measurable_runWithSeed_apply mkState)

end

section

variable [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [LawfulMeasurableSpaceMonad m]

@[simp, grind =] theorem run_mPure (a : α) (s : σ) :
    (mPure a : PseudoRandT tag σ m α).run s = mPure (a, s) :=
  MStateT.runWith_mPure .ulift a s

@[simp] theorem mk_mPure (a : α) :
    (mk (fun s ↦ mPure (a, s)) : PseudoRandT tag σ m α) = mPure a :=
  MStateT.mkWith_mPure .ulift a

@[simp] theorem mk_mBind (x : σ → m (α × σ)) (f : α → σ → m (β × σ))
    (hf : Measurable fun p : α × σ ↦ f p.1 p.2) :
    (mk (fun s ↦ x s >>=ₘ fun p ↦ f p.1 p.2) : PseudoRandT tag σ m β) =
      mk x >>=ₘ fun a ↦ mk (f a) :=
  MStateT.mkWith_mBind .ulift x f hf

@[simp, grind =] theorem run_mBind (x : PseudoRandT tag σ m α) (f : α → PseudoRandT tag σ m β)
    (s : σ) (hf : Measurable fun p : α × σ ↦ (f p.1).run p.2) :
    (x >>=ₘ f).run s = x.run s >>=ₘ fun p ↦ (f p.1).run p.2 :=
  MStateT.runWith_mBind .ulift x f s hf

@[simp, grind =] theorem run_mMap (f : α → β) (x : PseudoRandT tag σ m α) (s : σ)
    (hf : Measurable f) :
    (f <$>ₘ x).run s = (fun p ↦ (f p.1, p.2)) <$>ₘ x.run s :=
  MStateT.runWith_mMap .ulift f x s hf

@[simp, grind =] theorem run_mMonadLift
    {n : (γ : Type (max u w)) → [MeasurableSpace γ] → Type*}
    [MeasurableSpaceMonadLiftT n m] (x : n α) (s : σ) :
    (mMonadLift x : PseudoRandT tag σ m α).run s =
      (mMonadLift x : m α) >>=ₘ fun a ↦ mPure (a, s) :=
  MStateT.runWith_mMonadLift .ulift x s

end

section

variable {σ : Type u} [MeasurableSpace σ] {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {α : Type u} [MeasurableSpace α]

instance (priority := low) [MeasurableSpaceFunctor m] :
    MeasurableSpaceMonadLift (MStateT σ m) (PseudoRandT tag σ m) where
  mMonadLift := mk

@[simp, grind =] theorem run_mMonadLift_state [MeasurableSpaceFunctor m]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)] [LawfulMeasurableSpaceFunctor m]
    (x : MStateT σ m α) (s : σ) :
    (mMonadLift x : PseudoRandT tag σ m α).run s = x.run s :=
  run_mk x s

instance [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
    [LawfulMeasurableSpaceMonad m] [Countable σ] [MeasurableSingletonClass σ] :
    LawfulMeasurableSpaceMonadLift (MStateT σ m) (PseudoRandT tag σ m) where
  measurable_mMonadLift {_} _ := measurable_mk
  mMonadLift_mPure a := mk_mPure a
  mMonadLift_mBind x f hf := mk_mBind x f hf.uncurry

variable {τ : Type u} [MeasurableSpace τ] {n : (α : Type u) → [MeasurableSpace α] → Type w}
  [MeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)]

instance (priority := low) [MeasurableSpaceFunctor m] [MeasurableSpaceFunctor n] :
    MeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag τ n) where
  mMonadLift x := mk (mMonadLift (m := MStateT σ m) (n := MStateT τ n) x.run)

theorem run_mMonadLift_pseudoRandT [MeasurableSpaceFunctor m] [MeasurableSpaceFunctor n]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)] [LawfulMeasurableSpaceFunctor n]
    (x : PseudoRandT tag σ m α) (s : τ) :
    (mMonadLift x : PseudoRandT tag τ n α).run s =
      (mMonadLift (m := MStateT σ m) x.run : MStateT τ n α).run s :=
  run_mk _ _

instance (priority := low) [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)]
    [LawfulMeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad n]
    [Countable σ] [MeasurableSingletonClass σ] [Countable τ] [MeasurableSingletonClass τ]
    [LawfulMeasurableSpaceMonadLiftT (MStateT σ m) (MStateT τ n)] :
    LawfulMeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag τ n) where
  measurable_mMonadLift := by
    simp only [mMonadLift]
    fun_prop
  mMonadLift_mPure a := by
    have hrun : (mPure a : PseudoRandT tag σ m _).run = (mPure a : MStateT σ m _) :=
      funext (run_mPure a)
    simp only [mMonadLift, hrun, mLiftM_mPure]
    exact mk_mPure a
  mMonadLift_mBind x f hf := by
    have hrun : (x >>=ₘ f).run = (x.run >>=ₘ fun a ↦ (f a).run : MStateT σ m _) :=
      funext fun s ↦ run_mBind x f s (by fun_prop)
    simp (disch := fun_prop) only [mMonadLift, hrun, mLiftM_mBind]
    exact mMonadLift_mBind (m := MStateT τ n) (n := PseudoRandT tag τ n) _ _ (by fun_prop)

end

section

variable {n : (γ : Type (max u w)) → [MeasurableSpace γ] → Type*}
  [MeasurableSpaceMonadLiftT m n]

instance (priority := low - 1) :
    MeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag σ n) where
  mMonadLift x := MStateT.mk fun s ↦ mMonadLift (MStateT.run x s)

variable [MeasurableSpaceMonad m] [MeasurableSpaceMonad n]
  [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [∀ γ, [MeasurableSpace γ] → MeasurableSpace (n γ)]
  [LawfulMeasurableSpaceMonadLiftT m n]

@[simp, grind =] theorem run_mMonadLift_base
    [LawfulMeasurableSpaceMonad m] [LawfulMeasurableSpaceMonad n]
    (x : PseudoRandT tag σ m α) (s : σ) :
    (mMonadLift x : PseudoRandT tag σ n α).run s = mMonadLift (x.run s) :=
  (mMonadLift_mMap (m := m) (n := n) (fun p : α × ULift.{u} σ ↦ (p.1, p.2.down))
    (MStateT.run x (ULift.up s)) (by fun_prop)).symm

instance (priority := low - 1) [Countable σ] [MeasurableSingletonClass σ] :
    LawfulMeasurableSpaceMonadLiftT (PseudoRandT tag σ m) (PseudoRandT tag σ n) where
  measurable_mMonadLift {_} _ :=
    MStateT.measurable_of_run fun s ↦ measurable_mMonadLift.comp (MStateT.measurable_run_apply s)
  mMonadLift_mPure a := by
    funext s
    exact mMonadLift_mPure (m := m) (n := n) (a, s)
  mMonadLift_mBind x f hf := by
    funext s
    exact mMonadLift_mBind (m := m) (n := n) (MStateT.run x s)
      (fun p ↦ MStateT.run (f p.1) p.2) hf.uncurry

end

end PseudoRandT

namespace PseudoRandM

variable {α : Type (max u w)} [MeasurableSpace α]

/-- Interpret `σ → α × σ` as an element of `PseudoRandM tag σ α`. -/
@[simp] abbrev mk (x : σ → α × σ) : PseudoRandM tag σ α :=
  PseudoRandT.mk fun s ↦ mPure (x s)

/--
Executes a pseudorandom generator. Given an initial state, it returns a value paired with the final
state.
-/
@[simp] abbrev run (x : PseudoRandM tag σ α) (s : σ) : α × σ := (PseudoRandT.run x s).run

/--
Executes a pseudorandom generator. Given an initial state, it returns a value, discarding the final
state.
-/
@[simp] abbrev run' (x : PseudoRandM tag σ α) (s : σ) : α := (PseudoRandT.run' x s).run

/-- Run a pseudorandom generator initialized by `mkState seed`, returning only its result. -/
@[simp] abbrev runWithSeed (mkState : Nat → σ) (seed : Nat)
    (x : PseudoRandM tag σ α) : α := (PseudoRandT.runWithSeed mkState seed x).run

@[fun_prop] theorem measurable_mk :
    Measurable (mk : (σ → α × σ) → PseudoRandM tag σ α) :=
  PseudoRandT.measurable_mk

end PseudoRandM

end MeasureTheory
