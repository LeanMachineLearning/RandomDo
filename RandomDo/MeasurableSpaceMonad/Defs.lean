/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/

/-
This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1) and
modified to work with measurable space monads. The original code is in the following files of the
`src` directory of Lean 4, with the notices below:
* `Init/Prelude.lean`
* `Init/Control/Lawful/Basic.lean`

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro

Copyright (c) 2021 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Ullrich, Leonardo de Moura, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Tactic.FunProp

/-!
# Measurable space monads

This file defines `MeasurableSpaceFunctor` and `MeasurableSpaceMonad` as classes on functions of
the form `m : (α : Type u) → [MeasurableSpace α] → Type v`. They play the role of Lean core's
`Functor` and `Monad` for types equipped with a `MeasurableSpace` instance. Assuming that instances
are lawful, this corresponds to functors and monads on the category of measurable spaces.

## Main definitions

* `MeasurableSpaceFunctor`: A typeclass for functors on types equipped with a `MeasurableSpace`
instance.
* `MeasurableSpaceMonad`: A typeclass for monads on types equipped with a `MeasurableSpace`
instance.
* `LawfulMeasurableSpaceFunctor`: A `Prop`-valued typeclass which states that a given
`MeasurableSpaceFunctor` satisfies the laws of a functor on measurable spaces.
* `LawfulMeasurableSpaceMonad`: A `Prop`-valued typeclass which states that a given
`MeasurableSpaceMonad` satisfies the laws of a monad on measurable spaces.
* `Monad.toMeasurableSpaceMonad`: transforms a core monad into a measurable space monad by
forgetting the measurable space argument.
* `MId`: the identity measurable space monad.

## Notation

The following notation is available in the `MeasureTheory` scope:

* `f <$>ₘ x`: `MeasurableSpaceFunctor.mMap f x`.
* `x >>=ₘ f`: `MeasurableSpaceBind.mBind x f`.

## Implementation details

The development of `MeasurableSpaceMonad` mirrors the development of `Monad` in Lean core, including
the definition of intermediate classes `MeasurableSpaceFunctor`, `MeasurableSpacePure`, and
`MeasurableSpaceBind` except that there is no `MeasurableSpaceApplicative` and instead
`MeasurableSpaceMonad` extends all three of the preceding classes directly. This is because
defining a `MeasurableSpaceApplicative` would require defining an analogue of
`Seq.seq : m (α → β) → (Unit → m α) → m β`, and we would like such an operation to be jointly
measurable in `m (α → β)` and `Unit → m α`, but requiring this operation to be jointly measurable
would already fail for the identity monad: there, `seq f (fun _ ↦ x) = f x`, so `seq` reduces to
function evaluation. No σ-algebra on the space of all measurable functions makes evaluation
jointly measurable in general;
see R. J. Aumann, [*Borel structures for function spaces*](https://doi.org/10.1215/ijm/1255631584),
*Illinois Journal of Mathematics* **5** (1961), no. 4, 614–630, §3.

-/

@[expose] public section

namespace MeasureTheory

open Function

universe u v

section MeasurableSpaceMonad

/--
A functor on types with a `MeasurableSpace` instance. This means a function
`f : (α : Type u) → [MeasurableSpace α] → Type v` equipped with an
`mMap [MeasurableSpace α] [MeasurableSpace β] : (α → β) → f α → f β` operator,
which can be written with the notation `<$>ₘ`.

A lawful instance of this class requires a `MeasurableSpace` instance on each output type `f α`,
and that `mMap` maps measurable functions `α → β` to measurable functions `f α → f β`, maps
identity functions to identity functions, and respects composition of measurable functions.
This class does not require its instances to be lawful. Proofs of lawful instances can be
provided via the `Prop`-valued class `LawfulMeasurableSpaceFunctor`.

Lawful instances of this class correspond to functors on the category of measurable spaces.
Analogue of core's `Functor`.
-/
class MeasurableSpaceFunctor (f : (α : Type u) → [MeasurableSpace α] → Type v) :
    Type (max (u+1) v) where
  /--
  Applies a function inside a functor on measurable spaces. This is used to overload the
  `<$>ₘ` operator.

  When mapping a constant function in executable code, use
  `MeasurableSpaceFunctor.mMapConst` instead, because it may be more efficient.
  -/
  mMap {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] : (α → β) → f α → f β
  /--
  Mapping a constant function.

  Given `a : α` and `v : f β`, `mMapConst a v` is equivalent to `(fun _ ↦ a) <$>ₘ v`. For some
  functors where executable code is relevant, this can be implemented more efficiently; for all
  other functors, the default implementation may be used.
  -/
  mMapConst {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] : α → f β → f α :=
    mMap ∘ (const _)

export MeasurableSpaceFunctor (mMap mMapConst)

@[inherit_doc] scoped infixr:100 " <$>ₘ " => MeasurableSpaceFunctor.mMap

/--
The `mPure` function is overloaded via `MeasurableSpacePure` instances.

`MeasurableSpacePure` is typically accessed via `MeasurableSpaceMonad` instances, which extend it.
Analogue of core's `Pure`.
-/
class MeasurableSpacePure (f : (α : Type u) → [MeasurableSpace α] → Type v) where
  /-- Given `a : α` where `α` has a `MeasurableSpace` instance, `mPure a : f α` represents an
  action that does nothing and returns `a`. -/
  mPure {α : Type u} [MeasurableSpace α] : α → f α

export MeasurableSpacePure (mPure)

/--
The `>>=ₘ` operator is overloaded via instances of `MeasurableSpaceBind`.

`MeasurableSpaceBind` is typically used via `MeasurableSpaceMonad`, which extends it.
Analogue of core's `Bind`.
-/
class MeasurableSpaceBind (m : (α : Type u) → [MeasurableSpace α] → Type v) where
  /--
  Sequences two computations, allowing the second to depend on the value computed by the first.

  If `x : m α` and `f : α → m β`, then `x >>=ₘ f : m β` represents the result of executing `x`
  to get a value of type `α` and then passing it to `f`.
  -/
  mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] : m α → (α → m β) → m β

export MeasurableSpaceBind (mBind)

@[inherit_doc] scoped infixl:55  " >>=ₘ " => MeasurableSpaceBind.mBind

/--
A monad on types with a `MeasurableSpace` instance.

Monads are an abstraction of sequential control flow and side effects in functional programming,
and `MeasurableSpaceMonad`s allow the use of this abstraction on programs taking values in
`MeasurableSpace`s. The canonical example of such a monad is `Measure` where programs
"written" in the `Measure` monad can represent programs with "random" outputs whose output
distribution is given by the output measure. `MeasurableSpaceMonad`s support `rdo` notation,
the measurable-space analogue of `do` notation, for specifying these programs.

A lawful instance of this class should satisfy various properties so that the instance corresponds
to a monad on the category of measurable spaces. These are specified precisely in the `Prop`-valued
class `LawfulMeasurableSpaceMonad` and proofs of lawfulness can be given by defining an instance
of that class. Analogue of core's `Monad`.
-/
class MeasurableSpaceMonad (m : (α : Type u) → [MeasurableSpace α] → Type v) :
    Type (max (u+1) v)
    extends MeasurableSpaceFunctor m, MeasurableSpacePure m, MeasurableSpaceBind m where
  mMap f μ := mBind μ (Function.comp mPure f)

instance {α : Type u} {m : (α : Type u) → [MeasurableSpace α] → Type v}
    [MeasurableSpaceMonad m] [MeasurableSpace α] [Inhabited α] : Inhabited (m α) where
  default := mPure default

instance {m : (α : Type u) → [MeasurableSpace α] → Type v} {α : Type u}
    [MeasurableSpaceMonad m] [MeasurableSpace α] : [Nonempty α] → Nonempty (m α)
  | ⟨x⟩ => ⟨mPure x⟩

/-- A (core) monad automatically defines a (not necessarily lawful) measurable space monad by
forgetting the measurable space argument. -/
def _root_.Monad.toMeasurableSpaceMonad (m : Type u → Type v) (α : Type u)
    [_mα : MeasurableSpace α] : Type v := m α

instance {m : Type u → Type v} [Functor m] :
    MeasurableSpaceFunctor (Monad.toMeasurableSpaceMonad m) where
  mMap := Functor.map
  mMapConst := Functor.mapConst

instance {m : Type u → Type v} [Monad m] :
    MeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m) where
  toMeasurableSpaceFunctor := inferInstance
  mPure := pure
  mBind := bind

/-- The identity measurable space monad. -/
abbrev MId := Monad.toMeasurableSpaceMonad Id

instance {α : Type*} [MeasurableSpace α] : MeasurableSpace (MId α) :=
  inferInstanceAs (MeasurableSpace α)

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} {α β : Type u}
  [MeasurableSpace α] [MeasurableSpace β]

@[fun_prop] theorem MId.measurable_run : Measurable (fun x : MId α ↦ x.run) := measurable_id

@[simp, grind =] theorem MId.run_mMap (x : MId α) (f : α → β) :
    (f <$>ₘ x).run = f x.run := rfl

@[simp, grind =] theorem MId.run_mBind (x : MId α) (f : α → MId β) :
    (x >>=ₘ f).run = (f x.run).run := rfl

@[simp, grind =] theorem MId.run_mPure (a : α) : (mPure a : MId α).run = a := rfl

@[simp, grind =] theorem MId.mPure_run (x : MId α) : mPure x.run = x := rfl

theorem MeasurableSpaceBind.mBind_congr [MeasurableSpaceBind m] {x : m α} {f g : α → m β}
    (h : ∀ a, f a = g a) : x >>=ₘ f = x >>=ₘ g := by
  simp [funext h]

theorem MeasurableSpaceFunctor.mMap_congr [MeasurableSpaceFunctor m] {x : m α} {f g : α → β}
    (h : ∀ a, f a = g a) : (f <$>ₘ x : m β) = g <$>ₘ x := by
  simp [funext h]

end MeasurableSpaceMonad

section Lawful

/-- A `MeasurableSpaceFunctor` satisfies the measurable space functor laws.
Analogue of core's `LawfulFunctor`. -/
class LawfulMeasurableSpaceFunctor
    (f : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpaceFunctor f]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (f α)] : Prop where
  /-- `mMap` of a measurable function is a measurable function. -/
  measurable_mMap {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    {g : α → β} (hg : Measurable g) : Measurable ((g <$>ₘ ·) : f α → f β)
  /-- The `mMapConst` implementation is equivalent to the default implementation. -/
  mMap_const {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] :
    (mMapConst : α → f β → f α) = mMap ∘ const β
  /-- `mMap` preserves identity. -/
  id_mMap {α : Type u} [MeasurableSpace α] (x : f α) : id <$>ₘ x = x
  /-- `mMap` preserves function composition of measurable functions. -/
  comp_mMap {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {g₀ : α → β} {g₁ : β → γ} (x : f α) (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    (g₁ ∘ g₀) <$>ₘ x = g₁ <$>ₘ g₀ <$>ₘ x

export LawfulMeasurableSpaceFunctor (measurable_mMap mMap_const id_mMap comp_mMap)

attribute [fun_prop] measurable_mMap
attribute [simp] id_mMap

open Monad (toMeasurableSpaceMonad) in
@[fun_prop] theorem _root_.Monad.toMeasurableSpaceMonad.measurable_map
    {m : Type u → Type v} [Functor m]
    [∀ γ, [MeasurableSpace γ] → MeasurableSpace (toMeasurableSpaceMonad m γ)]
    [LawfulMeasurableSpaceFunctor (toMeasurableSpaceMonad m)]
    {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] {g : α → β} (hg : Measurable g) :
    Measurable (β := toMeasurableSpaceMonad m β)
      (fun x : toMeasurableSpaceMonad m α ↦ g <$> x) :=
  measurable_mMap hg

variable {f : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceFunctor f]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (f α)] [LawfulMeasurableSpaceFunctor f]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

@[simp] theorem id_mMap' (x : f α) : (fun a ↦ a) <$>ₘ x = x := id_mMap x

@[simp] theorem mMap_mMap {g₀ : α → β} {g₁ : β → γ} (x : f α)
    (hg₀ : Measurable g₀) (hg₁ : Measurable g₁) :
    g₁ <$>ₘ g₀ <$>ₘ x = (fun a ↦ g₁ (g₀ a)) <$>ₘ x :=
  (comp_mMap x hg₀ hg₁).symm

/-- A `MeasurableSpaceMonad` satisfies the measurable space monad laws.
Analogue of core's `LawfulMonad`. -/
class LawfulMeasurableSpaceMonad
    (m : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] : Prop
    extends LawfulMeasurableSpaceFunctor m where
  /-- `mPure` is a measurable function. -/
  measurable_mPure {α : Type u} [MeasurableSpace α] : Measurable (mPure : α → m α)
  /-- `mBind` of a measurable function is a measurable function. -/
  measurable_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      {f : α → m β} (hf : Measurable f) : Measurable (fun x : m α ↦ x >>=ₘ f)
  /-- A `mBind` followed by `mPure` composed with a measurable function is equivalent to a
  functorial map. -/
  mBind_mPure_comp {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      {f : α → β} (hf : Measurable f) (x : m α) :
    x >>=ₘ (fun a ↦ mPure (f a)) = f <$>ₘ x
  /-- Binding `mPure x` to a measurable function `f` is equivalent to applying `f` to `x`. -/
  mPure_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (x : α) {f : α → m β} (hf : Measurable f) :
    mPure x >>=ₘ f = f x
  /-- `mBind` is associative on measurable functions. -/
  mBind_assoc {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
      (x : m α) {f : α → m β} {g : β → m γ} (hf : Measurable f) (hg : Measurable g) :
    x >>=ₘ f >>=ₘ g = x >>=ₘ fun x ↦ f x >>=ₘ g
  measurable_mMap hg := (by
    convert measurable_mBind (measurable_mPure.comp hg)
    exact (mBind_mPure_comp hg _).symm)
  comp_mMap x g_meas h_meas := (by
    rw [← mBind_mPure_comp (by fun_prop), ← mBind_mPure_comp h_meas,
      ← mBind_mPure_comp g_meas, mBind_assoc _ (by fun_prop) (by fun_prop)]
    congr with _
    exact (mPure_mBind _ (measurable_mPure.comp h_meas)).symm)

export LawfulMeasurableSpaceMonad
  (measurable_mPure measurable_mBind mBind_mPure_comp mPure_mBind mBind_assoc)

attribute [fun_prop] measurable_mPure measurable_mBind
attribute [simp] mPure_mBind mBind_assoc mBind_mPure_comp
attribute [grind <=] mPure_mBind

theorem LawfulMeasurableSpaceMonad.ofLawfulMonad (m : Type u → Type v)
    [Monad m] [LawfulMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)]
    (hpure : ∀ {α : Type u} [MeasurableSpace α],
      Measurable (mPure : α → Monad.toMeasurableSpaceMonad m α))
    (hbind : ∀ {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      {f : α → Monad.toMeasurableSpaceMonad m β}, Measurable f →
        Measurable (fun x : Monad.toMeasurableSpaceMonad m α ↦ x >>=ₘ f)) :
    LawfulMeasurableSpaceMonad (Monad.toMeasurableSpaceMonad m) where
  mMap_const := LawfulFunctor.map_const
  id_mMap x := id_map x
  measurable_mPure := @hpure
  measurable_mBind := @hbind
  mBind_mPure_comp _ x := bind_pure_comp _ x
  mPure_mBind x f _ := pure_bind x f
  mBind_assoc x f g _ _ := bind_assoc x f g

instance : LawfulMeasurableSpaceMonad MId :=
  .ofLawfulMonad Id (fun {_} _ ↦ measurable_id) (fun {_ _} _ _ _ hf ↦ hf)

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

@[simp] theorem mMap_mPure {f : α → β} (hf : Measurable f) (x : α) :
    f <$>ₘ (mPure x : m α) = mPure (f x) := by
  rw [← mBind_mPure_comp hf, mPure_mBind _ (by fun_prop)]

@[simp] theorem mBind_mPure (x : m α) : x >>=ₘ mPure = x := by
  change x >>=ₘ (fun a ↦ (mPure (id a))) = x
  rw [mBind_mPure_comp (by fun_prop), id_mMap]

theorem mMap_eq_mPure_mBind {f : α → β} (hf : Measurable f) (x : m α) :
    f <$>ₘ x = x >>=ₘ fun a ↦ mPure (f a) := by
  rw [← mBind_mPure_comp hf x]

theorem mBind_mPure_unit {x : m PUnit} : (x >>=ₘ fun _ ↦ mPure ⟨⟩) = x := by rw [mBind_mPure]

@[simp] theorem mMap_mBind {f : β → γ} (hf : Measurable f) (x : m α)
      {g : α → m β} (hg : Measurable g) :
    f <$>ₘ (x >>=ₘ g) = x >>=ₘ fun a ↦ f <$>ₘ g a := by
  rw [← mBind_mPure_comp hf, mBind_assoc _ hg (by fun_prop)]
  simp (disch := fun_prop) [mBind_mPure_comp]

@[simp] theorem mBind_mMap_left {f : α → β} (hf : Measurable f) (x : m α)
    {g : β → m γ} (hg : Measurable g) :
    ((f <$>ₘ x) >>=ₘ fun b ↦ g b) = (x >>=ₘ fun a ↦ g (f a)) := by
  rw [← mBind_mPure_comp hf]
  simp (disch := fun_prop) only [mBind_assoc, mPure_mBind]

/--
`LawfulBindProd m σ` asserts that `mBind_mMap_left` holds for the map `a ↦ (a, s)` assuming
only that `a ↦ k (a, t)` is measurable for each fixed `t : σ`, rather than assuming
`k : α × σ → m β` is jointly measurable (which would be needed to apply `mBind_mMap_left`
directly).
-/
class LawfulBindProd (m : (α : Type u) → [MeasurableSpace α] → Type v) [MeasurableSpaceMonad m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] (σ : Type u) [MeasurableSpace σ] : Prop where
  /-- Pairing results with `s` before binding `k` is equivalent to binding `fun a ↦ k (a, s)`. -/
  mBind_mMap_prodMk {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (x : m α) (s : σ) (k : α × σ → m β) (hk : ∀ t, Measurable fun a ↦ k (a, t)) :
      ((fun a ↦ (a, s)) <$>ₘ x) >>=ₘ k = x >>=ₘ fun a ↦ k (a, s)

export LawfulBindProd (mBind_mMap_prodMk)

instance {σ : Type u} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ] :
    LawfulBindProd m σ where
  mBind_mMap_prodMk x _ _ hk :=
    mBind_mMap_left measurable_prodMk_right x (measurable_from_prod_countable_left hk)

instance {n : Type u → Type v} [Monad n] [LawfulMonad n]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad n α)]
    {σ : Type u} [MeasurableSpace σ] : LawfulBindProd (Monad.toMeasurableSpaceMonad n) σ where
  mBind_mMap_prodMk x s k _ := bind_map_left (fun a ↦ (a, s)) x k

end Lawful

end MeasureTheory
