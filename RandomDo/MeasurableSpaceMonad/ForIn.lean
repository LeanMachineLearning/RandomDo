/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1
and v4.38.0-rc1) and modified to work with measurable space monads. The original code is in the
following files of the `src` directory of Lean 4, with the notices below:
* `Init/Core.lean`
* `Init/Control/Basic.lean`
* `Init/While.lean`
* `Init/Internal/Order/While.lean`

Copyright (c) 2014 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Sebastian Ullrich

Copyright (c) 2020 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura

Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Embedding
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Option
public import Init.Internal.Order.While

import RandomDo.RDo.Core

/-!
# Iteration in measurable space monads

This file defines the typeclasses `MeasurableSpaceForIn` and `MeasurableSpaceForIn'`, the
`MeasurableSpaceMonad` analogues of Lean core's `ForIn` and `ForIn'`, respectively.

Instances of `MeasurableSpaceForIn` specify how to iterate over a collection of
elements, running a monadic loop body at each step while carrying a local state and allowing
early termination. These instances enable the use of `for x in xs rdo ...` in `rdo` notation.
`MeasurableSpaceForIn'` provides the same operation, but also passes the loop body a proof that the
current element belongs to the collection. It enables the use of `for h : x in xs rdo ...` in
`rdo` notation (as well as `for x in xs rdo ...` since a `MeasurableSpaceForIn'` instance also
provides a `MeasurableSpaceForIn` instance).

A `MeasurableSpaceLoop m` instance provides `mRepeatM`, the operation underlying `while p rdo`
and `repeat rdo`. The class `LawfulMeasurableSpaceLoop` states that `mRepeatM` satisfies the
loop equation whenever both the loop body and the loop are measurable.

## Implementation details

As in Lean core, a loop over `Lean.Loop` translates each `.yield` into `.inl` and each `.done`
into `.inr`. Core defines `repeatM` for every monad and uses `Lean.Order.MonadTail` to prove
that it satisfies the loop equation. For `Measure`, the analogue of `Lean.Order.MonadTail`
does not hold. Moreover, when the equation has several solutions, the choice matters.
For example, consider the following program.

```
noncomputable def sample : Measure ℕ := rdo
  repeat rdo
    let heads ← HasBernoulli.bernoulli (1 / 2 : ℝ)
    if heads then return 0
```

Here the loop equation is `μ = (1/2)δ₀ + (1/2)μ` which gives both `μ = δ₀` and `μ = ∞ • δ₀`
as solutions, but clearly we want the solution to be `μ = δ₀` (since this program should
terminate and return `0` with probability 1).

Each monad therefore supplies its own `mRepeatM`. Monads arising from
`Monad.toMeasurableSpaceMonad` inherit core's `repeatM`, while `Measure` sums the contributions
of all finite exit times.

The loop equation binds the first step to a continuation that may run the loop again.
To apply the monad laws we need this continuation to be measurable. For `Measure` this
follows from measurability of the loop body. Core's `repeatM` gives no such guarantee,
so we ask for measurability of the particular loop.
-/

@[expose] public section

namespace ForInStep

variable {α β : Type*}

/-- Case analysis for loop steps that applies the appropriate function `done` or `yield`
after checking which constructor is present. -/
protected def elim (done yield : α → β) : ForInStep α → β :=
  fun t ↦ ForInStep.casesOn t done yield

@[simp, grind =] theorem elim_done (done yield : α → β) (a : α) :
    ForInStep.elim done yield (.done a) = done a := rfl

@[simp, grind =] theorem elim_yield (done yield : α → β) (a : α) :
    ForInStep.elim done yield (.yield a) = yield a := rfl

end ForInStep

namespace MeasureTheory

universe uρ uα u v

instance instMeasurableSpaceForInStep {β : Type u} [mβ : MeasurableSpace β] :
    MeasurableSpace (ForInStep β) :=
  mβ.map ForInStep.yield ⊓ mβ.map ForInStep.done

section Measurable

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

@[fun_prop]
theorem measurable_forInStep_yield : Measurable (@ForInStep.yield β) := fun _ hs ↦ hs.1

@[fun_prop]
theorem measurable_forInStep_done : Measurable (@ForInStep.done β) := fun _ hs ↦ hs.2

@[fun_prop]
theorem measurable_fun_forInStep {f : ForInStep β → γ} (hd : Measurable (fun b ↦ f (.done b)))
    (hy : Measurable (fun b ↦ f (.yield b))) : Measurable f :=
  fun _ hs ↦ ⟨hy hs, hd hs⟩

@[fun_prop]
theorem measurable_fun_forInStep_option_prod {f : ForInStep (Option α × β) → γ}
    (hd : Measurable fun b ↦ f (.done (none, b)))
    (hr : Measurable fun p : α × β ↦ f (.done (some p.1, p.2)))
    (hy : Measurable fun b ↦ f (.yield (none, b)))
    (hx : Measurable fun p : α × β ↦ f (.yield (some p.1, p.2))) : Measurable f :=
  measurable_fun_forInStep (measurable_fun_option_prod hd hr) (measurable_fun_option_prod hy hx)

@[fun_prop]
theorem _root_.Measurable.forInStepElim {done yield : α → β} (hd : Measurable done)
    (hy : Measurable yield) : Measurable (ForInStep.elim done yield) :=
  measurable_fun_forInStep hd hy

/-- The measurable equivalence between the step types of `mForIn` and `mRepeatM` when the loop
state and result have the same type. It sends `.yield a` to `.inl a` (continue) and `.done a`
to `.inr a` (exit). -/
def _root_.MeasurableEquiv.forInStepEquivSum (α : Type*) [MeasurableSpace α] :
    ForInStep α ≃ᵐ α ⊕ α where
  toFun := ForInStep.elim Sum.inr Sum.inl
  invFun := Sum.elim ForInStep.yield ForInStep.done
  left_inv t := by cases t <;> rfl
  right_inv t := by cases t <;> rfl
  measurable_toFun := measurable_inr.forInStepElim measurable_inl
  measurable_invFun := measurable_forInStep_yield.sumElim measurable_forInStep_done

@[fun_prop]
theorem measurable_fun_prod_forInStep {f : α × ForInStep β → γ}
    (hd : Measurable fun p : α × β ↦ f (p.1, .done p.2))
    (hy : Measurable fun p : α × β ↦ f (p.1, .yield p.2)) : Measurable f := by
  rw [← ((MeasurableEquiv.refl α).prodCongr
    (MeasurableEquiv.forInStepEquivSum β).symm).measurable_comp_iff]
  exact measurable_fun_prod_sum hy hd

@[fun_prop] theorem measurable_forInStep_value : Measurable (@ForInStep.value β) :=
  measurable_fun_forInStep measurable_id measurable_id

@[fun_prop] theorem _root_.Measurable.forInStepCasesOn {s : α → ForInStep β} (hs : Measurable s)
    {done yield : α → β → γ} (hd : Measurable fun p : α × β ↦ done p.1 p.2)
    (hy : Measurable fun p : α × β ↦ yield p.1 p.2) :
    Measurable fun a ↦ ForInStep.casesOn (motive := fun _ ↦ γ) (s a) (done a) (yield a) := by
  refine Measurable.comp (g := fun p : α × ForInStep β ↦
    p.2.elim (done p.1) (yield p.1)) ?_ (measurable_id.prodMk hs)
  exact measurable_fun_prod_forInStep hd hy

end Measurable

/--
Monadic iteration in `rdo` blocks, using the `for x in xs rdo ...` notation.

The parameter `m` is the monad of the `rdo` block in which iteration is performed, `ρ` is the type
of the collection being iterated over, and `α` is the type of elements.
This is the measurable space analogue of `ForIn`.
-/
class MeasurableSpaceForIn (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (ρ : Type uρ) (α : outParam (Type uα)) where
  /--
  Monadically iterates over the contents of a collection `xs`, with a local state `b` and the
  possibility of early termination. This is the measurable space analogue of `ForIn.forIn`.
  -/
  mForIn {β : Type u} [MeasurableSpace β] (xs : ρ) (b : β) (f : α → β → m (ForInStep β)) : m β

export MeasurableSpaceForIn (mForIn)

/--
Monadic iteration in `rdo` blocks with a membership proof, using the `for h : x in xs rdo ...`
notation.

The parameter `m` is the monad of the `rdo` block in which iteration is performed, `ρ` is the type
of the collection being iterated over, `α` is the type of elements, and `d` is the specific
membership predicate to provide. This is the measurable space analogue of `ForIn'`.
-/
class MeasurableSpaceForIn' (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (ρ : Type uρ) (α : outParam (Type uα)) (d : outParam (Membership α ρ)) where
  /--
  Monadically iterates over the contents of a collection `xs`, with a local state `b` and the
  possibility of early termination. At each iteration, the body of the loop is provided with a
  proof that the current element is in the collection.
  This is the measurable space analogue of `ForIn'.forIn'`.
  -/
  mForIn' {β : Type u} [MeasurableSpace β] (xs : ρ) (b : β)
    (f : (a : α) → a ∈ xs → β → m (ForInStep β)) : m β

export MeasurableSpaceForIn' (mForIn')

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} {ρ : Type uρ} {α : Type uα}

/--
A `MeasurableSpaceForIn'` instance also provides a `MeasurableSpaceForIn` instance by ignoring the
membership proof. We set the priority to 500 so it is below the default.
-/
@[default_instance]
instance (priority := 500) instMeasurableSpaceForInOfForIn' {d : Membership α ρ}
    [MeasurableSpaceForIn' m ρ α d] : MeasurableSpaceForIn m ρ α where
  mForIn xs b f := mForIn' xs b fun a _ ↦ f a

@[simp] theorem mForIn'_eq_mForIn [d : Membership α ρ] [MeasurableSpaceForIn' m ρ α d]
    {β : Type u} [MeasurableSpace β] (xs : ρ) (b : β)
    (f : (a : α) → a ∈ xs → β → m (ForInStep β)) (g : (a : α) → β → m (ForInStep β))
    (h : ∀ a h b, f a h b = g a b) :
    mForIn' xs b f = mForIn xs b g := by
  simp only [mForIn]
  congr
  funext a ha b
  exact h a ha b

@[wf_preprocess] theorem mForIn_eq_mForIn' [d : Membership α ρ] [MeasurableSpaceForIn' m ρ α d]
    {β : Type u} [MeasurableSpace β] (xs : ρ) (b : β) (f : α → β → m (ForInStep β)) :
    mForIn xs b f = mForIn' xs b (fun x h ↦ binderNameHint x f <| binderNameHint h () <| f x) := by
  rfl

section Loop

/-- Unbounded iteration for measurable space monads, enabling `while` and `repeat` in `rdo`. -/
class MeasurableSpaceLoop (m : (α : Type u) → [MeasurableSpace α] → Type v) where
  /-- `mRepeatM f a` iterates `f` at `a`, recursing on `.inl` and terminating on `.inr`.
  Analogue of core's `repeatM`. -/
  mRepeatM {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] [Nonempty β]
    (f : α → m (α ⊕ β)) (a : α) : m β

export MeasurableSpaceLoop (mRepeatM)

/-- The body of `mRepeatM`. Run `f a`, recurse via `recur` on `.inl` and return on `.inr`. -/
abbrev mRepeatM.body {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpaceMonad m] (f : α → m (α ⊕ β)) (recur : α → m β) (a : α) : m β := rdo
  match ← f a with
  | .inl a' => recur a'
  | .inr b => return b

/-- Asserts that `mRepeatM` satisfies the loop equation whenever both the loop body and the
loop are measurable. -/
class LawfulMeasurableSpaceLoop (m : (α : Type u) → [MeasurableSpace α] → Type v)
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [MeasurableSpaceLoop m] : Prop where
  /--
  The loop satisfies its recursive equation whenever both `f` and `mRepeatM f` are measurable.
  If `f a` returns `.inl a'`, the loop continues with `mRepeatM f a'`. If it returns `.inr b`,
  the loop terminates with `mPure b`.
  -/
  mRepeatM_eq {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] [Nonempty β]
    {f : α → m (α ⊕ β)} (hf : Measurable f) (hloop : Measurable (mRepeatM f)) (a : α) :
    mRepeatM f a = mRepeatM.body f (mRepeatM f) a

instance {m : Type u → Type v} [Monad m] :
    MeasurableSpaceLoop (Monad.toMeasurableSpaceMonad m) where
  mRepeatM := repeatM

instance {m : Type u → Type v} [Monad m] [Lean.Order.MonadTail m]
    [∀ α, [MeasurableSpace α] → MeasurableSpace (Monad.toMeasurableSpaceMonad m α)] :
    LawfulMeasurableSpaceLoop (Monad.toMeasurableSpaceMonad m) where
  mRepeatM_eq _ _ a := repeatM.Internal.eq_of_monadTail a

variable {β : Type u} [MeasurableSpace β] [MeasurableSpaceMonad m]

/-- Turn a `ForInStep` loop body into a step of `mRepeatM`. -/
@[inline] def _root_.Lean.Loop.mForIn.step (f : β → m (ForInStep β)) (b : β) : m (β ⊕ β) := rdo
  match ← f b with
  | .done b' => return (.inr b')
  | .yield b' => return (.inl b')

/-- In `rdo` notation, `while` and `repeat` expand to `for _ in Lean.Loop.mk rdo ...`.
Starting from `init`, the loop runs `f ()` on the current state. If the result is `.yield b`,
the loop continues with state `b`. If the result is `.done b`, the loop returns `b`.
Analogue of core's `Lean.Loop.forIn`. -/
@[inline] protected def _root_.Lean.Loop.mForIn [MeasurableSpaceLoop m]
    (_ : Lean.Loop) (init : β) (f : Unit → β → m (ForInStep β)) : m β :=
  haveI : Nonempty β := ⟨init⟩
  mRepeatM (Lean.Loop.mForIn.step (f ())) init

instance [MeasurableSpaceLoop m] : MeasurableSpaceForIn m Lean.Loop Unit where
  mForIn := Lean.Loop.mForIn

@[fun_prop] theorem measurable_mForIn_loop [MeasurableSpaceLoop m] [MeasurableSpace (m β)]
    (l : Lean.Loop) {f : Unit → β → m (ForInStep β)}
    (hloop : ∀ [Nonempty β], Measurable (mRepeatM (Lean.Loop.mForIn.step (f ())))) :
    Measurable (fun b ↦ mForIn l b f) := by
  cases isEmpty_or_nonempty β
  · exact measurable_of_countable _
  · exact hloop

variable [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m]

@[fun_prop] theorem measurable_mForIn_step {f : β → m (ForInStep β)} (hf : Measurable f) :
    Measurable (Lean.Loop.mForIn.step f) := by
  fun_prop [Lean.Loop.mForIn.step]

theorem _root_.Lean.Loop.mForIn.step_mBind {γ : Type u} [MeasurableSpace γ]
    (f : β → m (ForInStep β)) (b : β) {g : β ⊕ β → m γ} (hg : Measurable g) :
    Lean.Loop.mForIn.step f b >>=ₘ g = f b >>=ₘ fun
      | .done b' => g (.inr b')
      | .yield b' => g (.inl b') := by
  rw [Lean.Loop.mForIn.step, mBind_assoc _ (by fun_prop) hg]
  exact MeasurableSpaceBind.mBind_congr fun t ↦ by cases t <;> exact mPure_mBind _ hg

theorem LawfulMeasurableSpaceLoop.mForIn_eq [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m]
    (l : Lean.Loop) (b : β) (f : β → m (ForInStep β)) (hf : Measurable f)
    (hloop : Measurable (fun b ↦ mForIn l b (fun _ ↦ f))) :
    mForIn l b (fun _ ↦ f) = f b >>=ₘ fun
      | .done b' => mPure b'
      | .yield b' => mForIn l b' (fun _ ↦ f) := by
  have : Nonempty β := ⟨b⟩
  have hrec : Measurable (mRepeatM (Lean.Loop.mForIn.step f)) := hloop
  simp only [mForIn, Lean.Loop.mForIn]
  rw [mRepeatM_eq (measurable_mForIn_step hf) hrec, mRepeatM.body,
    Lean.Loop.mForIn.step_mBind _ _ (by fun_prop)]

end Loop

end MeasureTheory
