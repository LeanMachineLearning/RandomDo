/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1
and v4.38.0-rc1) and modified to work with measurable space monads. The original code is in the
following files of the `src` directory of Lean 4, with the notices below:
* `Std/WP/Gadget/Assert.lean`
* `Std/WP/Monad/Basic.lean`
* `Std/WP/Triple/Monad.lean`
* `Std/WP/Triple/SpecLemmas.lean`

Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs
public import Std.WP.Triple.SpecLemmas
public import Std.WP.Monad.Instances
public import Std.WP.Gadget.Assert

/-!
# Weakest-precondition interpretations of measurable space monads

`MeasurableSpaceMonadicWP m Pred EPred` gives a `WP` interpretation of `m α` for every
measurable space `α`. The following laws apply to measurable continuations and postconditions.

* `MeasurableSpaceMonadicWP.IsLaxDistrib m` states that `wp` is measurable and that the
  verification rules for `mPure` and `mBind` are sound.
* `MeasurableSpaceMonadicWP.IsDistrib m` states that `wp` distributes exactly over `mPure`
  and `mBind`.
-/

@[expose] public section

open Lean.Order MeasureTheory Std.WP

universe u v w w'

variable {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {Pred : Type w} {EPred : Type w'}
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
  {pre : Pred} {epost : EPred}

/-- Restrict a predicate transformer to measurable postconditions. -/
def Lean.Order.PredTrans.onMeasurable
    [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
    (t : PredTrans Pred EPred α) (post : {Q : α → Pred // Measurable Q}) : EPred → Pred :=
  t.apply post.val

@[simp] theorem Lean.Order.PredTrans.onMeasurable_apply
    [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
    (t : PredTrans Pred EPred α) {post : α → Pred} (hpost : Measurable post) :
    t.onMeasurable ⟨post, hpost⟩ = t.apply post := rfl

namespace MeasureTheory

/-- The `WP` interpretation of all programs `m α` of a measurable space monad `m`.
Analogue of `Std.WP.MonadicWP`. -/
class MeasurableSpaceMonadicWP (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (Pred : outParam (Type w)) (EPred : outParam (Type w'))
    [Lean.Order.PartialOrder Pred] [Lean.Order.PartialOrder EPred] where
  /-- The interpretation of the programs `m α`. -/
  toWP : ∀ α, [MeasurableSpace α] → WP (m α) α Pred EPred

instance (priority := low) MeasurableSpaceMonadicWP.instWP
    [Lean.Order.PartialOrder Pred] [Lean.Order.PartialOrder EPred]
    [inst : MeasurableSpaceMonadicWP m Pred EPred] : WP (m α) α Pred EPred :=
  inst.toWP α

/-- `wp` is measurable and sound for `mPure` and `mBind`. For measurable `post` and `f`,
`post a` implies `wp (mPure a) post epost`, and
`wp x (fun a ↦ wp (f a) post epost) epost` implies `wp (x >>=ₘ f) post epost`. So a proof
of a program can proceed through proofs of its parts.
Analogue of `Std.WP.MonadicWP.IsLaxDistrib`. -/
class MeasurableSpaceMonadicWP.IsLaxDistrib (m : (α : Type u) → [MeasurableSpace α] → Type v)
    {Pred : outParam (Type w)} {EPred : outParam (Type w')}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
    [MeasurableSpaceMonadicWP m Pred EPred] : Prop where
  /-- A measurable postcondition gives a measurable weakest precondition. -/
  measurable_wp {α : Type u} [MeasurableSpace α] {post : α → Pred}
      (hpost : Measurable post) (epost : EPred) :
      Measurable (fun x : m α ↦ wp x post epost)
  /-- `pure a` implies the transformer of `mPure a` on measurable postconditions. -/
  mPure_le {α : Type u} [MeasurableSpace α] (a : α) :
    (pure a : PredTrans Pred EPred α).onMeasurable ⊑ (WP.trans (mPure (f := m) a)).onMeasurable
  /-- The `bind` of the transformers implies the transformer of `x >>=ₘ f`
  on measurable postconditions. -/
  mBind_le {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (x : m α) (f : α → m β) (hf : Measurable f) :
    (WP.trans x >>= fun a ↦ WP.trans (f a)).onMeasurable ⊑ (WP.trans (x >>=ₘ f)).onMeasurable

/-- `wp` distributes exactly over `mPure` and `mBind`. The sufficient conditions of
`MeasurableSpaceMonadicWP.IsLaxDistrib` are also necessary.
Analogue of `Std.WP.MonadicWP.IsDistrib`. -/
class MeasurableSpaceMonadicWP.IsDistrib (m : (α : Type u) → [MeasurableSpace α] → Type v)
    {Pred : outParam (Type w)} {EPred : outParam (Type w')}
    [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
    [MeasurableSpaceMonadicWP m Pred EPred] : Prop
    extends MeasurableSpaceMonadicWP.IsLaxDistrib m where
  /-- The transformer of `mPure a` is `pure a` on measurable postconditions. -/
  trans_mPure {α : Type u} [MeasurableSpace α] (a : α) :
    (WP.trans (mPure (f := m) a)).onMeasurable = (pure a : PredTrans Pred EPred α).onMeasurable
  /-- The transformer of `x >>=ₘ f` is the `bind` of the transformers
  on measurable postconditions. -/
  trans_mBind {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
      (x : m α) (f : α → m β) (hf : Measurable f) :
    (WP.trans (x >>=ₘ f)).onMeasurable = (WP.trans x >>= fun a ↦ WP.trans (f a)).onMeasurable
  mPure_le a := PartialOrder.rel_of_eq (trans_mPure a).symm
  mBind_le x f hf := PartialOrder.rel_of_eq (trans_mBind x f hf).symm

namespace MeasurableSpaceMonadicWP

export IsLaxDistrib (measurable_wp)

attribute [fun_prop] measurable_wp

variable [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
  [MeasurableSpaceMonadicWP m Pred EPred]

section Strict

variable [IsDistrib m]

theorem wp_mPure_eq (a : α) (post : α → Pred) (epost : EPred) (hpost : Measurable post) :
    wp (mPure (f := m) a) post epost = post a := by
  rw [← WP.trans_apply_eq, ← PredTrans.onMeasurable_apply _ hpost, IsDistrib.trans_mPure]
  simp [PredTrans.apply_Pure_pure]

theorem wp_mBind_eq (x : m α) (f : α → m β) (post : β → Pred) (epost : EPred)
    (hf : Measurable f) (hpost : Measurable post) :
    wp (x >>=ₘ f) post epost = wp x (fun a ↦ wp (f a) post epost) epost := by
  rw [← WP.trans_apply_eq, ← PredTrans.onMeasurable_apply _ hpost, IsDistrib.trans_mBind x f hf]
  simp [PredTrans.apply_Bind_bind]

end Strict

section Lax

variable [IsLaxDistrib m]

theorem le_wp_mPure (a : α) (post : α → Pred) (epost : EPred) (hpost : Measurable post) :
    post a ⊑ wp (mPure (f := m) a) post epost := by
  simpa [PredTrans.apply_Pure_pure] using IsLaxDistrib.mPure_le a ⟨post, hpost⟩ epost

theorem wp_wp_le_wp_mBind (x : m α) (f : α → m β) (post : β → Pred) (epost : EPred)
    (hf : Measurable f) (hpost : Measurable post) :
    wp x (fun a ↦ wp (f a) post epost) epost ⊑ wp (x >>=ₘ f) post epost := by
  simpa [PredTrans.apply_Bind_bind] using IsLaxDistrib.mBind_le x f hf ⟨post, hpost⟩ epost

theorem wp_le_wp_mMap [LawfulMeasurableSpaceMonad m]
    (f : α → β) (x : m α) (hf : Measurable f) :
    ∀ post epost, Measurable post →
      wp x (fun a ↦ post (f a)) epost ⊑ wp (f <$>ₘ x) post epost := by
  intro post epost hpost
  rw [← mBind_mPure_comp hf]
  apply PartialOrder.rel_trans; rotate_left
  · exact wp_wp_le_wp_mBind x (mPure <| f ·) post epost (by fun_prop) hpost
  apply WP.wp_mono_post
  intro a; exact le_wp_mPure (f a) post epost hpost

end Lax

end MeasurableSpaceMonadicWP

instance : MeasurableSpaceMonadicWP MId Prop EStack⟨⟩ where
  toWP _ := Id.wpInst

instance : MeasurableSpaceMonadicWP.IsDistrib MId where
  measurable_wp hpost _ := by
    simp only [WP.wp, WP.trans, PredTrans.apply_mk]
    exact hpost
  trans_mPure _ := rfl
  trans_mBind x f _ :=
    congrArg PredTrans.onMeasurable (MonadicWP.IsDistrib.trans_bind x f)

end MeasureTheory

section

variable [MeasurableSpaceMonad m] [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
  [MeasurableSpaceMonadicWP m Pred EPred]

namespace Std.WP.Triple

variable [MeasurableSpaceMonadicWP.IsLaxDistrib m]

theorem mPure {post : α → Pred} (a : α) (h : pre ⊑ post a) (hpost : Measurable post) :
    Triple (MeasureTheory.mPure (f := m) a) pre post epost :=
  ⟨PartialOrder.rel_trans h (MeasurableSpaceMonadicWP.le_wp_mPure a post epost hpost)⟩

theorem mBind {post : β → Pred} (x : m α) (f : α → m β) (mid : α → Pred)
    (hx : Triple x pre mid epost) (hf : ∀ a, Triple (f a) (mid a) post epost)
    (hf_meas : Measurable f) (hpost : Measurable post) :
    Triple (x >>=ₘ f) pre post epost :=
  ⟨PartialOrder.rel_trans hx.le_wp
    (PartialOrder.rel_trans
      (WP.wp_mono_post (fun a ↦ (hf a).le_wp))
      (MeasurableSpaceMonadicWP.wp_wp_le_wp_mBind x f post epost hf_meas hpost))⟩

theorem mMap [LawfulMeasurableSpaceMonad m] {post : β → Pred} (f : α → β) (x : m α)
    (h : Triple x pre (fun a ↦ post (f a)) epost)
    (hf : Measurable f) (hpost : Measurable post) :
    Triple (f <$>ₘ x) pre post epost :=
  ⟨PartialOrder.rel_trans h.le_wp
    (MeasurableSpaceMonadicWP.wp_le_wp_mMap f x hf post epost hpost)⟩

end Std.WP.Triple

namespace MeasureTheory.WP

attribute [scoped vcgen_simp] Option.elim_none Option.elim_some

section

variable [MeasurableSpaceMonadicWP.IsLaxDistrib m]

@[spec] theorem Spec.mPure (a : α) {post : α → Pred} (hpost : Measurable post) :
    Triple (MeasureTheory.mPure (f := m) a) (post a) post epost :=
  Triple.mPure a PartialOrder.rel_refl hpost

@[spec] theorem Spec.mBind (x : m α) (f : α → m β) {post : β → Pred}
    (hf : Measurable f) (hpost : Measurable post) :
    Triple (x >>=ₘ f) (wp x (fun a ↦ binderNameHint a f (wp (f a) post epost)) epost)
      post epost :=
  Triple.mBind x f (fun a ↦ wp (f a) post epost)
    (Triple.intro PartialOrder.rel_refl) (fun _ ↦ Triple.intro PartialOrder.rel_refl) hf hpost

@[spec] theorem Spec.mMap [LawfulMeasurableSpaceMonad m] (f : α → β) (x : m α) {post : β → Pred}
    (hf : Measurable f) (hpost : Measurable post) :
    Triple (f <$>ₘ x) (wp x (fun a ↦ post (f a)) epost) post epost :=
  Triple.mMap f x (Triple.intro PartialOrder.rel_refl) hf hpost

end

-- Why require `IsDistrib` when the proofs only need `IsLaxDistrib`?
-- Consider the `return x` branch of `if b then return x else return y`. The specs below
-- make `vcgen` ask us to prove `post x` directly. With `IsDistrib`, this is equivalent to
-- verifying `return x`. With only `IsLaxDistrib`, a user-supplied spec for `mPure` could
-- let us verify `return x` without proving `post x`, but `vcgen` would skip that spec.
variable [MeasurableSpaceMonadicWP.IsDistrib m] {post : β → Pred}

@[spec default + 20]
theorem Spec.mBind_ite_mPure (x : m α) (p : α → Prop) [∀ a, Decidable (p a)] (f g : α → β)
    (hf : Measurable (fun a ↦
      if p a then (MeasureTheory.mPure (f a) : m β) else MeasureTheory.mPure (g a)))
    (hpost : Measurable post) :
    ⦃ wp x (fun a ↦ if p a then post (f a) else post (g a)) epost ⦄
      (x >>=ₘ fun a ↦ if p a then MeasureTheory.mPure (f a) else MeasureTheory.mPure (g a))
    ⦃ post; epost ⦄ := by
  refine Triple.mBind _ _ _ (Triple.intro PartialOrder.rel_refl) ?_ hf hpost
  intro a
  split <;> exact Triple.mPure _ PartialOrder.rel_refl hpost

@[spec default + 20]
theorem Spec.mBind_dite_mPure (x : m α) (p : α → Prop) [∀ a, Decidable (p a)]
    (f : ∀ a, p a → β) (g : ∀ a, ¬p a → β)
    (hf : Measurable (fun a ↦
      if h : p a then (MeasureTheory.mPure (f a h) : m β) else MeasureTheory.mPure (g a h)))
    (hpost : Measurable post) :
    ⦃ wp x (fun a ↦ if h : p a then post (f a h) else post (g a h)) epost ⦄
      (x >>=ₘ fun a ↦ if h : p a then MeasureTheory.mPure (f a h) else MeasureTheory.mPure (g a h))
    ⦃ post; epost ⦄ := by
  refine Triple.mBind _ _ _ (Triple.intro PartialOrder.rel_refl) ?_ hf hpost
  intro a
  split <;> exact Triple.mPure _ PartialOrder.rel_refl hpost

@[spec default + 20]
theorem Spec.mBind_cond_mPure (x : m α) (p : α → Bool) (f g : α → β)
    (hf : Measurable (fun a ↦
      bif p a then (MeasureTheory.mPure (f a) : m β) else MeasureTheory.mPure (g a)))
    (hpost : Measurable post) :
    ⦃ wp x (fun a ↦ bif p a then post (f a) else post (g a)) epost ⦄
      (x >>=ₘ fun a ↦ bif p a then MeasureTheory.mPure (f a) else MeasureTheory.mPure (g a))
    ⦃ post; epost ⦄ := by
  refine Triple.mBind _ _ _ (Triple.intro PartialOrder.rel_refl) ?_ hf hpost
  intro a
  cases p a <;> exact Triple.mPure _ PartialOrder.rel_refl hpost

end MeasureTheory.WP

end

namespace MeasureTheory.WP

section

variable [MeasurableSpaceMonad m] [Lean.Order.PartialOrder Pred] [Lean.Order.PartialOrder EPred]
  [MeasurableSpaceMonadicWP m Pred EPred] {post : β → Pred}

@[spec default + 10]
theorem Spec.mBind_ite {c : Prop} [Decidable c] (t e : m α) (g : α → m β) :
    ⦃ wp (have __do_jp := fun v ↦ g v; ite c (t >>=ₘ __do_jp) (e >>=ₘ __do_jp)) post epost ⦄
      (ite c t e >>=ₘ g)
    ⦃ post; epost ⦄ := by
  constructor
  apply PartialOrder.rel_of_eq
  split <;> rfl

@[spec default + 10]
theorem Spec.mBind_dite {c : Prop} [Decidable c] (t : c → m α) (e : ¬c → m α) (g : α → m β) :
    ⦃ wp (have __do_jp := fun v ↦ g v
          dite c (fun h ↦ t h >>=ₘ __do_jp) (fun h ↦ e h >>=ₘ __do_jp)) post epost ⦄
      (dite c t e >>=ₘ g)
    ⦃ post; epost ⦄ := by
  constructor
  apply PartialOrder.rel_of_eq
  split <;> rfl

@[spec default + 10]
theorem Spec.mBind_cond (c : Bool) (t e : m α) (g : α → m β) :
    ⦃ wp (have __do_jp := fun v ↦ g v; cond c (t >>=ₘ __do_jp) (e >>=ₘ __do_jp)) post epost ⦄
      (cond c t e >>=ₘ g)
    ⦃ post; epost ⦄ := by
  constructor
  apply PartialOrder.rel_of_eq
  cases c <;> rfl

end

section Assert

variable [MeasurableSpaceMonad m] [Lean.Order.PartialOrder EPred]

set_option linter.unusedVariables false in
/-- A no-op computation used as a verification gadget to inject assertions into the program.

The `as` parameter is the assertion to be checked. At runtime, `assertGadget` is simply
`mPure ⟨⟩`. Analogue of core's `Std.WP.Gadget.assertGadget`. -/
@[nolint unusedArguments]
def assertGadget [Lean.Order.PartialOrder Pred] [MeasurableSpaceMonadicWP m Pred EPred]
    (as : Pred) : m PUnit := mPure ⟨⟩

@[fun_prop] theorem measurable_assertGadget [Lean.Order.PartialOrder Pred]
    [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpace (m PUnit)]
    {α : Type*} [MeasurableSpace α] (as : α → Pred) :
    Measurable (fun a ↦ assertGadget (m := m) (as a)) := measurable_const

@[spec] theorem Spec.assertGadget [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred]
    [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]
    (as : Pred) [Heyting Pred] {post : PUnit → Pred} :
    Triple (WP.assertGadget (m := m) as) (as ⊓ (as ⇨ post ⟨⟩)) post epost := by
  simpa [WP.assertGadget] using
    (Triple.mPure (m := m) (pre := as ⊓ (as ⇨ post ⟨⟩)) (post := post) (epost := epost)
      ⟨⟩ meet_himp_le (by fun_prop))

end Assert

end MeasureTheory.WP
