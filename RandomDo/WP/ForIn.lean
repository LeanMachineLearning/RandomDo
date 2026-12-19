/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré

This file contains code copied from Lean 4 (https://github.com/leanprover/lean4, v4.37.0-rc1
and v4.38.0-rc1) and modified to work with measurable space monads. The original code is in the
following files of the `src` directory of Lean 4, with the notices below:
* `Std/WP/Gadget/ForIn.lean`
* `Std/WP/Triple/SpecLemmas.lean`

Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastian Graf

Copyright (c) 2025 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladimir Gladshtein, Sebastian Graf
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.List
public import RandomDo.WP.MeasurableSpaceMonad
public import Std.WP.Gadget.ForIn

/-!
# Loop verification for measurable space monads

This file provides specifications for `rdo` loops and wrappers for the `invariant` and `decreasing`
annotations used by `vcgen`. Where possible, it follows core Lean's loop verification API.
-/

@[expose] public section

open Std.WP Lean.Order

universe u u₁ u₂ v w

namespace MeasureTheory.WP

section ForIn

universe uₚ uₑ

variable {α : Type u₁} {β : Type u₂}
  {m : (α : Type u₂) → [MeasurableSpace α] → Type v}
  {Pred : Type uₚ} {EPred : Type uₑ}
  [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred] [Lean.Order.CompleteLattice EPred]
  [WPMeasurableSpaceMonad m Pred EPred]
  [MeasurableSpace β]

@[spec] theorem Spec.mForIn'_list
    {xs : List α} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a h, Measurable (f a h)) (hinv : Measurable (inv xs []))
    (step : ∀ pref cur suff (h : xs = pref ++ cur :: suff) b,
      Triple
        (f cur (by simp [h]) b)
        (inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv xs [] b')
        epost) :
    Triple (mForIn' xs init f) (inv [] xs init) (fun b ↦ inv xs [] b) epost := by
  suffices h : ∀ pref suff (hxs : xs = pref ++ suff),
      Triple
        (mForIn' (m := m) suff init (fun a ha ↦ f a (by simp [hxs, ha])))
        (inv pref suff init)
        (fun b ↦ inv xs [] b)
        epost
    from h [] xs rfl
  intro pref suff hxs
  induction suff generalizing pref init with
  | nil =>
    apply Triple.mPure _ _ hinv
    simp [hxs, PartialOrder.rel_refl]
  | cons x suff ih =>
    rw [List.mForIn'_cons]
    refine Triple.mBind _ _ _ (step _ _ _ hxs init) ?_ (by fun_prop) hinv
    rintro (b | b)
    · exact Triple.mPure b (by rfl) hinv
    · exact ih (pref := pref ++ [x]) (by simp [hxs])

@[spec] theorem Spec.mForIn_list
    {xs : List α} {init : β} {f : α → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a ∈ xs, Measurable (f a)) (hinv : Measurable (inv xs []))
    (step : ∀ pref cur suff (_h : xs = pref ++ cur :: suff) b,
      Triple
        (f cur b)
        (inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv xs [] b')
        epost) :
    Triple (mForIn xs init f) (inv [] xs init) (fun b ↦ inv xs [] b) epost :=
  Spec.mForIn'_list inv hf hinv step

open MeasureTheory.Internal Std.Internal

@[spec low + 10] theorem Spec.mForIn'_pure {ρ : Type w} {d : Membership α ρ}
    [MeasurableSpaceForIn' m ρ α d] [ForIn Id ρ α] [LawfulMemForInId ρ α]
    [PureMeasurableSpaceForIn' m ρ α]
    {xs : ρ} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a h, Measurable (f a h)) (hinv : Measurable (inv (ForIn.toList xs) []))
    (step : ∀ pref cur suff (h : ForIn.toList xs = pref ++ cur :: suff) b,
      Triple
        (f cur (LawfulMemForInId.mem_toList_iff.mp (by simp [h])) b)
        (inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv (ForIn.toList xs) [] b')
        epost) :
    Triple (mForIn' xs init f) (inv [] (ForIn.toList xs) init)
      (fun b ↦ inv (ForIn.toList xs) [] b) epost := by
  rw [PureMeasurableSpaceForIn'.mForIn'_eq xs init f hf]
  exact Spec.mForIn'_list inv (fun a _ ↦ hf a _) hinv step

@[spec low + 10] theorem Spec.mForIn_pure {ρ : Type w} [MeasurableSpaceForIn m ρ α] [ForIn Id ρ α]
    [PureMeasurableSpaceForIn m ρ α]
    {xs : ρ} {init : β} {f : α → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hinv : Measurable (inv (ForIn.toList xs) []))
    (step : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) b,
      Triple
        (f cur b)
        (inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv (ForIn.toList xs) [] b')
        epost) :
    Triple (mForIn xs init f) (inv [] (ForIn.toList xs) init)
      (fun b ↦ inv (ForIn.toList xs) [] b) epost := by
  rw [PureMeasurableSpaceForIn.mForIn_eq xs init f hf]
  exact Spec.mForIn_list inv hf hinv step

end ForIn

section MForInPure

variable {α : Type u₁} {β : Type (max u₁ u₂)}
  {m : (α : Type (max u₁ u₂)) → [MeasurableSpace α] → Type v}
  {Pred : Type (max u₁ u₂)} [MeasurableSpace β]

set_option linter.unusedVariables false in
/-- An `mForIn` loop annotated with its loop invariant, which `vcgen` reads from the `inv`
argument. It is definitionally `mForIn xs init f`, so the annotation is erased at runtime. The
invariant ranges over the elements consumed so far, the elements remaining, and the loop state.
Analogue of core Lean's `Std.WP.Gadget.forInPureWithInvariant`. -/
@[inline, nolint unusedArguments]
def mForInPureWithInvariant {ρ : Type w} [MeasurableSpaceForIn m ρ α]
    (xs : ρ) (init : β) (f : α → β → m (ForInStep β))
    (inv : Invariant α β Pred) : m β :=
  mForIn xs init f

set_option linter.unusedVariables false in
/-- A membership-aware `mForIn'` loop annotated with its loop invariant, which `vcgen` reads from
the `inv` argument. It is definitionally `mForIn' xs init f`, so the annotation is erased at
runtime. The invariant ranges over the elements consumed so far, the elements remaining, and the
loop state. Analogue of core Lean's `Std.WP.Gadget.forInPureWithInvariant'`. -/
@[inline, nolint unusedArguments]
def mForInPureWithInvariant' {ρ : Type w} {d : Membership α ρ}
    [MeasurableSpaceForIn' m ρ α d] (xs : ρ) (init : β)
    (f : (a : α) → a ∈ xs → β → m (ForInStep β))
    (inv : Invariant α β Pred) : m β :=
  mForIn' xs init f

open MeasureTheory.Internal Std.Internal

variable {EPred : Type (max u₁ u₂)}
  [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred] [Lean.Order.CompleteLattice EPred]
  [WPMeasurableSpaceMonad m Pred EPred]

@[spec] theorem Spec.mForInPure {ρ : Type w} [MeasurableSpaceForIn m ρ α] [ForIn Id ρ α]
    [PureMeasurableSpaceForIn m ρ α]
    {xs : ρ} {init : β} {f : α → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hinv : Measurable (inv (ForIn.toList xs) []))
    (step : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) b,
      Triple
        (f cur b)
        (binderNameHint pref inv <| binderNameHint suff (inv pref) <|
          binderNameHint cur f <| binderNameHint b (inv pref (cur :: suff)) <|
          inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv (ForIn.toList xs) [] b') epost) :
    Triple
      (mForInPureWithInvariant xs init f inv)
      (inv [] (ForIn.toList xs) init)
      (fun b ↦ binderNameHint b (inv (ForIn.toList xs) []) <| inv (ForIn.toList xs) [] b) epost :=
  Spec.mForIn_pure inv hf hinv step

@[spec] theorem Spec.mForInPure' {ρ : Type w} {d : Membership α ρ}
    [MeasurableSpaceForIn' m ρ α d] [ForIn Id ρ α] [LawfulMemForInId ρ α]
    [PureMeasurableSpaceForIn' m ρ α]
    {xs : ρ} {init : β} {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    (inv : Invariant α β Pred) {epost : EPred}
    (hf : ∀ a h, Measurable (f a h)) (hinv : Measurable (inv (ForIn.toList xs) []))
    (step : ∀ pref cur suff (h : ForIn.toList xs = pref ++ cur :: suff) b,
      Triple
        (f cur (LawfulMemForInId.mem_toList_iff.mp (by simp [h])) b)
        (binderNameHint pref inv <| binderNameHint suff (inv pref) <|
          binderNameHint cur f <| binderNameHint b (inv pref (cur :: suff)) <|
          inv pref (cur :: suff) b)
        (fun r ↦ match r with
          | .yield b' => inv (pref ++ [cur]) suff b'
          | .done b' => inv (ForIn.toList xs) [] b') epost) :
    Triple
      (mForInPureWithInvariant' xs init f inv)
      (inv [] (ForIn.toList xs) init)
      (fun b ↦ binderNameHint b (inv (ForIn.toList xs) []) <| inv (ForIn.toList xs) [] b) epost :=
  Spec.mForIn'_pure inv hf hinv step

end MForInPure

end MeasureTheory.WP

section Loop

scoped[MeasureTheory.WP] attribute [vcgen_simp] Option.elim_none Option.elim_some

namespace Std.WP.WhileInvariant

variable {α : Type*}

/-- The exit assertion of a loop with no `break`. -/
@[simp, vcgen_simp]
noncomputable def returned {Pred : Type*} [Lean.Order.CompleteLattice Pred]
    (r : Option α) (post : α → Pred) : Pred :=
  r.elim bot post

@[grind norm]
theorem returned_iff (r : Option α) (post : α → Prop) :
    returned r post ↔ r ≠ none ∧ ∀ a, r = some a → post a := by
  cases r <;> simp [bot_prop_eq]

@[fun_prop]
theorem measurable_returned {Pred : Type*} [MeasurableSpace α] [MeasurableSpace Pred]
    [Lean.Order.CompleteLattice Pred] {post : α → Pred} (hpost : Measurable post) :
    Measurable (fun r ↦ returned r post) :=
  measurable_option_elim _ hpost

/-- An invariant for a `repeat` loop whose only exit is an early `return`. -/
noncomputable abbrev withEarlyReturn {σ Pred : Type*} [Lean.Order.CompleteLattice Pred]
    (onContinue : σ → Pred) (onReturn : α → Pred) : WhileInvariant (Option α × σ) Pred :=
  fun stopped (r, s) ↦
    if stopped then returned r onReturn else onContinue s

end Std.WP.WhileInvariant

namespace MeasureTheory.WP

universe uₚ uₑ uγ'

open Std.Internal Assertion

set_option linter.unusedVariables false in
/-- A `repeat` loop annotated with the loop invariant that `vcgen` reads from the `inv` argument.
It is definitionally `mForIn l init f`, so the annotation is erased at runtime. The invariant takes
the loop's `exit` flag, `false` while the loop iterates, and `true` once it's done.
Analogue of core Lean's `Std.WP.Gadget.forInLoopWithInvariant`. -/
@[inline, nolint unusedArguments]
def mForInLoopWithInvariant {β : Type u}
    {m : (α : Type u) → [MeasurableSpace α] → Type v} {Pred : Type uₚ}
    [MeasurableSpace β] [MeasurableSpaceMonad m] [MeasurableSpaceLoop m]
    (l : Lean.Loop) (init : β) (f : Unit → β → m (ForInStep β))
    (inv : WhileInvariant β Pred) : m β :=
  mForIn l init f

set_option linter.unusedVariables false in
/-- A `repeat` loop annotated with the termination measure that `vcgen` reads from the `var`
argument. It is definitionally `mForIn l init f`, so the annotation is erased at runtime.
The measure is the function a `Variant` is built from, so that the assertion language it evaluates
in is the one the specification is applied at.
Analogue of core Lean's `Std.WP.Gadget.forInLoopWithVariant`. -/
@[inline, nolint unusedArguments]
def mForInLoopWithVariant {β : Type u}
    {m : (α : Type u) → [MeasurableSpace α] → Type v} {Fun : Type}
    [MeasurableSpace β] [MeasurableSpaceMonad m] [MeasurableSpaceLoop m]
    (l : Lean.Loop) (init : β) (f : Unit → β → m (ForInStep β))
    (var : β → Fun) : m β :=
  mForIn l init f

set_option linter.unusedVariables false in
/-- A `repeat` loop annotated with the loop invariant and the termination measure that `vcgen` reads
from the `inv` and `var` arguments. It is definitionally `mForIn l init f`, so the annotations are
erased at runtime. The invariant takes the loop's `exit` flag, `false` while the loop iterates and
`true` once it is done. The measure is the function a `Variant` is built from, so that the
assertion language it evaluates in is the one the specification is applied at.
Analogue of core Lean's `Std.WP.Gadget.forInLoopWithInvariantAndVariant`. -/
@[inline, nolint unusedArguments]
def mForInLoopWithInvariantAndVariant {β : Type u}
    {m : (α : Type u) → [MeasurableSpace α] → Type v} {Pred : Type uₚ}
    {Fun : Type} [MeasurableSpace β] [MeasurableSpaceMonad m] [MeasurableSpaceLoop m]
    (l : Lean.Loop) (init : β) (f : Unit → β → m (ForInStep β))
    (inv : WhileInvariant β Pred) (var : β → Fun) : m β :=
  mForIn l init f

variable {α β : Type u} {m : (γ : Type u) → [MeasurableSpace γ] → Type v}
  {Pred : Type uₚ} {EPred : Type uₑ}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpaceMonad m]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
  [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred] [Lean.Order.CompleteLattice EPred]
  [WPMeasurableSpaceMonad m Pred EPred]

@[spec] theorem Spec.mRepeatM [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m]
    {init : α} {f : α → m (α ⊕ β)} [Nonempty β] [∀ P : Pred, PreservesSup (meet P)]
    (measure : Variant α Pred) (inv : RepeatInvariant α β Pred) (einv : EPred)
    (hf : Measurable f) (hloop : Measurable (mRepeatM f))
    (hinv : Measurable (fun b ↦ inv (.inr b)))
    (step : ∀ a (ma : measure.γ),
      Triple (f a) (measure.EvalsTo a ma ⊓ inv (.inl a))
        (fun r ↦ match r with
          | .inl a' => measure.EvalsBelow a' ma ⊓ inv (.inl a')
          | .inr b => inv (.inr b)) einv) :
    Triple (mRepeatM f init) (inv (.inl init)) (fun b ↦ inv (.inr b)) einv := by
  refine Triple.intro <| measure.le_of_total_le init ?_
  refine iSup_le _ _ fun n ↦ ?_
  induction n using measure.wf.induction generalizing init with
  | h n ih =>
    rw [LawfulMeasurableSpaceLoop.mRepeatM_eq hf init]
    apply Triple.le_wp
    refine Triple.mBind (f init) _ _ (step init n) ?_ (by fun_prop) hinv
    rintro (a' | b)
    · refine Triple.intro <| iSup_meet_le fun ma' ↦ ?_
      rw [meet_comm (P := measure.EvalsTo a' ma'), meet_assoc]
      exact CompleteLattice.ofProp_meet_le fun hlt ↦ ih ma' hlt
    · exact Triple.mPure b PartialOrder.rel_refl hinv

/-- Use `vcgen [Spec.mBind_earlyReturn]` with `WhileInvariant.withEarlyReturn` to avoid generating
a verification condition for the `unreachable!` after a `repeat` loop. -/
theorem Spec.mBind_earlyReturn (x : m (Option α × β)) (fallback : m α)
    (post : α → Pred) (epost : EPred) (hpost : Measurable post) :
    Triple (x >>=ₘ fun s ↦ Break.runK s.1 (fun _ ↦ fallback) MeasureTheory.mPure)
      (wp x (fun s ↦ WhileInvariant.returned s.1 post) epost) post epost := by
  refine Triple.mBind _ _ _ (Triple.intro PartialOrder.rel_refl) ?_ (by fun_prop) hpost
  rintro ⟨_ | r, _⟩
  · exact Triple.intro (bot_le _)
  · exact Triple.mPure r PartialOrder.rel_refl hpost

variable [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m]

@[spec low] theorem Spec.mForIn_loop
    {l : Lean.Loop} {init : β} {f : Unit → β → m (ForInStep β)}
    [∀ P : Pred, PreservesSup (meet P)]
    (measure : Variant β Pred) (inv : WhileInvariant β Pred) (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun b ↦ mForIn l b f))
    (hinv : Measurable (inv true))
    (step : ∀ b (mb : measure.γ),
      Triple (f () b) (measure.EvalsTo b mb ⊓ inv false b)
        (fun r ↦ match r with
          | .yield b' => measure.EvalsBelow b' mb ⊓ inv false b'
          | .done b' => inv true b') einv) :
    Triple (mForIn l init f) (inv false init) (fun b ↦ inv true b) einv := by
  refine Triple.intro <| measure.le_of_total_le init ?_
  refine iSup_le _ _ fun n ↦ ?_
  induction n using measure.wf.induction generalizing init with
  | h n ih =>
    rw [LawfulMeasurableSpaceLoop.mForIn_eq l init (f ()) hf hloop]
    apply Triple.le_wp
    refine Triple.mBind (f () init) _ _ (step init n) ?_ (by fun_prop) hinv
    rintro (b' | b')
    · exact Triple.mPure b' PartialOrder.rel_refl hinv
    · refine Triple.intro <| iSup_meet_le fun mb' ↦ ?_
      rw [meet_comm (P := measure.EvalsTo b' mb'), meet_assoc]
      exact CompleteLattice.ofProp_meet_le fun hlt ↦ ih mb' hlt

@[spec]
theorem Spec.mForInLoop_invariant_variant {Fun : Type} {γ : Type uγ'}
    {l : Lean.Loop} {init : β} {f : Unit → β → m (ForInStep β)}
    [NondetFun Pred Fun γ] [WellFoundedRelation γ] [∀ P : Pred, PreservesSup (meet P)]
    (measure : β → Fun)
    (inv : Bool → β → Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun b ↦ mForIn l b f))
    (hinv : Measurable (inv true))
    (step : ∀ b (mb : γ),
      Triple
        (f () b)
        (binderNameHint b (inv false) <|
          (Variant.ofMeasure (Pred := Pred) measure).EvalsTo b mb ⊓ inv false b)
        (fun r ↦ match r with
          | .yield b' =>
            (Variant.ofMeasure (Pred := Pred) measure).EvalsBelow b' mb ⊓ inv false b'
          | .done b' => inv true b')
        einv) :
    Triple
      (mForInLoopWithInvariantAndVariant l init f (WhileInvariant.mk inv) measure)
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold mForInLoopWithInvariantAndVariant
  exact Spec.mForIn_loop (Variant.ofMeasure measure) inv einv hf hloop hinv step

@[spec low]
theorem Spec.mForInLoop_invariant
    {l : Lean.Loop} {init : β} {f : Unit → β → m (ForInStep β)}
    [∀ P : Pred, PreservesSup (meet P)]
    (measure : Variant β Pred)
    (inv : Bool → β → Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun b ↦ mForIn l b f))
    (hinv : Measurable (inv true))
    (step : ∀ b (mb : measure.γ),
      Triple
        (f () b)
        (binderNameHint b (inv false) <| measure.EvalsTo b mb ⊓ inv false b)
        (fun r ↦ match r with
          | .yield b' => measure.EvalsBelow b' mb ⊓ inv false b'
          | .done b' => inv true b')
        einv) :
    Triple
      (mForInLoopWithInvariant l init f (WhileInvariant.mk inv))
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold mForInLoopWithInvariant
  exact Spec.mForIn_loop measure inv einv hf hloop hinv step

@[spec]
theorem Spec.mForInLoop_variant {Fun : Type} {γ : Type uγ'}
    {l : Lean.Loop} {init : β} {f : Unit → β → m (ForInStep β)}
    [NondetFun Pred Fun γ] [WellFoundedRelation γ] [∀ P : Pred, PreservesSup (meet P)]
    (measure : β → Fun)
    (inv : WhileInvariant β Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun b ↦ mForIn l b f))
    (hinv : Measurable (inv true))
    (step : ∀ b (mb : γ),
      Triple
        (f () b)
        (binderNameHint b (inv false) <|
          (Variant.ofMeasure (Pred := Pred) measure).EvalsTo b mb ⊓ inv false b)
        (fun r ↦ match r with
          | .yield b' =>
            (Variant.ofMeasure (Pred := Pred) measure).EvalsBelow b' mb ⊓ inv false b'
          | .done b' => inv true b')
        einv) :
    Triple
      (mForInLoopWithVariant l init f measure)
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold mForInLoopWithVariant
  exact Spec.mForIn_loop (Variant.ofMeasure measure) inv einv hf hloop hinv step

end MeasureTheory.WP

end Loop
