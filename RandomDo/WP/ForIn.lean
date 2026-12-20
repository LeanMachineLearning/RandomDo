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
annotations used by `vcgen`.

In a loop with an early `return`, the invariant ranges over the mutable variables.
The return branch must establish the postcondition of the enclosing program. A `break` instead
establishes the exit invariant and execution continues after the loop.
-/

@[expose] public section

open Std.WP Lean.Order

universe u u₁ u₂ v w

namespace MeasureTheory.WP

open MeasurableSpaceMonadicWP (measurable_wp)

section ForIn

open MeasureTheory.Internal Std.Internal

universe uₚ uₑ

variable {α : Type u₁} {β : Type u₂}
  {m : (α : Type u₂) → [MeasurableSpace α] → Type v}
  {Pred : Type uₚ} {EPred : Type uₑ}
  [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [Lean.Order.PartialOrder EPred] [MeasurableSpace β]

section

variable [LawfulMeasurableSpaceMonad m] [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred]
  [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]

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

end

variable {γ δ : Type u₂} [MeasurableSpace γ] [MeasurableSpace δ]
  {kRet : Option γ × β → γ → m δ} {k : Option γ × β → m δ}
  {post : δ → Pred} {epost : EPred}

theorem _root_.Std.WP.Triple.mBind_earlyReturn
    [Lean.Order.PartialOrder Pred] [MeasurableSpace Pred]
    [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]
    {x : m (Option γ × β)} {pre : Pred} {mid : Option γ × β → Pred}
    (hx : ⦃ pre ⦄ x ⦃ mid; epost ⦄)
    (hRet : ∀ r b, mid (some r, b) ⊑ wp (kRet (some r, b) r) post epost)
    (hk : ∀ b, ⦃ mid (none, b) ⦄ k (none, b) ⦃ post; epost ⦄)
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hcont : Measurable fun b ↦ k (none, b)) (hpost : Measurable post) :
    ⦃ pre ⦄
      (x >>=ₘ fun s ↦ Break.runK s.1 (fun _ ↦ k s) (fun r ↦ kRet s r))
    ⦃ post; epost ⦄ := by
  refine Triple.mBind _ _ mid hx ?_ (measurable_fun_option_prod hcont hkRet) hpost
  rintro ⟨_ | r, b⟩
  · exact hk b
  · exact ⟨hRet r b⟩

theorem _root_.Std.WP.Triple.mForIn_loop_earlyReturn
    [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred] [MeasurableSpaceLoop m]
    [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]
    {l : Lean.Loop} {init : β} {f : Unit → Option γ × β → m (ForInStep (Option γ × β))}
    (inv : WhileInvariant β Pred) (hinv : Measurable (inv true))
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (exit : ∀ b, ⦃ inv true b ⦄ k (none, b) ⦃ post; epost ⦄)
    (loop :
      let inv' : WhileInvariant (Option γ × β) Pred := WhileInvariant.mk fun exit s ↦
        match s.1, exit with
        | none, _ => inv exit s.2
        | some x, true => wp (kRet s x) post epost
        | some _, false => ⊥
      Measurable (inv' true) →
        ⦃ inv' false (none, init) ⦄ mForIn l (none, init) f ⦃ inv' true; epost ⦄) :
    ⦃ inv false init ⦄
      (mForIn l (none, init) f >>=ₘ fun s ↦
        Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; epost ⦄ := by
  refine Triple.mBind_earlyReturn (loop ?_) (fun _ _ ↦ PartialOrder.rel_refl) exit hkRet hk hpost
  exact measurable_fun_option_prod hinv ((measurable_wp hpost _).comp hkRet)

@[spec default + 10]
theorem Spec.mBind_earlyReturn [LawfulMeasurableSpaceMonad m]
    [Lean.Order.PartialOrder Pred] [MeasurableSpaceMonadicWP m Pred EPred]
    {ε : Type u₂} [MeasurableSpace ε] {x : m (Option γ × β)} {g : δ → m ε} {post : ε → Pred}
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hg : Measurable g) :
    ⦃ wp (have __do_jp := fun v ↦ g v
          x >>=ₘ fun s ↦ Break.runK s.1
            (fun _ ↦ k s >>=ₘ __do_jp) (fun r ↦ kRet s r >>=ₘ __do_jp)) post epost ⦄
      ((x >>=ₘ fun s ↦ Break.runK s.1 (fun _ ↦ k s) (fun r ↦ kRet s r)) >>=ₘ g)
    ⦃ post; epost ⦄ := by
  constructor
  apply PartialOrder.rel_of_eq
  rw [mBind_assoc _ ?_ hg]
  · refine congrArg (wp · post epost) (congrArg _ (funext fun s ↦ ?_))
    rcases s with ⟨_ | r, b⟩ <;> rfl
  · exact measurable_fun_option_prod hk hkRet

variable [LawfulMeasurableSpaceMonad m] [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred]
  [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]

@[spec default + 10]
theorem Spec.mForIn_pure_earlyReturn {ρ : Type w}
    [MeasurableSpaceForIn m ρ α] [ForIn Id ρ α] [PureMeasurableSpaceForIn m ρ α]
    {xs : ρ} {init : β} {f : α → Option γ × β → m (ForInStep (Option γ × β))}
    (inv : Invariant α β Pred)
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hinv : Measurable (inv (ForIn.toList xs) []))
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) b,
      ⦃ inv pref (cur :: suff) b ⦄ f cur (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => inv (pref ++ [cur]) suff b'
          | .done (none, b') => inv (ForIn.toList xs) [] b'
          | .done (some x, b') => wp (kRet (some x, b') x) post epost
          | .yield (some _, _) => ⊥; epost ⦄)
    (exit : ∀ b, ⦃ inv (ForIn.toList xs) [] b ⦄ k (none, b) ⦃ post; epost ⦄) :
    ⦃ inv [] (ForIn.toList xs) init ⦄
    (mForIn xs (none, init) f >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; epost ⦄ := by
  let inv' : Invariant α (Option γ × β) Pred := fun pref suff s ↦
    match s.1, suff with
    | none, _ => inv pref suff s.2
    | some x, [] => wp (kRet s x) post epost
    | some _, _ :: _ => ⊥
  refine Triple.mBind_earlyReturn (mid := inv' (ForIn.toList xs) [])
    (Spec.mForIn_pure inv' hf
      (measurable_fun_option_prod hinv ((measurable_wp hpost _).comp hkRet))
      ?_) (fun _ _ ↦ PartialOrder.rel_refl) exit hkRet hk hpost
  rintro pref cur suff h ⟨_ | x, b⟩
  · refine ⟨Triple.entails_wp_of_post (step pref cur suff h b) ?_⟩
    rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> first | exact PartialOrder.rel_refl | exact bot_le _
  · exact ⟨bot_le _⟩

@[spec default + 10]
theorem Spec.mForIn'_pure_earlyReturn {ρ : Type w}
    {d : Membership α ρ} [MeasurableSpaceForIn' m ρ α d]
    [ForIn Id ρ α] [LawfulMemForInId ρ α] [PureMeasurableSpaceForIn' m ρ α]
    {xs : ρ} {init : β}
    {f : (a : α) → a ∈ xs → Option γ × β → m (ForInStep (Option γ × β))}
    (inv : Invariant α β Pred)
    (hf : ∀ a h, Measurable (f a h))
    (hinv : Measurable (inv (ForIn.toList xs) []))
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ pref cur suff (h : ForIn.toList xs = pref ++ cur :: suff) b,
      ⦃ inv pref (cur :: suff) b ⦄
      f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [h])) (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => inv (pref ++ [cur]) suff b'
          | .done (none, b') => inv (ForIn.toList xs) [] b'
          | .done (some x, b') => wp (kRet (some x, b') x) post epost
          | .yield (some _, _) => ⊥; epost ⦄)
    (exit : ∀ b, ⦃ inv (ForIn.toList xs) [] b ⦄ k (none, b) ⦃ post; epost ⦄) :
    ⦃ inv [] (ForIn.toList xs) init ⦄
    (mForIn' xs (none, init) f >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; epost ⦄ := by
  let inv' : Invariant α (Option γ × β) Pred := fun pref suff s ↦
    match s.1, suff with
    | none, _ => inv pref suff s.2
    | some x, [] => wp (kRet s x) post epost
    | some _, _ :: _ => ⊥
  refine Triple.mBind_earlyReturn (mid := inv' (ForIn.toList xs) [])
    (Spec.mForIn'_pure inv' hf
      (measurable_fun_option_prod hinv ((measurable_wp hpost _).comp hkRet))
      ?_) (fun _ _ ↦ PartialOrder.rel_refl) exit hkRet hk hpost
  rintro pref cur suff h ⟨_ | x, b⟩
  · refine ⟨Triple.entails_wp_of_post (step pref cur suff h b) ?_⟩
    rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> first | exact PartialOrder.rel_refl | exact bot_le _
  · exact ⟨bot_le _⟩

end ForIn

section MForInPure

universe uₚ uₑ

open MeasureTheory.Internal Std.Internal

variable {α : Type u₁} {β : Type u₂} {m : (α : Type u₂) → [MeasurableSpace α] → Type v}
  {Pred : Type uₚ} {EPred : Type uₑ} [MeasurableSpace β]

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

variable [MeasurableSpaceMonad m] [∀ γ, [MeasurableSpace γ] → MeasurableSpace (m γ)]
  [LawfulMeasurableSpaceMonad m] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]

section

variable [Lean.Order.PartialOrder Pred] [MeasurableSpaceMonadicWP m Pred EPred]
  [MeasurableSpaceMonadicWP.IsLaxDistrib m]

@[spec] theorem Spec.mForInPureWithInvariant {ρ : Type w}
    [MeasurableSpaceForIn m ρ α] [ForIn Id ρ α] [PureMeasurableSpaceForIn m ρ α]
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
      (WP.mForInPureWithInvariant xs init f inv)
      (inv [] (ForIn.toList xs) init)
      (fun b ↦ binderNameHint b (inv (ForIn.toList xs) []) <| inv (ForIn.toList xs) [] b) epost :=
  Spec.mForIn_pure inv hf hinv step

@[spec] theorem Spec.mForInPureWithInvariant' {ρ : Type w} {d : Membership α ρ}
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
      (WP.mForInPureWithInvariant' xs init f inv)
      (inv [] (ForIn.toList xs) init)
      (fun b ↦ binderNameHint b (inv (ForIn.toList xs) []) <| inv (ForIn.toList xs) [] b) epost :=
  Spec.mForIn'_pure inv hf hinv step

end

variable [Lean.Order.CompleteLattice Pred] [MeasurableSpaceMonadicWP m Pred EPred]
  [MeasurableSpaceMonadicWP.IsLaxDistrib m]
  {γ δ : Type u₂} [MeasurableSpace γ] [MeasurableSpace δ]
  {kRet : Option γ × β → γ → m δ} {k : Option γ × β → m δ}
  {post : δ → Pred} {epost : EPred}

@[spec default + 10]
theorem Spec.mForInPureWithInvariant_earlyReturn
    {ρ : Type w} [MeasurableSpaceForIn m ρ α] [ForIn Id ρ α] [PureMeasurableSpaceForIn m ρ α]
    {xs : ρ} {init : β}
    {f : α → Option γ × β → m (ForInStep (Option γ × β))}
    (inv : List α → List α → Option γ × β → Pred)
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hinv : Measurable fun b ↦ inv (ForIn.toList xs) [] (none, b))
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ pref cur suff (_h : ForIn.toList xs = pref ++ cur :: suff) b,
      ⦃ inv pref (cur :: suff) (none, b) ⦄ f cur (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => inv (pref ++ [cur]) suff (none, b')
          | .done (none, b') => inv (ForIn.toList xs) [] (none, b')
          | .done (some x, b') => wp (kRet (some x, b') x) post epost
          | .yield (some _, _) => ⊥; epost ⦄)
    (exit : ∀ b, ⦃ inv (ForIn.toList xs) [] (none, b) ⦄ k (none, b) ⦃ post; epost ⦄) :
    ⦃ inv [] (ForIn.toList xs) (none, init) ⦄
    (WP.mForInPureWithInvariant xs (none, init) f inv >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; epost ⦄ :=
  Spec.mForIn_pure_earlyReturn (fun pref suff b ↦ inv pref suff (none, b))
    hf hinv hkRet hk hpost step exit

@[spec default + 10]
theorem Spec.mForInPureWithInvariant'_earlyReturn
    {ρ : Type w} {d : Membership α ρ}
    [MeasurableSpaceForIn' m ρ α d] [ForIn Id ρ α] [LawfulMemForInId ρ α]
    [PureMeasurableSpaceForIn' m ρ α]
    {xs : ρ} {init : β}
    {f : (a : α) → a ∈ xs → Option γ × β → m (ForInStep (Option γ × β))}
    (inv : List α → List α → Option γ × β → Pred)
    (hf : ∀ a h, Measurable (f a h))
    (hinv : Measurable fun b ↦ inv (ForIn.toList xs) [] (none, b))
    (hkRet : Measurable fun p : γ × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ pref cur suff (h : ForIn.toList xs = pref ++ cur :: suff) b,
      ⦃ inv pref (cur :: suff) (none, b) ⦄
      f cur ((LawfulMemForInId.mem_toList_iff).mp (by simp [h])) (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => inv (pref ++ [cur]) suff (none, b')
          | .done (none, b') => inv (ForIn.toList xs) [] (none, b')
          | .done (some x, b') => wp (kRet (some x, b') x) post epost
          | .yield (some _, _) => ⊥; epost ⦄)
    (exit : ∀ b, ⦃ inv (ForIn.toList xs) [] (none, b) ⦄ k (none, b) ⦃ post; epost ⦄) :
    ⦃ inv [] (ForIn.toList xs) (none, init) ⦄
    (WP.mForInPureWithInvariant' xs (none, init) f inv >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; epost ⦄ :=
  Spec.mForIn'_pure_earlyReturn (fun pref suff b ↦ inv pref suff (none, b))
    hf hinv hkRet hk hpost step exit

end MForInPure

section Loop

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
  [LawfulMeasurableSpaceMonad m]
  [Lean.Order.CompleteLattice Pred] [MeasurableSpace Pred] [Lean.Order.PartialOrder EPred]
  [MeasurableSpaceMonadicWP m Pred EPred] [MeasurableSpaceMonadicWP.IsLaxDistrib m]

variable [MeasurableSpaceLoop m] [LawfulMeasurableSpaceLoop m]

@[spec] theorem Spec.mRepeatM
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
    rw [LawfulMeasurableSpaceLoop.mRepeatM_eq hf hloop init]
    apply Triple.le_wp
    refine Triple.mBind (f init) _ _ (step init n) ?_ (by fun_prop) hinv
    rintro (a' | b)
    · refine Triple.intro <| iSup_meet_le fun ma' ↦ ?_
      rw [meet_comm (P := measure.EvalsTo a' ma'), meet_assoc]
      exact CompleteLattice.ofProp_meet_le fun hlt ↦ ih ma' hlt
    · exact Triple.mPure b PartialOrder.rel_refl hinv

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
theorem Spec.mForInLoopWithInvariantAndVariant {Fun : Type} {γ : Type uγ'}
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
      (WP.mForInLoopWithInvariantAndVariant l init f (WhileInvariant.mk inv) measure)
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold WP.mForInLoopWithInvariantAndVariant
  exact Spec.mForIn_loop (Variant.ofMeasure measure) inv einv hf hloop hinv step

@[spec low]
theorem Spec.mForInLoopWithInvariant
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
      (WP.mForInLoopWithInvariant l init f (WhileInvariant.mk inv))
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold WP.mForInLoopWithInvariant
  exact Spec.mForIn_loop measure inv einv hf hloop hinv step

@[spec]
theorem Spec.mForInLoopWithVariant {Fun : Type} {γ : Type uγ'}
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
      (WP.mForInLoopWithVariant l init f measure)
      (inv false init)
      (fun b ↦ binderNameHint b (inv true) <| inv true b)
      einv := by
  unfold WP.mForInLoopWithVariant
  exact Spec.mForIn_loop (Variant.ofMeasure measure) inv einv hf hloop hinv step

variable {ω δ : Type u} [MeasurableSpace ω] [MeasurableSpace δ]
  {l : Lean.Loop} {init : β} {f : Unit → Option ω × β → m (ForInStep (Option ω × β))}
  {kRet : Option ω × β → ω → m δ} {k : Option ω × β → m δ} {post : δ → Pred}
  [∀ P : Pred, PreservesSup (meet P)]

@[spec default + 10]
theorem Spec.mForIn_loop_earlyReturn
    (measure : Variant (Option ω × β) Pred)
    (inv : WhileInvariant β Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun s ↦ mForIn l s f))
    (hinv : Measurable (inv true))
    (hkRet : Measurable fun p : ω × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ b (mb : measure.γ),
      ⦃ measure.EvalsTo (none, b) mb ⊓ inv false b ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => measure.EvalsBelow (none, b') mb ⊓ inv false b'
          | .done (none, b') => inv true b'
          | .done (some x, b') => wp (kRet (some x, b') x) post einv
          | .yield (some _, _) => ⊥; einv ⦄)
    (exit : ∀ b, ⦃ inv true b ⦄ k (none, b) ⦃ post; einv ⦄) :
    ⦃ inv false init ⦄
    (mForIn l (none, init) f >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; einv ⦄ := by
  apply Triple.mForIn_loop_earlyReturn inv hinv hkRet hk hpost exit
  intro inv' hinv'
  apply Spec.mForIn_loop measure inv' einv hf hloop hinv'
  rintro ⟨_ | x, b⟩ mb
  · refine ⟨Triple.entails_wp_of_post (step b mb) ?_⟩
    rintro (⟨_ | x, b'⟩ | ⟨_ | x, b'⟩) <;> first | exact PartialOrder.rel_refl | exact bot_le _
  · exact ⟨PartialOrder.rel_trans (meet_le_right _ _) (bot_le _)⟩

@[spec default + 10]
theorem Spec.mForInLoopWithInvariantAndVariant_earlyReturn
    {Fun : Type} {γ : Type uγ'}
    [NondetFun Pred Fun γ] [WellFoundedRelation γ]
    (measure : Option ω × β → Fun)
    (inv : Bool → Option ω × β → Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun s ↦ mForIn l s f))
    (hinv : Measurable fun b ↦ inv true (none, b))
    (hkRet : Measurable fun p : ω × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ b (mb : γ),
      ⦃ (Variant.ofMeasure (Pred := Pred) measure).EvalsTo (none, b) mb ⊓ inv false (none, b) ⦄
      f () (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') =>
            (Variant.ofMeasure (Pred := Pred) measure).EvalsBelow (none, b') mb ⊓
              inv false (none, b')
          | .done (none, b') => inv true (none, b')
          | .done (some x, b') => wp (kRet (some x, b') x) post einv
          | .yield (some _, _) => ⊥; einv ⦄)
    (exit : ∀ b, ⦃ inv true (none, b) ⦄ k (none, b) ⦃ post; einv ⦄) :
    ⦃ inv false (none, init) ⦄
    (WP.mForInLoopWithInvariantAndVariant l (none, init) f (WhileInvariant.mk inv) measure
      >>=ₘ fun s ↦ Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; einv ⦄ :=
  Spec.mForIn_loop_earlyReturn (Variant.ofMeasure measure)
    (WhileInvariant.mk fun exit b ↦ inv exit (none, b)) einv
    hf hloop hinv hkRet hk hpost step exit

@[spec default + 10]
theorem Spec.mForInLoopWithInvariant_earlyReturn
    (measure : Variant (Option ω × β) Pred)
    (inv : Bool → Option ω × β → Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun s ↦ mForIn l s f))
    (hinv : Measurable fun b ↦ inv true (none, b))
    (hkRet : Measurable fun p : ω × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ b (mb : measure.γ),
      ⦃ measure.EvalsTo (none, b) mb ⊓ inv false (none, b) ⦄ f () (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') => measure.EvalsBelow (none, b') mb ⊓ inv false (none, b')
          | .done (none, b') => inv true (none, b')
          | .done (some x, b') => wp (kRet (some x, b') x) post einv
          | .yield (some _, _) => ⊥; einv ⦄)
    (exit : ∀ b, ⦃ inv true (none, b) ⦄ k (none, b) ⦃ post; einv ⦄) :
    ⦃ inv false (none, init) ⦄
    (WP.mForInLoopWithInvariant l (none, init) f (WhileInvariant.mk inv) >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; einv ⦄ :=
  Spec.mForIn_loop_earlyReturn measure (WhileInvariant.mk fun exit b ↦ inv exit (none, b)) einv
    hf hloop hinv hkRet hk hpost step exit

@[spec default + 10]
theorem Spec.mForInLoopWithVariant_earlyReturn
    {Fun : Type} {γ : Type uγ'}
    [NondetFun Pred Fun γ] [WellFoundedRelation γ]
    (measure : Option ω × β → Fun)
    (inv : WhileInvariant β Pred)
    (einv : EPred)
    (hf : Measurable (f ())) (hloop : Measurable (fun s ↦ mForIn l s f))
    (hinv : Measurable (inv true))
    (hkRet : Measurable fun p : ω × β ↦ kRet (some p.1, p.2) p.1)
    (hk : Measurable fun b ↦ k (none, b)) (hpost : Measurable post)
    (step : ∀ b (mb : γ),
      ⦃ (Variant.ofMeasure (Pred := Pred) measure).EvalsTo (none, b) mb ⊓ inv false b ⦄
      f () (none, b)
      ⦃ fun r ↦ match r with
          | .yield (none, b') =>
            (Variant.ofMeasure (Pred := Pred) measure).EvalsBelow (none, b') mb ⊓ inv false b'
          | .done (none, b') => inv true b'
          | .done (some x, b') => wp (kRet (some x, b') x) post einv
          | .yield (some _, _) => ⊥; einv ⦄)
    (exit : ∀ b, ⦃ inv true b ⦄ k (none, b) ⦃ post; einv ⦄) :
    ⦃ inv false init ⦄
    (WP.mForInLoopWithVariant l (none, init) f measure >>=ₘ fun s ↦
      Break.runK s.1 (fun _ ↦ k s) (fun x ↦ kRet s x))
    ⦃ post; einv ⦄ :=
  Spec.mForIn_loop_earlyReturn (Variant.ofMeasure measure) inv einv
    hf hloop hinv hkRet hk hpost step exit

end Loop

end MeasureTheory.WP
