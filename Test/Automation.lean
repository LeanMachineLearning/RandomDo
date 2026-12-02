/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.MeasurableSpaceMonad.Defs

/-!
# Proof automation for measurable space monads

These tests check that `simp` and `fun_prop` use the laws of an abstract measurable space monad.
-/

open MeasureTheory

universe u v

variable {m : (α : Type u) → [MeasurableSpace α] → Type v} [MeasurableSpaceMonad m]
  [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] [LawfulMeasurableSpaceMonad m]
  {α β γ : Type u} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

-- This checks that `simp` eliminates a bind after `mPure` using the supplied measurability
-- proof, without being told the name of the bind law.
example (a : α) {f : α → m β} {g : β → m γ} (hf : Measurable f) :
    ((mPure a : m α) >>=ₘ f) >>=ₘ g = f a >>=ₘ g := by
  simp [hf]

-- This checks that `fun_prop` combines the measurability rules for bind and map.
example {f : α → m β} {g : β → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : m α ↦ g <$>ₘ (x >>=ₘ f)) := by
  fun_prop
