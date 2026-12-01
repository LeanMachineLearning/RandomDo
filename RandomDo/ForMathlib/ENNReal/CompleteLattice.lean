/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.CompletePartialOrder

/-!
# `ℝ≥0∞` is a complete lattice
-/

@[expose] public section

open scoped ENNReal Lean.Order

/-- `ℝ≥0∞`, ordered by `≤`, is a complete lattice in the sense of `Lean.Order`, hence an
assertion language for `Std.WP`. -/
instance : Lean.Order.CompleteLattice ℝ≥0∞ where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_sup c := ⟨sSup {x | c x}, fun _ ↦ ⟨fun h _ hy ↦ (le_sSup hy).trans h, sSup_le⟩⟩

@[simp] theorem ENNReal.rel_iff_le {a b : ℝ≥0∞} : a ⊑ b ↔ a ≤ b := .rfl
