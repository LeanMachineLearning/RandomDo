/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Order.CompleteBooleanAlgebra
public import Std.WP.Assertion

/-!
# Lower and upper expectation bounds

`ExpectationBounds` is the assertion language for `Measure`. A bound is stronger when its
lower bound is larger and its upper bound is smaller. We allow all pairs, including those
with the lower bound above the upper bound, so that the bounds form a complete lattice.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.WP

/-- Lower and upper expectation bounds. -/
@[ext]
structure ExpectationBounds where
  /-- The lower bound. -/
  lb : ℝ≥0∞
  /-- The upper bound. -/
  ub : ℝ≥0∞

namespace ExpectationBounds

/-- The product representation, with the upper bound ordered dually. -/
def equivProd : ExpectationBounds ≃ ℝ≥0∞ × OrderDual ℝ≥0∞ where
  toFun p := (p.lb, p.ub)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : CompleteDistribLattice ExpectationBounds :=
  equivProd.completeDistribLattice

instance : MeasurableSpace ExpectationBounds :=
  MeasurableSpace.comap equivProd inferInstance

/-- Specify a lower bound `l` and an upper bound `u`. -/
def between (l u : ℝ≥0∞) : ExpectationBounds := ⟨l, u⟩

/-- Specify a lower bound. -/
def atLeast (l : ℝ≥0∞) : ExpectationBounds := between l ∞

/-- Specify an upper bound. -/
def atMost (u : ℝ≥0∞) : ExpectationBounds := between 0 u

/-- Specify an exact expectation. -/
def exactly (x : ℝ≥0∞) : ExpectationBounds := between x x

@[simp, grind norm, vcgen_simp] theorem lb_between (l u : ℝ≥0∞) :
    (between l u).lb = l := rfl

@[simp, grind norm, vcgen_simp] theorem ub_between (l u : ℝ≥0∞) :
    (between l u).ub = u := rfl

@[simp, grind norm, vcgen_simp] theorem lb_atLeast (l : ℝ≥0∞) :
    (atLeast l).lb = l := rfl

@[simp, grind norm, vcgen_simp] theorem ub_atLeast (l : ℝ≥0∞) :
    (atLeast l).ub = ∞ := rfl

@[simp, grind norm, vcgen_simp] theorem lb_atMost (u : ℝ≥0∞) :
    (atMost u).lb = 0 := rfl

@[simp, grind norm, vcgen_simp] theorem ub_atMost (u : ℝ≥0∞) :
    (atMost u).ub = u := rfl

@[simp, grind norm, vcgen_simp] theorem lb_exactly (x : ℝ≥0∞) :
    (exactly x).lb = x := rfl

@[simp, grind norm, vcgen_simp] theorem ub_exactly (x : ℝ≥0∞) :
    (exactly x).ub = x := rfl

@[vcgen_simp] theorem lb_ite (p : Prop) [Decidable p] (s t : ExpectationBounds) :
    (if p then s else t).lb = if p then s.lb else t.lb :=
  apply_ite lb p s t

@[vcgen_simp] theorem ub_ite (p : Prop) [Decidable p] (s t : ExpectationBounds) :
    (if p then s else t).ub = if p then s.ub else t.ub :=
  apply_ite ub p s t

@[vcgen_simp] theorem lb_dite (p : Prop) [Decidable p] (s : p → ExpectationBounds)
    (t : ¬p → ExpectationBounds) :
    (if h : p then s h else t h).lb = if h : p then (s h).lb else (t h).lb :=
  apply_dite lb p s t

@[vcgen_simp] theorem ub_dite (p : Prop) [Decidable p] (s : p → ExpectationBounds)
    (t : ¬p → ExpectationBounds) :
    (if h : p then s h else t h).ub = if h : p then (s h).ub else (t h).ub :=
  apply_dite ub p s t

@[vcgen_simp] theorem lb_cond (b : Bool) (s t : ExpectationBounds) :
    (bif b then s else t).lb = bif b then s.lb else t.lb :=
  Bool.apply_cond lb

@[vcgen_simp] theorem ub_cond (b : Bool) (s t : ExpectationBounds) :
    (bif b then s else t).ub = bif b then s.ub else t.ub :=
  Bool.apply_cond ub

@[fun_prop] theorem measurable_lb : Measurable lb := (comap_measurable equivProd).fst

@[fun_prop] theorem measurable_ub : Measurable ub := (comap_measurable equivProd).snd

@[fun_prop] theorem measurable_mk {α : Type*} [MeasurableSpace α]
    {l u : α → ℝ≥0∞} (hl : Measurable l) (hu : Measurable u) :
    Measurable (fun a ↦ mk (l a) (u a)) := measurable_comap_iff.mpr (hl.prodMk hu)

@[fun_prop] theorem measurable_between {α : Type*} [MeasurableSpace α]
    {l u : α → ℝ≥0∞} (hl : Measurable l) (hu : Measurable u) :
    Measurable (fun a ↦ between (l a) (u a)) := measurable_mk hl hu

@[fun_prop] theorem measurable_atLeast : Measurable atLeast := by fun_prop [atLeast]

@[fun_prop] theorem measurable_atMost : Measurable atMost := by fun_prop [atMost]

@[fun_prop] theorem measurable_exactly : Measurable exactly := by fun_prop [exactly]

noncomputable instance : Lean.Order.CompleteLattice ExpectationBounds where
  rel := (· ≤ ·)
  rel_refl := le_rfl
  rel_trans := le_trans
  rel_antisymm := le_antisymm
  has_sup s := ⟨sSup {x | s x}, fun _ ↦ sSup_le_iff⟩

open scoped Lean.Order

attribute [vcgen_simp] le_top zero_le

-- If a case split reveals the value of a bound, `grind` can then compute its projections
-- and discharge the trivial inequalities, even after `vcgen_simp` has run.
attribute [scoped grind] between atLeast atMost exactly
attribute [scoped grind .] le_top zero_le
attribute [scoped grind norm] lb_ite ub_ite

@[grind norm, vcgen_simp] theorem le_and_ge_iff (x y : ℝ≥0∞) :
    x ≤ y ∧ y ≤ x ↔ x = y := le_antisymm_iff.symm

@[simp] theorem le_iff (p q : ExpectationBounds) :
    p ≤ q ↔ p.lb ≤ q.lb ∧ q.ub ≤ p.ub := Iff.rfl

@[simp, grind norm, vcgen_simp] theorem rel_iff (p q : ExpectationBounds) :
    p ⊑ q ↔ p.lb ≤ q.lb ∧ q.ub ≤ p.ub := Iff.rfl

theorem atLeast_rel (l : ℝ≥0∞) (q : ExpectationBounds) :
    atLeast l ⊑ q ↔ l ≤ q.lb := by simp

theorem atMost_rel (u : ℝ≥0∞) (q : ExpectationBounds) :
    atMost u ⊑ q ↔ q.ub ≤ u := by simp

theorem exactly_rel_exactly (x y : ℝ≥0∞) :
    exactly x ⊑ exactly y ↔ x = y := by simp [le_and_ge_iff]

@[simp] theorem sup_eq_sSup (s : ExpectationBounds → Prop) :
    Lean.Order.CompleteLattice.sup s = sSup {x | s x} :=
  Lean.Order.is_sup_unique (Lean.Order.CompleteLattice.sup_spec s) (fun _ ↦ sSup_le_iff)

theorem meet_eq_inf (p q : ExpectationBounds) :
    Lean.Order.meet p q = min p q :=
  le_antisymm (le_inf (Lean.Order.meet_le_left p q) (Lean.Order.meet_le_right p q))
    (Lean.Order.le_meet _ p q inf_le_left inf_le_right)

@[simp, grind norm, vcgen_simp] theorem lb_meet (p q : ExpectationBounds) :
    (Lean.Order.meet p q).lb = min p.lb q.lb := by rw [meet_eq_inf]; rfl

@[simp, grind norm, vcgen_simp] theorem ub_meet (p q : ExpectationBounds) :
    (Lean.Order.meet p q).ub = max p.ub q.ub := by rw [meet_eq_inf]; rfl

@[simp, grind norm, vcgen_simp] theorem top_eq :
    Lean.Order.top = between ∞ 0 := by
  exact top_unique (Lean.Order.le_top (between ∞ 0))

@[simp, grind norm, vcgen_simp] theorem bot_eq :
    Lean.Order.bot = between 0 ∞ := by
  exact bot_unique (Lean.Order.bot_le (between 0 ∞))

@[simp, grind norm, vcgen_simp] theorem ofProp_eq_ite (p : Prop) [Decidable p] :
    Lean.Order.CompleteLattice.ofProp p =
      if p then between ∞ 0 else between 0 ∞ := by
  simp [Lean.Order.CompleteLattice.ofProp]

instance (p : ExpectationBounds) : Lean.Order.PreservesSup (Lean.Order.meet p) where
  map_sup s := by
    rw [sup_eq_sSup, meet_eq_inf, inf_sSup_eq, ← sSup_image]
    simp [meet_eq_inf, Set.image, eq_comm]

end ExpectationBounds

end MeasureTheory.WP
