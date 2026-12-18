/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import RandomDo.Tactic.RDoMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.Polymorphic.Distributions.Measure.Distributions
public import RandomDo.WP.Measure.WP

/-!
# The `rdo_prob` tactic

This file defines `rdo_prob`, which proves `IsProbabilityMeasure prog` for an `rdo` program by
running `vcgen` with specifications stated as `⦃ exactly 1 ⦄ μ ⦃ fun _ ↦ exactly 1 ⦄`. The
specifications of the distributions are in their files.

A draw `μ >>=ₘ f` only needs `f a` to be a probability measure for almost every `a`. `vcgen` thus
hands back the goal `∀ᵐ a ∂μ, ⦃ exactly 1 ⦄ f a ⦃ fun _ ↦ exactly 1 ⦄`, and `rdo_prob` proves it
at a new point `a`, with the hypotheses that hold almost everywhere for `μ`.
-/

@[expose] public section

open Set Std.WP MeasureTheory MeasureTheory.WP MeasureTheory.WP.ExpectationBounds
  MeasureTheory.Internal Std.Internal ProbabilityTheory

namespace MeasureTheory.Measure

universe u

section Draws

variable {α : Type*} [MeasurableSpace α]

theorem prob_spec (μ : Measure α) [IsProbabilityMeasure μ] :
    ⦃ exactly 1 ⦄ μ ⦃ fun _ ↦ exactly 1 ⦄ :=
  (isProbabilityMeasure_iff_triple_one μ _).1 inferInstance

theorem prob_spec_of_univ_eq_one (μ : Measure α) (hμ : μ univ = 1) :
    ⦃ exactly 1 ⦄ μ ⦃ fun _ ↦ exactly 1 ⦄ :=
  (isProbabilityMeasure_iff_triple_one μ _).1 ⟨hμ⟩

theorem assertGadget_prob_spec (as : ExpectationBounds) :
    ⦃ exactly 1 ⦄ assertGadget (m := Measure) as ⦃ fun _ ↦ exactly 1 ⦄ :=
  (isProbabilityMeasure_iff_triple_one _ _).1
    (inferInstanceAs (IsProbabilityMeasure (mPure ⟨⟩ : Measure PUnit)))

/-- A draw followed by a continuation that gives probability measures almost everywhere. -/
theorem mBind_prob_spec {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f : α → Measure β} (hμ : ⦃ exactly 1 ⦄ μ ⦃ fun _ ↦ exactly 1 ⦄) (hf : Measurable f)
    (hprob : ∀ᵐ a ∂μ, ⦃ exactly 1 ⦄ f a ⦃ fun _ ↦ exactly 1 ⦄) :
    ⦃ exactly 1 ⦄ μ >>=ₘ f ⦃ fun _ ↦ exactly 1 ⦄ := by
  simp_rw [← isProbabilityMeasure_iff_triple_one] at hμ hprob ⊢
  exact isProbabilityMeasure_bind hf.aemeasurable hprob

end Draws

section ForIn

universe u₁ u₂

variable {ι : Type u₁} {σ : Type (max u₁ u₂)} [MeasurableSpace σ] {b : σ}
  {Pred : Type (max u₁ u₂)}

theorem mForIn_prob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι] [ForIn Id ρ ι]
    [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ} {f : ι → σ → Measure (ForInStep σ)}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hprob : ∀ a ∈ ForIn.toList xs, ∀ s, ⦃ exactly 1 ⦄ f a s ⦃ fun _ ↦ exactly 1 ⦄) :
    ⦃ exactly 1 ⦄ mForIn xs b f ⦃ fun _ ↦ exactly 1 ⦄ := by
  rw [PureMeasurableSpaceForIn.mForIn_eq xs b f hf]
  exact (isProbabilityMeasure_iff_triple_one _ _).1 <|
    mForIn_list_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
      (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) hf
      fun a ha s ↦ (isProbabilityMeasure_iff_triple_one _ _).2 (hprob a ha s)

theorem mForIn'_prob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, ⦃ exactly 1 ⦄ f a ha s ⦃ fun _ ↦ exactly 1 ⦄) :
    ⦃ exactly 1 ⦄ mForIn' xs b f ⦃ fun _ ↦ exactly 1 ⦄ := by
  rw [PureMeasurableSpaceForIn'.mForIn'_eq xs b f hf]
  exact (isProbabilityMeasure_iff_triple_one _ _).1 <|
    mForIn'_list_induction (IsProbabilityMeasure ·) (fun _ ↦ inferInstance)
      (fun _ hη h ↦ isProbabilityMeasure_bind hη.aemeasurable (.of_forall h)) (fun a _ ↦ hf a _)
      fun a _ s ↦ (isProbabilityMeasure_iff_triple_one _ _).2 (hprob a _ s)

theorem mForInPureWithInvariant_prob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι]
    [ForIn Id ρ ι] [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ}
    {f : ι → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hprob : ∀ a ∈ ForIn.toList xs, ∀ s, ⦃ exactly 1 ⦄ f a s ⦃ fun _ ↦ exactly 1 ⦄) :
    ⦃ exactly 1 ⦄ mForInPureWithInvariant xs b f inv ⦃ fun _ ↦ exactly 1 ⦄ :=
  mForIn_prob_spec hf hprob

theorem mForInPureWithInvariant'_prob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hprob : ∀ a (ha : a ∈ xs) s, ⦃ exactly 1 ⦄ f a ha s ⦃ fun _ ↦ exactly 1 ⦄) :
    ⦃ exactly 1 ⦄ mForInPureWithInvariant' xs b f inv ⦃ fun _ ↦ exactly 1 ⦄ :=
  mForIn'_prob_spec hf hprob

end ForIn

end MeasureTheory.Measure

-- Scoped to `rdo_prob`. `prob_spec` and `prob_spec_of_univ_eq_one` are tried after the other
-- specifications, whose priority is at least `low`, and before `Measure.spec` (priority `0`). The
-- other ones are tried before the specifications of `vcgen`, whose priority is `default`.
scoped[RDo.Prob] attribute [spec low - 2] MeasureTheory.Measure.prob_spec_of_univ_eq_one
scoped[RDo.Prob] attribute [spec low - 1] MeasureTheory.Measure.prob_spec
scoped[RDo.Prob] attribute [spec default + 100] MeasureTheory.Measure.mForIn_prob_spec
  MeasureTheory.Measure.mForIn'_prob_spec MeasureTheory.Measure.mForInPureWithInvariant_prob_spec
  MeasureTheory.Measure.mForInPureWithInvariant'_prob_spec
  MeasureTheory.Measure.assertGadget_prob_spec MeasureTheory.Measure.mBind_prob_spec

end

public meta section

open Lean Meta Elab Tactic

namespace RDo.Tactic

/-- `rdo_prob` proves `IsProbabilityMeasure prog` for an `rdo` program in the `Measure` monad. It
closes the side goals with `assumption`, `rdo_measurable` or `norm_num`, and leaves the others.
After a draw from `μ`, it uses the hypotheses `∀ᵐ a ∂μ, q a`. `rdo_prob [h₁, …, hₙ]` also uses
the specifications and definitions `hᵢ`. -/
syntax (name := rdoProb) "rdo_prob" (" [" ident,* "]")? : tactic

/-- `rdo_prob_ae_intro` turns a goal `∀ᵐ a ∂μ, p a` into `p a` for a new point `a`, with the
facts `q a` of the hypotheses `∀ᵐ a ∂μ, q a`. -/
syntax (name := rdoProbAEIntro) "rdo_prob_ae_intro" : tactic

elab_rules : tactic
  | `(tactic| rdo_prob_ae_intro) => withMainContext do
    let some (_, _, l) := (← whnfR (← getMainTarget)).app3? ``Filter.Eventually
      | throwError "the goal does not hold almost everywhere"
    let mut facts := #[]
    for h in ← getLCtx do
      if h.isImplementationDetail then continue
      -- A hypothesis `∀ x, ∀ᵐ a ∂μ x, q x a` is taken at the `x` that gives the filter of the goal.
      let saved ← saveState
      let (xs, _, type) ← forallMetaTelescopeReducing (← instantiateMVars h.type)
      if let some (_, _, l') := (← whnfR type).app3? ``Filter.Eventually then
        if ← withReducible (isDefEq l l') then
          let fact ← instantiateMVars (mkAppN h.toExpr xs)
          if !fact.hasExprMVar then
            facts := facts.push (← Term.exprToSyntax fact)
            continue
      saved.restore
    evalTactic (← `(tactic| filter_upwards [$facts,*]))
    evalTactic (← `(tactic| intros))

/-- `rdo_prob_vcgen [h₁, …, hₙ]` runs `vcgen` with the specifications of `rdo_prob` and the `hᵢ`,
then deals with the side goals as `rdo_prob` does. -/
syntax (name := rdoProbVCGen) "rdo_prob_vcgen" " [" ident,* "]" : tactic

macro_rules
  | `(tactic| rdo_prob_vcgen [$ids,*]) => do
    let specs ← ids.getElems.mapM fun h ↦ `(Parser.Tactic.simpLemma| $h:term)
    `(tactic| (
      -- To avoid warning about `vcgen` being experimental.
      open RDo.Prob in set_option experimental.vcgen true in vcgen [$specs,*]
      all_goals try first
        | assumption
        | (rdo_prob_ae_intro; rdo_prob_vcgen [$ids,*])
        | rdo_measurable [$ids,*]
        | norm_num))

macro_rules
  | `(tactic| rdo_prob) => `(tactic| rdo_prob [])
  | `(tactic| rdo_prob [$ids,*]) => `(tactic| (
      intros
      refine (MeasureTheory.Measure.isProbabilityMeasure_iff_triple_one _ Lean.Order.bot).2 ?_
      rdo_prob_vcgen [$ids,*]))

end RDo.Tactic

end
