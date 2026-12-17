/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.DefEqTransformations
public meta import Mathlib.Tactic.FailIfNoProgress
public meta import Mathlib.Tactic.FunProp
public meta import RandomDo.Tactic.RDoSubprob.Backchain
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.WP.Measure.WP

/-!
# The `rdo_subprob` tactic

This file defines `rdo_subprob`, which proves `μ Set.univ ≤ 1` for an `rdo` program by running
`vcgen` with specifications for the mass, stated as `⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄`. The
masses of the draws that `vcgen` cannot take apart are proved from the hypotheses by
`backchain`, or after unfolding the program.
-/

@[expose] public section

open Set Std.WP MeasureTheory.WP MeasureTheory.WP.ExpectationBounds MeasureTheory.Internal
  Std.Internal

namespace MeasureTheory.Measure

universe u

variable {α : Type*} [MeasurableSpace α]

theorem apply_univ_le_one_iff_triple (μ : Measure α) :
    μ univ ≤ 1 ↔ ⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄ := by
  simp [triple_iff]

/-- `μ Set.univ ≤ 1`, irreducible so that `rdo_subprob` tells apart the draws left by
`subprob_spec`. -/
@[irreducible] def SubprobLeaf (μ : Measure α) : Prop := μ univ ≤ 1

theorem subprob_spec (μ : Measure α) (hμ : SubprobLeaf μ) :
    ⦃ atMost 1 ⦄ μ ⦃ fun _ ↦ atMost 1 ⦄ := by
  unfold SubprobLeaf at hμ
  exact (apply_univ_le_one_iff_triple μ).1 hμ

variable {ι : Type*} {σ : Type u} [MeasurableSpace σ] {b : σ}

theorem mForIn_subprob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι] [ForIn Id ρ ι]
    [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ} {f : ι → σ → Measure (ForInStep σ)}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hsub : ∀ a ∈ ForIn.toList xs, ∀ s, f a s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn xs b f ⦃ fun _ ↦ atMost 1 ⦄ := by
  rw [PureMeasurableSpaceForIn.mForIn_eq xs b f hf]
  exact (apply_univ_le_one_iff_triple _).1 (mForIn_list_apply_univ_le_one hf hsub)

theorem mForIn'_subprob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn' xs b f ⦃ fun _ ↦ atMost 1 ⦄ := by
  rw [PureMeasurableSpaceForIn'.mForIn'_eq xs b f hf]
  exact (apply_univ_le_one_iff_triple _).1
    (mForIn'_list_apply_univ_le_one (fun a _ ↦ hf a _) (fun a _ s ↦ hsub a _ s))

theorem mForIn_loop_subprob_spec {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForIn l b f ⦃ fun _ ↦ atMost 1 ⦄ :=
  (apply_univ_le_one_iff_triple _).1 (mForIn_loop_apply_univ_le_one hf hsub)

theorem mForInLoopWithInvariant_subprob_spec {Pred : Type*} {l : Lean.Loop}
    {f : Unit → σ → Measure (ForInStep σ)} {inv : WhileInvariant σ Pred}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithInvariant l b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

theorem mForInLoopWithVariant_subprob_spec {Fun : Type} {l : Lean.Loop}
    {f : Unit → σ → Measure (ForInStep σ)} {var : σ → Fun}
    (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithVariant l b f var ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

theorem mForInLoopWithInvariantAndVariant_subprob_spec {Pred : Type*} {Fun : Type}
    {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)} {inv : WhileInvariant σ Pred}
    {var : σ → Fun} (hf : Measurable (f ())) (hsub : ∀ s, f () s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInLoopWithInvariantAndVariant l b f inv var ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_loop_subprob_spec hf hsub

theorem assertGadget_subprob_spec (as : ExpectationBounds) :
    ⦃ atMost 1 ⦄ assertGadget (m := Measure) as ⦃ fun _ ↦ atMost 1 ⦄ :=
  (apply_univ_le_one_iff_triple _).1 (by simp [assertGadget, mPure])

section ForIn

universe u₁ u₂

variable {ι : Type u₁} {σ : Type (max u₁ u₂)} [MeasurableSpace σ] {b : σ}
  {Pred : Type (max u₁ u₂)}

theorem mForInPureWithInvariant_subprob_spec {ρ : Type*} [MeasurableSpaceForIn Measure ρ ι]
    [ForIn Id ρ ι] [PureMeasurableSpaceForIn Measure ρ ι] {xs : ρ}
    {f : ι → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a ∈ ForIn.toList xs, Measurable (f a))
    (hsub : ∀ a ∈ ForIn.toList xs, ∀ s, f a s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInPureWithInvariant xs b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn_subprob_spec hf hsub

theorem mForInPureWithInvariant'_subprob_spec {ρ : Type*} {d : Membership ι ρ}
    [MeasurableSpaceForIn' Measure ρ ι d] [ForIn Id ρ ι] [LawfulMemForInId ρ ι]
    [PureMeasurableSpaceForIn' Measure ρ ι] {xs : ρ}
    {f : (a : ι) → a ∈ xs → σ → Measure (ForInStep σ)} {inv : Invariant ι σ Pred}
    (hf : ∀ a (ha : a ∈ xs), Measurable (f a ha))
    (hsub : ∀ a (ha : a ∈ xs) s, f a ha s univ ≤ 1) :
    ⦃ atMost 1 ⦄ mForInPureWithInvariant' xs b f inv ⦃ fun _ ↦ atMost 1 ⦄ :=
  mForIn'_subprob_spec hf hsub

end ForIn

end MeasureTheory.Measure

-- Scoped to `rdo_subprob`. `subprob_spec` is tried after the other specifications, whose priority
-- is at least `low`, and before `Measure.spec` (priority `0`). The other ones are tried before the
-- specifications of `vcgen`, whose priority is `default` and which ask for an invariant.
scoped[RDo.Subprob] attribute [spec low - 1] MeasureTheory.Measure.subprob_spec
scoped[RDo.Subprob] attribute [spec default + 100] MeasureTheory.Measure.mForIn_subprob_spec
  MeasureTheory.Measure.mForIn'_subprob_spec MeasureTheory.Measure.mForIn_loop_subprob_spec
  MeasureTheory.Measure.mForInPureWithInvariant_subprob_spec
  MeasureTheory.Measure.mForInPureWithInvariant'_subprob_spec
  MeasureTheory.Measure.mForInLoopWithInvariant_subprob_spec
  MeasureTheory.Measure.mForInLoopWithVariant_subprob_spec
  MeasureTheory.Measure.mForInLoopWithInvariantAndVariant_subprob_spec
  MeasureTheory.Measure.assertGadget_subprob_spec

end

public meta section

open Lean Meta Elab Tactic MeasureTheory

namespace RDo.Tactic

/-- `rdo_subprob` proves `prog Set.univ ≤ 1` for an `rdo` program in the `Measure` monad, and the
measurability goals with `fun_prop`. The masses left by `vcgen` are proved by `backchain`, or
after unfolding the program. `rdo_subprob [h₁, …, hₙ]` also uses the specifications, lemmas and
definitions `hᵢ`. -/
syntax (name := rdoSubprob) "rdo_subprob" (" [" ident,* "]")? : tactic

/-- Unfold the definition heading `μ`, or the kernel `κ` of a coercion `⇑κ x`. Other projections,
such as `volume`, are not unfolded. -/
def unfoldProgram? (μ : Expr) : MetaM (Option Expr) := do
  let .const n _ := μ.getAppFn | return none
  if μ.isAppOfArity ``DFunLike.coe 6 then
    let some κ ← unfoldDefinition? μ.appFn!.appArg! | return none
    let f ← withReducibleAndInstances <| whnf (mkApp μ.appFn!.appFn! κ)
    -- When `κ` unfolds to another kernel, such as `Kernel.comap κ' g hg`, keep its coercion.
    let f := if f.getAppFn.isProj then mkApp μ.appFn!.appFn! κ else f
    return some (mkApp f μ.appArg!).headBeta
  if ← isProjectionFn n then return none
  unfoldDefinition? μ

/-- Unfold the program `μ` of a goal `μ Set.univ ≤ 1` with `unfoldProgram?`. -/
elab (name := rdoSubprobUnfold) "rdo_subprob_unfold" : tactic => liftMetaTactic1 fun g ↦ do
  let target ← instantiateMVars (← g.getType)
  let_expr LE.le _ _ lhs _ := target | throwError "not a goal `μ Set.univ ≤ 1`"
  let_expr DFunLike.coe _ _ _ _ μ _ := lhs | throwError "not a goal `μ Set.univ ≤ 1`"
  let some μ' ← unfoldProgram? μ | throwError "no definition heads{indentExpr μ}"
  return some (← g.replaceTargetDefEq (target.replace fun e ↦ if e == μ then μ' else none))

/-- `rdo_measurable` proves the measurability of a program `prog` in its last argument, through
`fun_prop`. -/
syntax (name := rdoMeasurable) "rdo_measurable" (" [" ident,* "]")? : tactic

macro_rules
  | `(tactic| rdo_subprob) => `(tactic| rdo_subprob [])
  | `(tactic| rdo_subprob [$ids,*]) => do
    let specs ← ids.getElems.mapM fun h ↦ `(Parser.Tactic.simpLemma| $h:term)
    -- The hypotheses, the lemmas given and `prob_le_one` prove a mass without unfolding it.
    let lemmas := (ids.getElems.map fun id ↦ (id : Term)).push (← `(prob_le_one))
    let close ← `(tactic| backchain [$lemmas,*])
    `(tactic| (intros; try beta_reduce); first
      | $close:tactic
      | refine (Measure.apply_univ_le_one_iff_triple _).2 ?_
        -- To avoid warning about `vcgen` being experimental.
        open RDo.Subprob in set_option experimental.vcgen true in vcgen [$specs,*]
        -- A goal `SubprobLeaf μ` means that `vcgen` could not take `μ` apart: it comes from
        -- `subprob_spec`, the fallback specification, which applies only when no other one takes
        -- the program. These are thus the only goals on which `rdo_subprob_unfold` makes sense.
        all_goals try first
          | rdo_measurable [$ids,*]
          | (unfold Measure.SubprobLeaf; first
              | $close:tactic
              | (rdo_subprob_unfold; rdo_subprob [$ids,*]))
          | rdo_subprob [$ids,*]
        all_goals try unfold Measure.SubprobLeaf)

end RDo.Tactic

end
