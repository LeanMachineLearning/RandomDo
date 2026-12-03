/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TestNext.MeasureSamplers
public import RandomDo.MeasurableSpaceMonad.Lift
public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.Constructions
import Lean.Elab.Tactic.VCGen

/-!
# A binomial sampler using monadic state

This example combines core `StateM` actions and Bernoulli sampling through `mLiftM`. Its target
is `MStateT ℕ Measure`: running a program produces a measure on its return value and final state.
The sampler increments the state when a coin succeeds and returns the final state. From initial
state `s`, its joint distribution is `(s + K, s + K)` for `K` with distribution `Bin(n, p)`.
Starting at zero and discarding the final state gives the existing `binomialSampler`.

## Proposed API (pending review)

The supporting transformer, lifts, WP interpretation, and normalization rules are kept in this
test file for assessment. `MStateT` cannot supply this transformer: its base must be a core
monad, whereas `Measure` is a measurable space monad. The new transformer's state representation
and WP interpretation follow core's `StateT`. Its lawful instances require countable state with
measurable singletons, as in `MStateT`; they use the supplied measurable spaces throughout.
The WP construction also follows the state interpretation in `TestNext.WP.State`.

The main specification uses the existing generic list-loop rule and unchanged `vcgen`, with
assertions `ℕ → ℝ≥0∞`. The invariant describes the expected final reward from the remaining
coin flips. The normalization proof is separate: `is_markov` currently does not handle these
state-transformer expressions. Both proofs use general rules, without unrolling the sampler
or introducing a binomial-specific loop rule.

For review, begin with `binomialState`, `binomialState_spec`, and `binomialState_run` at the bottom.
The transformer and its proposed support precede them. Distribution lemmas come from the
`ForMathlib` section of `TestNext.MeasureSamplers`.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli Std.WP
open Lean.Order (PredTrans)
open scoped ENNReal NNReal ProbabilityTheory

namespace TestNext.StateMeasure

universe u v w w'

-- Core has no measurable-space parameters. The representation is otherwise the same.
#check StateT

/-- State transformer over a measurable space monad. -/
def MStateT (σ : Type u) [MeasurableSpace σ]
    (m : (α : Type u) → [MeasurableSpace α] → Type v)
    (α : Type u) [MeasurableSpace α] := σ → m (α × σ)

namespace MStateT

variable {σ : Type u} [MeasurableSpace σ]
  {m : (α : Type u) → [MeasurableSpace α] → Type v}
  {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]

#check StateT.run

/-- Run a stateful program, returning its result and final state. -/
def run (x : MStateT σ m α) (s : σ) : m (α × σ) := x s

-- Core has no measurable-space counterparts. Use the product space on function values,
-- including for the adapted core monad; no discrete space is imposed on return types.
instance : MeasurableSpace (StateM σ α) :=
  inferInstanceAs (MeasurableSpace (σ → α × σ))

instance : MeasurableSpace (Monad.toMeasurableSpaceMonad (StateM σ) α) :=
  inferInstanceAs (MeasurableSpace (StateM σ α))

instance [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] :
    MeasurableSpace (MStateT σ m α) :=
  inferInstanceAs (MeasurableSpace (σ → m (α × σ)))

-- Measurability facts have no core counterparts. Evaluation at a fixed state is measurable;
-- joint evaluation uses the countability and measurable-singleton assumptions.
@[fun_prop] theorem measurable_run
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)] (s : σ) :
    Measurable (fun x : MStateT σ m α => x.run s) := measurable_pi_apply s

@[fun_prop] theorem measurable_run_uncurry
    [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]
    [Countable σ] [MeasurableSingletonClass σ] :
    Measurable (fun p : MStateT σ m α × σ => p.1.run p.2) :=
  measurable_id.uncurry

#check StateT.pure
#check StateT.bind

instance [MeasurableSpaceMonad m] : MeasurableSpaceMonad (MStateT σ m) where
  mPure a s := mPure (a, s)
  mBind x f s := x s >>=ₘ fun (a, s') => f a s'

#check StateT.run_pure

@[simp] theorem run_mPure [MeasurableSpaceMonad m] (a : α) (s : σ) :
    (mPure a : MStateT σ m α).run s = mPure (a, s) := rfl

#check StateT.run_bind

@[simp] theorem run_mBind [MeasurableSpaceMonad m]
    (x : MStateT σ m α) (f : α → MStateT σ m β) (s : σ) :
    (x >>=ₘ f).run s = x.run s >>=ₘ fun p => (f p.1).run p.2 := rfl

variable [MeasurableSpaceMonad m]

#check StateT.run'

/-- Run a stateful program, discarding its final state. -/
def run' (x : MStateT σ m α) (s : σ) : m α := Prod.fst <$>ₘ x.run s

#check StateT.lift

/-- Lift an action of the base monad, preserving the state. -/
def lift (x : m α) : MStateT σ m α := fun s =>
  x >>=ₘ fun a => mPure (a, s)

-- No dedicated core counterpart: this embeds a whole pure state action into the
-- transformer. It preserves that action's state update, unlike lifting an action of the base.
/-- Lift a core `StateM` action, preserving its returned value and state update. -/
def liftState (x : StateM σ α) : MStateT σ m α := fun s => mPure (x.run s)

instance : MeasurableSpaceMonadLift m (MStateT σ m) := ⟨lift⟩

-- These equations expose our lift implementations to `vcgen`. Core has dedicated unfolding
-- support for `MonadLiftT`; the measurable lift currently needs explicit specification rules.
#check Std.WP.Spec.UnfoldLift.monadLift_trans
#check Std.WP.Spec.UnfoldLift.monadLift_refl

@[simp, spec] theorem mLiftM_eq_lift (x : m α) :
    (mLiftM x : MStateT σ m α) = lift x := rfl

variable [∀ α, [MeasurableSpace α] → MeasurableSpace (m α)]

section Lawful

variable [LawfulMeasurableSpaceMonad m]

@[fun_prop] theorem measurable_lift : Measurable (lift (σ := σ) (m := m) (α := α)) := by
  unfold lift
  fun_prop

@[fun_prop] theorem measurable_liftState :
    Measurable (liftState (σ := σ) (m := m) (α := α)) := by
  unfold liftState StateT.run
  fun_prop

variable [Countable σ] [MeasurableSingletonClass σ]

-- The monad laws follow pointwise from the base laws. Countable state makes evaluation
-- at the newly returned state measurable, which core does not need to establish.
#check StateT.instLawfulMonad

instance : LawfulMeasurableSpaceMonad (MStateT σ m) where
  mMap_const := rfl
  id_mMap x := funext fun s => mBind_mPure (x.run s)
  measurable_mPure := by
    intro α _
    apply Measurable.of_eval
    intro s
    exact measurable_mPure.comp (measurable_id.prodMk measurable_const)
  measurable_mBind hf := by
    apply Measurable.of_eval
    intro s
    exact (measurable_mBind hf.uncurry).comp (measurable_run s)
  mBind_mPure_comp _ _ := rfl
  mPure_mBind a f hf := funext fun s =>
    mPure_mBind (a, s) (f := fun p => (f p.1).run p.2) (by fun_prop)
  mBind_assoc x f g hf hg := funext fun s =>
    mBind_assoc (x.run s) (f := fun p => (f p.1).run p.2)
      (g := fun p => (g p.1).run p.2) (by fun_prop) (by fun_prop)

#check StateT.instLawfulMonadLift

instance : LawfulMeasurableSpaceMonadLift m (MStateT σ m) where
  measurable_mMonadLift := by
    intro α _
    exact measurable_lift
  mMonadLift_mPure a := funext fun s => mPure_mBind a (by fun_prop)
  mMonadLift_mBind {α} {β} _ _ x f hf := by
    funext s
    have h : Measurable (fun p : α × σ => (lift (σ := σ) (f p.1)).run p.2) := by
      fun_prop
    exact (mBind_assoc x (g := fun a => mPure (a, s)) hf (by fun_prop)).trans
      ((MeasurableSpaceBind.bind_congr (fun a => (mPure_mBind (a, s) h).symm)).trans
        (mBind_assoc x (f := fun a => mPure (a, s)) (by fun_prop) h).symm)

end Lawful

variable [Countable σ] [MeasurableSingletonClass σ]
  {Pred : Type w} {EPred : Type w'}
  [Assertion Pred] [MeasurableSpace Pred] [Assertion EPred]
  [WPMeasurableSpaceMonad m Pred EPred]

-- The interpretation is core's state interpretation: a postcondition receives both the
-- return value and final state. The additional obligations establish measurability.
#check Std.WP.StateT.wpInst
#check Std.WP.StateT.instWPMonad

instance : WPMeasurableSpaceMonad (MStateT σ m) (σ → Pred) EPred where
  toWP α :=
    { trans := fun x => PredTrans.pushArg (fun s => WP.trans (x.run s)) }
  measurable_wp hpost epost := by
    refine Measurable.of_eval fun s => ?_
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact (WPMeasurableSpaceMonad.measurable_wp hpost.uncurry epost).comp (measurable_run s)
  mPure_le_wp_mPure a post epost hpost s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact WPMeasurableSpaceMonad.mPure_le_wp_mPure (a, s) (fun p => post p.1 p.2) epost
      hpost.uncurry
  mBind_le_wp_mBind x f post epost hf hpost s := by
    simp only [WP.wp, WP.trans, PredTrans.apply_pushArg]
    exact WPMeasurableSpaceMonad.mBind_le_wp_mBind (x.run s) (fun p => (f p.1).run p.2)
      (fun p => post p.1 p.2) epost (by fun_prop) hpost.uncurry

-- Kept as an explicit rewrite: automatically exposing `run` here would obscure the
-- operation-level WP rules used below to simplify the verification conditions.
#check Std.WP.StateT.wp_apply_eq

theorem wp_apply (x : MStateT σ m α) (post : α → σ → Pred)
    (epost : EPred) (s : σ) :
    wp x post epost s = wp (x.run s) (fun p => post p.1 p.2) epost := by
  simp [WP.wp, WP.trans, PredTrans.apply_pushArg, -WP.trans_apply_eq]

#check Std.WP.Spec.monadLift_StateT

@[spec] theorem lift_spec (x : m α) (post : α → σ → Pred)
    (hpost : Measurable post) (epost : EPred) :
    Triple (lift (σ := σ) x) (fun s => wp x (fun a => post a s) epost) post epost := by
  constructor
  intro s
  rw [wp_apply]
  apply Lean.Order.PartialOrder.rel_trans ?_
    (WPMeasurableSpaceMonad.mBind_le_wp_mBind _ _ _ _ (by fun_prop) hpost.uncurry)
  apply WP.wp_monotone_post
  intro a
  exact WPMeasurableSpaceMonad.mPure_le_wp_mPure (a, s) _ _ hpost.uncurry

-- No dedicated core counterpart: a lifted pure state action is interpreted by applying
-- the postcondition to its result and final state.
@[spec] theorem liftState_spec (x : StateM σ α) (post : α → σ → Pred)
    (hpost : Measurable post) (epost : EPred) :
    Triple (liftState (m := m) x) (fun s => post (x.run s).1 (x.run s).2) post epost := by
  constructor
  intro s
  rw [wp_apply]
  exact WPMeasurableSpaceMonad.mPure_le_wp_mPure (m := m) (α := α × σ)
    (x.run s) _ _ hpost.uncurry

end MStateT

/-! ## Proposed support for the `Measure` specialization

There are no core analogues of the probability-measure rules. The WP equalities strengthen
our generic lower-bound rules because integration interprets pure and bind exactly. The list
normalization rule only propagates normalization through a finite loop; the sampler's actual
distribution is proved separately using `vcgen`.
-/

namespace MStateT

variable {σ α β : Type u} [MeasurableSpace σ] [MeasurableSpace α] [MeasurableSpace β]

-- This instance is intentionally restricted to the Measure base. When the base is itself
-- StateM, its usual base lift and this lift update different layers of state. Installing both
-- generically would make their overlapping instance types choose the meaning implicitly.
noncomputable instance : MeasurableSpaceMonadLift (Monad.toMeasurableSpaceMonad (StateM σ))
    (MStateT σ Measure) := ⟨liftState⟩

@[simp, spec] theorem mLiftM_eq_liftState (x : StateM σ α) :
    (mLiftM (m := Monad.toMeasurableSpaceMonad (StateM σ)) x : MStateT σ Measure α) =
      liftState x := rfl

theorem isProbabilityMeasure_mPure (a : α) (s : σ) :
    IsProbabilityMeasure ((mPure a : MStateT σ Measure α).run s) :=
  inferInstanceAs (IsProbabilityMeasure (dirac (a, s)))

theorem isProbabilityMeasure_lift (x : Measure α) [IsProbabilityMeasure x] (s : σ) :
    IsProbabilityMeasure ((lift x : MStateT σ Measure α).run s) := by
  apply isProbabilityMeasure_bind (by fun_prop)
  exact Filter.Eventually.of_forall fun a =>
    inferInstanceAs (IsProbabilityMeasure (dirac (a, s)))

theorem isProbabilityMeasure_liftState (x : StateM σ α) (s : σ) :
    IsProbabilityMeasure ((liftState x : MStateT σ Measure α).run s) :=
  inferInstanceAs (IsProbabilityMeasure (dirac (α := α × σ) (x.run s)))

variable [Countable σ] [MeasurableSingletonClass σ]

-- No dedicated core counterpart to `liftState`: its laws follow from pure's measurability
-- and the left identity law in the base monad.
instance : LawfulMeasurableSpaceMonadLift (Monad.toMeasurableSpaceMonad (StateM σ))
    (MStateT σ Measure) where
  measurable_mMonadLift := by
    intro α _
    exact measurable_liftState
  mMonadLift_mPure _ := rfl
  mMonadLift_mBind {α} {β} _ _ x f hf := by
    funext s
    have h : Measurable (fun p : α × σ => ((f p.1).run p.2).run) :=
      Measurable.uncurry (γ := β × σ) hf
    exact (mPure_mBind (m := Measure) (α := α × σ) (β := β × σ) (x.run s)
      (f := fun p => mPure ((f p.1).run p.2)) (measurable_mPure.comp h)).symm

@[simp] theorem wp_mPure (a : α) (post : α → σ → ℝ≥0∞) (hpost : Measurable post)
    (epost : EStack⟨⟩) :
    wp (mPure a : MStateT σ Measure α) post epost = post a := by
  funext s
  rw [wp_apply, Measure.wp_eq_lintegral]
  exact lintegral_dirac' (a, s) hpost.uncurry

@[simp] theorem wp_liftState (x : StateM σ α) (post : α → σ → ℝ≥0∞)
    (hpost : Measurable post) (epost : EStack⟨⟩) :
    wp (liftState (m := Measure) x) post epost = fun s => post (x.run s).1 (x.run s).2 := by
  funext s
  rw [wp_apply, Measure.wp_eq_lintegral]
  exact lintegral_dirac' (α := α × σ) (x.run s) hpost.uncurry

@[simp] theorem wp_mBind (x : MStateT σ Measure α) (f : α → MStateT σ Measure β)
    (hf : Measurable f) (post : β → σ → ℝ≥0∞) (hpost : Measurable post)
    (epost : EStack⟨⟩) :
    wp (x >>=ₘ f) post epost = wp x (fun a => wp (f a) post epost) epost := by
  funext s
  rw [wp_apply, run_mBind, mBind_def, wp_eq_lintegral,
    lintegral_bind (by fun_prop) (by exact hpost.uncurry.aemeasurable)]
  simp [wp_apply, wp_eq_lintegral]

@[simp] theorem wp_mMap (f : α → β) (x : MStateT σ Measure α) (hf : Measurable f)
    (post : β → σ → ℝ≥0∞) (hpost : Measurable post) (epost : EStack⟨⟩) :
    wp (f <$>ₘ x) post epost = wp x (fun a => post (f a)) epost := by
  rw [← mBind_mPure_comp hf, wp_mBind x _ (by fun_prop) post hpost]
  simp [hpost]

theorem isProbabilityMeasure_mBind (x : MStateT σ Measure α) (f : α → MStateT σ Measure β)
    (s : σ) (hx : IsProbabilityMeasure (x.run s)) (hf : Measurable f)
    (hprob : ∀ a s, IsProbabilityMeasure ((f a).run s)) :
    IsProbabilityMeasure ((x >>=ₘ f).run s) := by
  have := hx
  rw [run_mBind, mBind_def]
  exact isProbabilityMeasure_bind (by fun_prop)
    (Filter.Eventually.of_forall fun p => hprob p.1 p.2)

theorem isProbabilityMeasure_mMap (f : α → β) (x : MStateT σ Measure α) (s : σ)
    (hf : Measurable f) (hx : IsProbabilityMeasure (x.run s)) :
    IsProbabilityMeasure ((f <$>ₘ x).run s) := by
  rw [← mBind_mPure_comp hf]
  exact isProbabilityMeasure_mBind x _ s hx (by fun_prop)
    (fun a s => isProbabilityMeasure_mPure (f a) s)

theorem isProbabilityMeasure_mForIn {ι : Type*} (xs : List ι)
    (f : ι → α → MStateT σ Measure (ForInStep α))
    (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ b s, IsProbabilityMeasure ((f a b).run s)) (b : α) (s : σ) :
    IsProbabilityMeasure ((mForIn xs b f).run s) := by
  induction xs generalizing b s with
  | nil => simpa using isProbabilityMeasure_mPure b s
  | cons a xs ih =>
    have hxs : ∀ a ∈ xs, Measurable (f a) := fun a ha => hf a (by simp [ha])
    rw [List.mForIn_cons]
    refine isProbabilityMeasure_mBind _ _ s (hprob a (by simp) b s) ?_ ?_
    · exact measurable_fun_forInStep measurable_mPure (List.measurable_mForIn xs hxs)
    · intro r s'
      cases r with
      | done b => exact isProbabilityMeasure_mPure b s'
      | yield b => exact ih hxs (fun a ha => hprob a (by simp [ha])) b s'

end MStateT

/-! ## Stateful binomial sampler -/

/-- Perform `n` Bernoulli trials, incrementing the monadic state on success, then return it. -/
noncomputable def binomialState (n : ℕ) (p : unitInterval) : MStateT ℕ Measure ℕ := rdo
  for _ in List.range n rdo
    let success ← mLiftM (bernoulli (m := Measure) p)
    if success then
      mLiftM (m := Monad.toMeasurableSpaceMonad (StateM ℕ)) (modify (· + 1))
  mLiftM (m := Monad.toMeasurableSpaceMonad (StateM ℕ)) get

-- The two arguments of `Q` are the returned count and final state. The loop's `PUnit`
-- accumulator is unused: the count lives in the monad's state rather than a local `mut`.
lemma binomialState_spec (n : ℕ) (p : unitInterval) (Q : ℕ → ℕ → ℝ≥0∞) :
    ⦃ fun s => ∫⁻ k, Q (s + k) (s + k) ∂binomial n p ⦄ binomialState n p ⦃ Q ⦄ := by
  vcgen [binomialState, MeasureSamplers.bernoulli_spec] invariants
  | inv1 => fun _ suff _ s => ∫⁻ k, Q (s + k) (s + k) ∂binomial suff.length p
  all_goals first
    | exact Measurable.of_discrete
    | fun_prop (maxTransitionDepth := 2)
    | simp (disch := fun_prop (maxTransitionDepth := 2))
        [binomial_zero, pure]
  simp [lintegral_binomial_succ, Nat.add_comm, Nat.add_left_comm]

-- `is_markov` currently fails on the state-transformer expressions. These explicit
-- applications identify the normalization rules that its future support would need.
lemma binomialState_prob (n : ℕ) (p : unitInterval) (s : ℕ) :
    IsProbabilityMeasure ((binomialState n p).run s) := by
  unfold binomialState
  simp only [MStateT.mLiftM_eq_lift, MStateT.mLiftM_eq_liftState]
  apply MStateT.isProbabilityMeasure_mBind
  · apply MStateT.isProbabilityMeasure_mForIn
    · intro a ha
      fun_prop
    · intro a ha b s
      apply MStateT.isProbabilityMeasure_mBind
      · exact MStateT.isProbabilityMeasure_lift _ s
      · exact measurable_of_countable _
      · intro success s
        cases success with
        | false => exact MStateT.isProbabilityMeasure_mPure _ s
        | true =>
          apply MStateT.isProbabilityMeasure_mMap _ _ s (by fun_prop)
          exact MStateT.isProbabilityMeasure_liftState _ s
  · fun_prop
  · intro _ s
    exact MStateT.isProbabilityMeasure_liftState _ s

lemma binomialState_run (n : ℕ) (p : unitInterval) (s : ℕ) :
    (binomialState n p).run s = (binomial n p).map (fun k => (s + k, s + k)) := by
  have := binomialState_prob n p s
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  refine Measure.le_iff.mpr fun A hA => ?_
  have h := (binomialState_spec n p (fun a s => A.indicator 1 (a, s))).le_wp s
  rw [← lintegral_indicator_one hA, lintegral_map (by fun_prop) (by fun_prop)]
  simpa [MStateT.wp_apply, wp_eq_lintegral, lintegral_indicator_one hA] using h

lemma binomialState_run'_zero (n : ℕ) (p : unitInterval) :
    (binomialState n p).run' 0 = binomial n p := by
  rw [MStateT.run', ← mBind_mPure_comp measurable_fst, mBind_def]
  simp only [mPure_def]
  rw [bind_dirac_eq_map _ measurable_fst, binomialState_run,
    Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

lemma binomialState_eq_binomialSampler (n : ℕ) (p : unitInterval) :
    (binomialState n p).run' 0 = MeasureSamplers.binomialSampler n p := by
  rw [binomialState_run'_zero, MeasureSamplers.binomialSampler_eq_binomial]

/-! ## API observations

* `vcgen [binomialState, …]` works directly. The existing generic loop rule accepts the
  state-indexed assertion language; no changes to `WP/ForIn.lean` or to `vcgen` were needed.
* The two lifts have different meanings: sampling preserves the state, whereas lifting a
  `StateM` action preserves that action's update. Both satisfy the lawful lifting classes.
  The state-action lift is only registered for the `Measure` base, avoiding ambiguity with
  base-monad lifting when there are multiple state layers.
* Lifting remains explicit. In particular, a bare `StateM` result type does not reliably
  determine the constrained source monad, so the program names its adapter in `mLiftM`.
* The WP proof has the same binomial recurrence as the existing sampler. Its postcondition
  also tracks the final state, and correctness holds at every initial state, including zero.
* Normalization takes more manual work than in the direct `Measure` example. The general
  transformer rules above suffice, but the current `is_markov` tactic does not yet use them.
* `fun_prop (maxTransitionDepth := 2)` handles the generated `ForInStep` postcondition;
  the direct discreteness proof handles measurability goals on `ℕ` and `Bool`.
-/

end TestNext.StateMeasure
