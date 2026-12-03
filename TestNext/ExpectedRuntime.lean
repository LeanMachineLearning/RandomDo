/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import TestNext.MeasureSamplers
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import RandomDo.MeasurableSpaceMonad.Lift
import Mathlib.Control.Monad.Writer
import Lean.Elab.Tactic.VCGen

/-!
# Correctness and expected cost of bounded randomized search

Try at most `n` independent Bernoulli tests of success probability `p`, stopping at the first
success. Return `true` on success and `false` when all attempts fail. A writer records one unit
before each test, including unsuccessful tests. Cost means the number of Bernoulli tests, not
wall-clock time; the probability of success and the number of tests are correlated.

Writing `q = 1 - p`, the proved joint distribution assigns mass `p * q^k` to `(true, k + 1)`
for `k < n`, and mass `q^n` to `(false, n)`. Consequently the success probability is `1 - q^n`
and the expected cost is `∑ k < n, q^k ≤ n`. These statements include `p = 0` and `n = 0`.

## Main definitions

* `CostM`: a writer over `Measure`, with an additive natural-number log.
* `search`: the `rdo` program, with an early return on success.

Begin review with `search`, `search_spec`, `search_joint_distribution`, and
`search_expected_cost`. The writer support precedes the program. The mathematical reference
law and its expectations are used to derive exact conclusions from the `vcgen` specification.

## Proposed supporting API (pending review)

The writer representation and operations follow mathlib's `Mathlib/Control/Monad/Writer.lean`,
with `Measure` as the constrained base and `(0, +)` as the log operations. Its monad laws,
measurable lift, WP instance, primitive specifications, and normalization rules are proved here.
No new production API or loop specification is introduced. The WP construction and normalization
rules also adapt the approach in `TestNext.StateMeasure`.

The assertion language is `ℕ → ℝ≥0∞`: assertions depend on the cost already spent. If a program
returns `(a, d)`, its postexpectation is evaluated at `Q a (c + d)`. This index belongs to the
proof; the program cannot read or reset its accumulated cost. `tell` merely adds to the log.
The `ForMathlib` section contains the missing measurable-singleton instance for `Option`.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli Std.WP
open Lean.Order (PredTrans)
open scoped ENNReal NNReal ProbabilityTheory

section ForMathlib

instance Option.instMeasurableSingletonClass {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] : MeasurableSingletonClass (Option α) where
  measurableSet_singleton x := by
    rw [Option.measurableSet_iff]
    cases x <;> simp [Set.preimage]

end ForMathlib

namespace TestNext.ExpectedRuntime

-- WriterT is in mathlib, not Lean core. The base here needs a measurable-space argument,
-- and the log is specifically additive ℕ rather than an arbitrary monoid.
#check WriterT

/-- A measure on the returned value and the total cost emitted by the program. -/
def CostM (α : Type) [MeasurableSpace α] := Measure (α × ℕ)

namespace CostM

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

#check WriterT.run

/-- Expose the joint distribution of the returned value and accumulated cost. -/
def run (x : CostM α) : Measure (α × ℕ) := x

instance : MeasurableSpace (CostM α) := inferInstanceAs (MeasurableSpace (Measure (α × ℕ)))

#check WriterT.monad

-- This is WriterT.monad with empty log 0 and append (+), using measurable-space operations.
noncomputable instance : MeasurableSpaceMonad CostM where
  mMap f x := x.map fun (a, c) => (f a, c)
  mPure a := dirac (a, 0)
  mBind x f := x.bind fun (a, c) => (f a).map fun (b, d) => (b, c + d)

#check WriterT.run_pure

@[simp] theorem run_mPure (a : α) : (mPure a : CostM α).run = dirac (a, 0) := rfl

#check WriterT.run_map

@[simp] theorem run_mMap (f : α → β) (x : CostM α) :
    (f <$>ₘ x).run = x.run.map fun p => (f p.1, p.2) := rfl

#check WriterT.run_bind

@[simp] theorem run_mBind (x : CostM α) (f : α → CostM β) :
    (x >>=ₘ f).run = x.run.bind fun p => (f p.1).run.map fun q => (q.1, p.2 + q.2) := rfl

#check MonadWriter.tell
#check WriterT.run_tell

/-- Emit `c` units of cost and return `PUnit.unit`. -/
noncomputable def tell (c : ℕ) : CostM PUnit := dirac (⟨⟩, c)

#check WriterT.liftTell
#check WriterT.run_liftM

/-- Sample from a measure without charging any cost. -/
noncomputable def lift (μ : Measure α) : CostM α := μ.map fun a => (a, 0)

noncomputable instance : MeasurableSpaceMonadLift Measure CostM := ⟨lift⟩

-- As in the state example, this exposes the measurable lift to vcgen's specification search.
@[simp, spec] theorem mLiftM_eq_lift (μ : Measure α) : (mLiftM μ : CostM α) = lift μ := rfl

#check WriterT.ext

@[ext] theorem ext {x y : CostM α} (h : x.run = y.run) : x = y := h

-- These measurability facts have no ordinary WriterT counterparts. Countability is used
-- only for the natural-number log; return types keep their given measurable spaces.
@[fun_prop] theorem measurable_run : Measurable (run (α := α)) := measurable_id

@[fun_prop] theorem measurable_shift (c : ℕ) :
    Measurable (fun x : CostM α => x.run.map fun p => (p.1, c + p.2)) := by fun_prop

@[fun_prop] theorem measurable_shift_uncurry :
    Measurable (fun p : CostM α × ℕ => p.1.run.map fun q => (q.1, p.2 + q.2)) :=
  measurable_from_prod_countable_left fun c => measurable_shift c

@[fun_prop] theorem measurable_kernel {f : α → CostM β} (hf : Measurable f) :
    Measurable (fun p : α × ℕ => (f p.1).run.map fun q => (q.1, p.2 + q.2)) :=
  measurable_shift_uncurry.comp ((hf.comp measurable_fst).prodMk measurable_snd)

theorem measurable_post {Q : α → ℕ → ℝ≥0∞} (hQ : Measurable Q) (c : ℕ) :
    Measurable (fun p : α × ℕ => Q p.1 (c + p.2)) :=
  hQ.uncurry.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))

#check WriterT.instLawfulMonad

instance : LawfulMeasurableSpaceMonad CostM where
  mMap_const := rfl
  id_mMap x := by
    apply ext
    simp [run_mMap]
  measurable_mPure := by
    intro α _
    exact measurable_dirac.comp (measurable_id.prodMk measurable_const)
  measurable_mBind hf := measurable_bind' (measurable_kernel hf)
  mBind_mPure_comp hf x := by
    apply ext
    rw [run_mBind, run_mMap]
    simp (disch := fun_prop) [run_mPure, map_dirac', bind_dirac_eq_map]
  mPure_mBind a f hf := by
    apply ext
    rw [run_mBind, run_mPure, dirac_bind (measurable_kernel hf)]
    simp
  mBind_assoc x f g hf hg := by
    apply ext
    simp only [run_mBind]
    rw [bind_bind (measurable_kernel hf).aemeasurable (measurable_kernel hg).aemeasurable]
    congr 1
    funext p
    rw [Measure.bind_map (by fun_prop) (measurable_kernel hg).aemeasurable,
      Measure.map_bind (measurable_kernel hg).aemeasurable (by fun_prop)]
    congr 1
    funext q
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, Nat.add_assoc]

@[fun_prop] theorem measurable_tell : Measurable tell := by
  unfold tell
  fun_prop

@[fun_prop] theorem measurable_lift : Measurable (lift (α := α)) := by
  unfold lift
  fun_prop

@[simp] theorem mMonadLift_eq_lift (μ : Measure α) :
    (MeasurableSpaceMonadLift.mMonadLift μ : CostM α) = lift μ := rfl

instance : LawfulMeasurableSpaceMonadLift Measure CostM where
  measurable_mMonadLift := by
    intro α _
    exact measurable_lift
  mMonadLift_mPure a := by
    simp only [mMonadLift_eq_lift]
    apply CostM.ext
    rw [run_mPure]
    exact map_dirac' (by fun_prop) _
  mMonadLift_mBind x f hf := by
    simp only [mMonadLift_eq_lift]
    apply CostM.ext
    rw [run_mBind]
    simp only [lift, run, mBind_def]
    rw [Measure.map_bind hf.aemeasurable (by fun_prop),
      Measure.bind_map (by fun_prop)
        (by exact (measurable_kernel (measurable_lift.comp hf)).aemeasurable)]
    congr 1
    funext a
    simp

theorem lintegral_mPure (a : α) (Q : α → ℕ → ℝ≥0∞) (hQ : Measurable Q) (c : ℕ) :
    (∫⁻ p, Q p.1 (c + p.2) ∂(mPure a : CostM α).run) = Q a c := by
  rw [run_mPure, lintegral_dirac' _ (measurable_post hQ c)]
  simp

theorem lintegral_mBind (x : CostM α) (f : α → CostM β) (Q : β → ℕ → ℝ≥0∞)
    (hf : Measurable f) (hQ : Measurable Q) (c : ℕ) :
    (∫⁻ p, Q p.1 (c + p.2) ∂(x >>=ₘ f).run) =
      ∫⁻ p, ∫⁻ q, Q q.1 (c + p.2 + q.2) ∂(f p.1).run ∂x.run := by
  rw [run_mBind,
    lintegral_bind (measurable_kernel hf).aemeasurable (measurable_post hQ c).aemeasurable]
  congr 1
  funext p
  rw [lintegral_map (measurable_post hQ c) (by fun_prop)]
  simp [Nat.add_assoc]

-- Core has no writer-WP instance to reuse. This interpretation integrates a postexpectation
-- at the old cost plus the emitted log. The following equalities also prove the WP laws.
noncomputable instance : WP (CostM α) α (ℕ → ℝ≥0∞) EStack⟨⟩ where
  trans x := PredTrans.mk (fun Q _ c => ∫⁻ p, Q p.1 (c + p.2) ∂x.run)
    fun hQ _ c => lintegral_mono fun p => hQ p.1 (c + p.2)

theorem wp_eq_lintegral (x : CostM α) (Q : α → ℕ → ℝ≥0∞) (E : EStack⟨⟩) (c : ℕ) :
    wp x Q E c = ∫⁻ p, Q p.1 (c + p.2) ∂x.run := by
  simp [WP.wp, WP.trans, PredTrans.apply_mk]

noncomputable instance : WPMeasurableSpaceMonad CostM (ℕ → ℝ≥0∞) EStack⟨⟩ where
  toWP _ := inferInstance
  measurable_wp hQ _ := by
    refine Measurable.of_eval fun c => ?_
    simp only [wp_eq_lintegral]
    exact (measurable_lintegral (measurable_post hQ c)).comp measurable_run
  mPure_le_wp_mPure a Q _ hQ c := by
    simpa [wp_eq_lintegral] using (lintegral_mPure a Q hQ c).symm.le
  mBind_le_wp_mBind x f Q _ hf hQ c := by
    simpa [wp_eq_lintegral] using (lintegral_mBind x f Q hf hQ c).symm.le

@[simp] theorem wp_tell (c : ℕ) (Q : PUnit → ℕ → ℝ≥0∞) (E : EStack⟨⟩) :
    wp (tell c) Q E = fun d => Q ⟨⟩ (d + c) := by
  funext d
  rw [wp_eq_lintegral]
  exact lintegral_dirac (f := fun p : PUnit × ℕ => Q p.1 (d + p.2)) (⟨⟩, c)

@[simp] theorem wp_lift (μ : Measure α) (Q : α → ℕ → ℝ≥0∞) (hQ : Measurable Q)
    (E : EStack⟨⟩) : wp (lift μ) Q E = fun c => wp μ (fun a => Q a c) E := by
  funext c
  rw [wp_eq_lintegral]
  unfold lift run
  rw [lintegral_map (measurable_post hQ c) (by fun_prop), Measure.wp_eq_lintegral]
  simp

@[spec] theorem tell_spec (c : ℕ) (Q : PUnit → ℕ → ℝ≥0∞) :
    ⦃ fun d => Q ⟨⟩ (d + c) ⦄ tell c ⦃ Q ⦄ := by
  constructor
  intro c
  simp [wp_tell]

@[spec] theorem lift_spec (μ : Measure α) (Q : α → ℕ → ℝ≥0∞) (hQ : Measurable Q) :
    ⦃ fun c => wp μ (fun a => Q a c) estack⟨⟩ ⦄ lift μ ⦃ Q ⦄ := by
  constructor
  intro c
  simp [wp_lift, hQ]

@[simp] theorem wp_mPure (a : α) (Q : α → ℕ → ℝ≥0∞) (hQ : Measurable Q)
    (E : EStack⟨⟩) : wp (mPure a : CostM α) Q E = Q a := by
  funext c
  exact (wp_eq_lintegral _ _ _ _).trans (lintegral_mPure a Q hQ c)

@[simp] theorem wp_mBind (x : CostM α) (f : α → CostM β) (hf : Measurable f)
    (Q : β → ℕ → ℝ≥0∞) (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (x >>=ₘ f) Q E = wp x (fun a => wp (f a) Q E) E := by
  funext c
  simpa [wp_eq_lintegral] using lintegral_mBind x f Q hf hQ c

@[simp] theorem wp_mMap (f : α → β) (x : CostM α) (hf : Measurable f)
    (Q : β → ℕ → ℝ≥0∞) (hQ : Measurable Q) (E : EStack⟨⟩) :
    wp (f <$>ₘ x) Q E = wp x (fun a => Q (f a)) E := by
  rw [← mBind_mPure_comp hf, wp_mBind x _ (by fun_prop) Q hQ]
  simp [hQ]

-- Normalization is separate from the lower-bound WP rules. These are general writer rules,
-- including early exit in a finite list loop; they do not depend on the search algorithm.
theorem isProbabilityMeasure_mPure (a : α) : IsProbabilityMeasure (mPure a : CostM α).run :=
  inferInstanceAs (IsProbabilityMeasure (dirac (a, 0)))

theorem isProbabilityMeasure_tell (c : ℕ) : IsProbabilityMeasure (tell c).run :=
  inferInstanceAs (IsProbabilityMeasure (dirac (PUnit.unit, c)))

theorem isProbabilityMeasure_lift (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (lift μ).run :=
  inferInstanceAs (IsProbabilityMeasure (μ.map fun a => (a, 0)))

theorem isProbabilityMeasure_mBind (x : CostM α) (f : α → CostM β)
    (hx : IsProbabilityMeasure x.run) (hf : Measurable f)
    (hprob : ∀ a, IsProbabilityMeasure (f a).run) :
    IsProbabilityMeasure (x >>=ₘ f).run := by
  have := hx
  rw [run_mBind]
  apply isProbabilityMeasure_bind (measurable_kernel hf).aemeasurable
  filter_upwards with p
  have := hprob p.1
  infer_instance

theorem isProbabilityMeasure_mForIn {ι : Type*} (xs : List ι)
    (f : ι → α → CostM (ForInStep α))
    (hf : ∀ a ∈ xs, Measurable (f a))
    (hprob : ∀ a ∈ xs, ∀ b, IsProbabilityMeasure (f a b).run) (b : α) :
    IsProbabilityMeasure (mForIn xs b f).run := by
  induction xs generalizing b with
  | nil => simpa using isProbabilityMeasure_mPure b
  | cons a xs ih =>
    have hxs : ∀ a ∈ xs, Measurable (f a) := fun a ha => hf a (by simp [ha])
    rw [List.mForIn_cons]
    refine isProbabilityMeasure_mBind _ _ (hprob a (by simp) b) ?_ ?_
    · exact measurable_fun_forInStep measurable_mPure (List.measurable_mForIn xs hxs)
    · intro r
      cases r with
      | done b => exact isProbabilityMeasure_mPure b
      | yield b => exact ih hxs (fun a ha => hprob a (by simp [ha])) b

end CostM

/-- Test up to `n` candidates, charging one unit per Bernoulli test and stopping on success. -/
noncomputable def search (n : ℕ) (p : unitInterval) : CostM Bool := rdo
  for _ in List.range n rdo
    CostM.tell 1
    let success ← mLiftM (bernoulli (m := Measure) p)
    if success then return true
  return false

/-- Expected final reward with `n` tests remaining and `c` units already spent. -/
noncomputable def reward (p : unitInterval) (Q : Bool → ℕ → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, c => Q false c
  | n + 1, c => unitInterval.toNNReal p * Q true (c + 1) +
      unitInterval.toNNReal (unitInterval.symm p) * reward p Q n (c + 1)

-- The option in the generated loop accumulator records an early return. A returned result
-- belongs at the loop's exit (empty suffix), not at the start of another iteration.
-- Setting that impossible case to 0 makes the invariant valid for the generic list-loop rule.
lemma search_spec (n : ℕ) (p : unitInterval) (Q : Bool → ℕ → ℝ≥0∞) :
    ⦃ reward p Q n ⦄ search n p ⦃ Q ⦄ := by
  vcgen [search, MeasureSamplers.bernoulli_spec] invariants
  | inv1 => fun _ suff result c => match result.1 with
      | none => reward p Q suff.length c
      | some b => if suff = [] then Q b c else 0
  all_goals first
    | exact measurable_of_countable _
    | (apply measurable_fun_forInStep <;> exact measurable_of_countable _)
    | simp (disch := first | exact measurable_of_countable _ |
        apply measurable_fun_forInStep <;> exact measurable_of_countable _) [reward]
  all_goals try simp_all
  split <;> simp_all


-- The existing is_markov tactic does not cover this writer. Prove normalization using the
-- general rules above; distributional correctness is established by search_spec, not this proof.
lemma search_prob (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (search n p).run := by
  unfold search
  simp only [CostM.mLiftM_eq_lift]
  apply CostM.isProbabilityMeasure_mBind
  · apply CostM.isProbabilityMeasure_mForIn
    · intro a ha
      exact measurable_of_countable _
    · intro a ha b
      apply CostM.isProbabilityMeasure_mBind _ _ (CostM.isProbabilityMeasure_tell 1)
      · exact measurable_of_countable _
      · intro _
        apply CostM.isProbabilityMeasure_mBind _ _ (CostM.isProbabilityMeasure_lift _)
        · exact measurable_of_countable _
        · intro success
          cases success <;> exact CostM.isProbabilityMeasure_mPure _
  · exact measurable_of_countable _
  · intro r
    cases r.1 <;> simp only [Break.runK]
    all_goals exact CostM.isProbabilityMeasure_mPure _

/-- The joint law of success/failure and cost. `searchLaw_eq_sum` gives its explicit masses. -/
noncomputable def searchLaw (p : unitInterval) : ℕ → Measure (Bool × ℕ)
  | 0 => dirac (false, 0)
  | n + 1 => unitInterval.toNNReal p • dirac (true, 1) +
      unitInterval.toNNReal (unitInterval.symm p) •
        (searchLaw p n).map (fun z => (z.1, z.2 + 1))

lemma searchLaw_eq_sum (p : unitInterval) (n : ℕ) :
    searchLaw p n =
      (∑ k ∈ Finset.range n, (unitInterval.toNNReal p *
        unitInterval.toNNReal (unitInterval.symm p) ^ k) • dirac (true, k + 1)) +
      unitInterval.toNNReal (unitInterval.symm p) ^ n • dirac (false, n) := by
  induction n with
  | zero => simp [searchLaw]
  | succ n ih =>
    rw [searchLaw, ih, Finset.sum_range_succ']
    simp (disch := fun_prop) [Measure.map_add, Measure.map_finset_sum, Measure.map_smul,
      smul_add, Finset.smul_sum, smul_smul, pow_succ,
      mul_comm, mul_left_comm, add_comm, add_left_comm]

lemma lintegral_searchLaw (p : unitInterval) (Q : Bool → ℕ → ℝ≥0∞) (n c : ℕ) :
    (∫⁻ z, Q z.1 (c + z.2) ∂searchLaw p n) = reward p Q n c := by
  induction n generalizing c with
  | zero => simp [searchLaw, reward]
  | succ n ih =>
    simp only [searchLaw, reward, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac, ENNReal.smul_def]
    rw [lintegral_map (by fun_prop) (by fun_prop)]
    congr 2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (c + 1)

lemma reward_one (p : unitInterval) (n c : ℕ) : reward p (fun _ _ => 1) n c = 1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [reward, ih, ← ENNReal.coe_add]

instance searchLaw_prob (p : unitInterval) (n : ℕ) : IsProbabilityMeasure (searchLaw p n) := by
  constructor
  rw [← lintegral_one]
  simpa using (lintegral_searchLaw p (fun _ _ => 1) n 0).trans (reward_one p n 0)

-- Both measures have mass one. Applying the all-postexpectations specification to indicators
-- gives measure domination, hence equality. This supplies both bounds for exact expectations.
lemma search_run (n : ℕ) (p : unitInterval) : (search n p).run = searchLaw p n := by
  have := search_prob n p
  apply (Measure.eq_of_le_of_isProbabilityMeasure ?_).symm
  refine Measure.le_iff.mpr fun A hA => ?_
  have h := (search_spec n p (fun b c => A.indicator 1 (b, c))).le_wp 0
  rw [← lintegral_indicator_one hA]
  simpa [CostM.wp_eq_lintegral, ← lintegral_searchLaw p _ n 0,
    lintegral_indicator_one hA] using h

lemma search_joint_distribution (n : ℕ) (p : unitInterval) :
    (search n p).run =
      (∑ k ∈ Finset.range n, (unitInterval.toNNReal p *
        unitInterval.toNNReal (unitInterval.symm p) ^ k) • dirac (true, k + 1)) +
      unitInterval.toNNReal (unitInterval.symm p) ^ n • dirac (false, n) := by
  rw [search_run, searchLaw_eq_sum]

lemma search_wp (n : ℕ) (p : unitInterval) (Q : Bool → ℕ → ℝ≥0∞) (c : ℕ) :
    wp (search n p) Q estack⟨⟩ c = reward p Q n c := by
  rw [CostM.wp_eq_lintegral, search_run, lintegral_searchLaw]

lemma reward_failure (p : unitInterval) (n c : ℕ) :
    reward p (fun b _ => if b then 0 else 1) n c =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ n := by
  induction n generalizing c with
  | zero => simp [reward]
  | succ n ih => simp [reward, ih, pow_succ, mul_comm]

lemma reward_cost (p : unitInterval) (n c : ℕ) :
    reward p (fun _ c => (c : ℝ≥0∞)) n c =
      c + ∑ k ∈ Finset.range n, (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ k := by
  induction n generalizing c with
  | zero => simp [reward]
  | succ n ih =>
    rw [reward, ih, Finset.sum_range_succ']
    simp only [pow_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_add (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞), ← add_assoc, ← add_mul,
      ← ENNReal.coe_add, unitInterval.toNNReal_add_toNNReal_symm]
    simp [Finset.mul_sum, pow_succ, mul_comm, add_assoc, add_comm]

lemma search_failure (n : ℕ) (p : unitInterval) :
    (search n p).run {z | z.1 = false} =
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ n := by
  have h := (search_wp n p (fun b _ => if b then 0 else 1) 0).trans (reward_failure p n 0)
  rw [CostM.wp_eq_lintegral] at h
  rw [← lintegral_indicator_one (s := {z : Bool × ℕ | z.1 = false})
    (Set.to_countable _).measurableSet]
  have heq : ({z : Bool × ℕ | z.1 = false}.indicator (1 : Bool × ℕ → ℝ≥0∞)) =
      fun z => if z.1 then 0 else 1 := by
    funext z
    rcases z with ⟨b, c⟩
    cases b <;> simp [Set.indicator]
  rw [heq]
  exact h

lemma search_expected_cost (n : ℕ) (p : unitInterval) :
    (∫⁻ z, (z.2 : ℝ≥0∞) ∂(search n p).run) =
      ∑ k ∈ Finset.range n, (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ k := by
  simpa [CostM.wp_eq_lintegral] using
    (search_wp n p (fun _ c => (c : ℝ≥0∞)) 0).trans (reward_cost p n 0)

lemma search_success (n : ℕ) (p : unitInterval) :
    (search n p).run {z | z.1 = true} =
      1 - (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ n := by
  have := search_prob n p
  have hset : {z : Bool × ℕ | z.1 = true} = {z : Bool × ℕ | z.1 = false}ᶜ := by
    ext z
    cases z.1 <;> simp
  rw [hset, measure_compl (Set.to_countable _).measurableSet (measure_ne_top _ _),
    measure_univ, search_failure]

lemma search_expected_cost_le (n : ℕ) (p : unitInterval) :
    (∫⁻ z, (z.2 : ℝ≥0∞) ∂(search n p).run) ≤ n := by
  rw [search_expected_cost]
  calc
    ∑ k ∈ Finset.range n, (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ k
      ≤ ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by
        gcongr with k hk
        exact pow_le_one₀ zero_le (by exact_mod_cast (unitInterval.symm p).property.2)
    _ = n := by simp

-- Boundary cases: no attempts, impossible success, and certain success.
example (p : unitInterval) : (search 0 p).run = dirac (false, 0) := by
  rw [search_run, searchLaw]

example (n : ℕ) : (∫⁻ z, (z.2 : ℝ≥0∞) ∂(search n 0).run) = n := by
  simp [search_expected_cost]

example (n : ℕ) : (∫⁻ z, (z.2 : ℝ≥0∞) ∂(search (n + 1) 1).run) = 1 := by
  simp [search_expected_cost]

/-! ## API observations

* The unchanged generic list-loop rule and `vcgen` handle the writer's assertion language and
  early returns. The primitive rules account for cost before the test, so failure costs time too.
* Normalization still needs explicit rules: the current `is_markov` tactic is specialized to
  direct Measure programs. Its support for interpreters with a cost log is a future API task.
* The loop invariant exposes the generated `Option Bool × PUnit` accumulator. The early-return
  case needs a reachability condition; a more convenient surface invariant API could hide this.
* Generated measurability goals use `measurable_fun_forInStep` and countable-source lemmas.
  The missing Option instance above is independent of this algorithm.
* The existing WP order only proves lower bounds. Here an all-postexpectations specification,
  normalization, and a reference probability law give equality, so one exact specification serves
  distributional correctness and expected cost. A cost-only upper-bound proof would be a separate
  test of the proposed upper or paired WP interpretation; this file does not introduce one.
-/

end TestNext.ExpectedRuntime
