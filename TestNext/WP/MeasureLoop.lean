/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.WP.Measure
import RandomDo.RDo.Loop
import Lean.Elab.Tactic.VCGen

/-!
# Quantitative loop regressions

Fair-coin repetition has mass one; a never-exiting loop has mass zero; a loop with an absorbing
nonterminating branch retains only the mass of finite exits. Stock `vcgen` verifies both a
quantitative almost-sure-termination rule and a loop over a continuous state space.
A countdown also verifies termination using `decreasing` with quantitative assertions.
The residual rule supports a globally unbounded invariant with a bespoke limit proof; the
upper-bound rule also applies to nonterminating loops. The probability bridge turns a
probability-one-return goal into a triple for `vcgen`.
-/

set_option linter.privateModule false

open MeasureTheory Measure Std.WP Filter
open scoped ENNReal NNReal Topology
set_option experimental.vcgen true
set_option experimental.intrinsic true

namespace TestNext.WP.MeasureLoop

noncomputable def fairStep (_ : Unit) : Measure (ForInStep Unit) :=
  (2 : ℝ≥0∞)⁻¹ • dirac (.done ()) + (2 : ℝ≥0∞)⁻¹ • dirac (.yield ())

lemma half_add_half : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

lemma fairStep_measurable : Measurable fairStep := measurable_const

lemma fairStep_prob (a : Unit) : fairStep a Set.univ = 1 := by
  simp [fairStep, half_add_half]

lemma fairStep_continue (n : Nat) (a : Unit) :
    loopContinue fairStep n a Set.univ = (2 : ℝ≥0∞)⁻¹ ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [loopContinue_succ_apply_univ fairStep_measurable]
    simp only [fairStep, lintegral_add_measure, lintegral_smul_measure]
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    simp [ih, pow_succ, mul_comm]

-- Finite approximations retain exactly the mass of exits by step `n`; the remaining
-- geometric tail is not discarded by normalizing the approximation.
example (n : ℕ) (a : Unit) :
    loopUpTo fairStep n a Set.univ + (2 : ℝ≥0∞)⁻¹ ^ n = 1 := by
  simpa [fairStep_continue] using loopUpTo_add_loopContinue fairStep_measurable fairStep_prob n a

lemma fairStep_tendsto_loopContinue (a : Unit) :
    Tendsto (fun n => loopContinue fairStep n a Set.univ) atTop (𝓝 0) := by
  simp_rw [fairStep_continue]
  exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)

lemma fairStep_loop_prob : IsProbabilityMeasure (loop fairStep ()) :=
  (isProbabilityMeasure_loop_iff_tendsto_loopContinue fairStep_measurable fairStep_prob ()).mpr
    (fairStep_tendsto_loopContinue ())

-- The same probability-one result can be read through finite exits, without a body hypothesis.
example : Tendsto (fun n => loopUpTo fairStep n () Set.univ) atTop (𝓝 1) :=
  (isProbabilityMeasure_loop_iff_tendsto_loopUpTo fairStep ()).mp fairStep_loop_prob

@[spec] theorem fairStep_spec (a : Unit) (Q : ForInStep Unit → ℝ≥0∞) (hQ : Measurable Q) :
    Triple (fairStep a) ((2 : ℝ≥0∞)⁻¹ * Q (.done ()) + 2⁻¹ * Q (.yield ())) Q estack⟨⟩ := by
  constructor
  simp [wp_eq_lintegral, fairStep, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hQ]

-- The probability bridge lets the existing bounded rule prove probability-one return via vcgen.
example :
    IsProbabilityMeasure
      (MeasureTheory.WP.mForInLoopWithInvariant Lean.Loop.mk () (fun _ => fairStep)
        (WhileInvariant.mk fun _ _ => (1 : ℝ≥0∞))) := by
  refine (isProbabilityMeasure_iff_triple_one _ ?_ estack⟨⟩).mpr ?_
  · exact loop_apply_univ_le_one fairStep_measurable (fun a => (fairStep_prob a).le) ()
  vcgen [fairStep_spec]
  all_goals first
    | exact fairStep_tendsto_loopContinue ()
    | fun_prop
    | exact ⟨1, by simp⟩
    | simp [half_add_half]

-- The residual rule accepts a globally unbounded invariant. This loop keeps the real state
-- fixed until a fair coin permits exit, so the residual expectation has a geometric decay.
noncomputable def holdStep (x : ℝ) : Measure (ForInStep ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • dirac (.done x) + (2 : ℝ≥0∞)⁻¹ • dirac (.yield x)

@[fun_prop] lemma measurable_holdStep : Measurable holdStep := by
  refine measurable_of_measurable_coe _ fun s hs => ?_
  simp only [holdStep, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  fun_prop

lemma holdStep_residual (n : ℕ) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal y ∂loopContinue holdStep n x =
      (2 : ℝ≥0∞)⁻¹ ^ n * ENNReal.ofReal x := by
  induction n with
  | zero => simp [lintegral_dirac' _ (by fun_prop : Measurable ENNReal.ofReal)]
  | succ n ih =>
    rw [lintegral_loopContinue_succ (by fun_prop) n x (by fun_prop)]
    simp only [holdStep, lintegral_add_measure, lintegral_smul_measure]
    rw [lintegral_dirac' _ (by fun_prop), lintegral_dirac' _ (by fun_prop)]
    simp [ih, pow_succ, mul_assoc, mul_left_comm]

lemma holdStep_residual_tendsto (x : ℝ) :
    Tendsto (fun n => ∫⁻ y, ENNReal.ofReal y ∂loopContinue holdStep n x) atTop (𝓝 0) := by
  simp_rw [holdStep_residual]
  simpa using ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0∞)⁻¹ < 1))
    (Or.inr ENNReal.ofReal_ne_top)

theorem holdStep_spec (x : ℝ) (Q : ForInStep ℝ → ℝ≥0∞) (hQ : Measurable Q) :
    Triple (holdStep x) ((2 : ℝ≥0∞)⁻¹ * Q (.done x) + 2⁻¹ * Q (.yield x)) Q estack⟨⟩ := by
  constructor
  simp [wp_eq_lintegral, holdStep, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hQ]

noncomputable def holdUntilExit (x : ℝ) : Measure ℝ := rdo
  let mut y := x
  while true
    invariant _ => ENNReal.ofReal y
  rdo
    match ← holdStep y with
    | .done z =>
      y := z
      break
    | .yield z => y := z
  return y

-- Selecting the general specification must expose the residual limit for a bespoke proof,
-- without generating a uniform bound on the invariant or a well-founded variant.
example (x : ℝ) :
    Triple (holdUntilExit x) (ENNReal.ofReal x) (fun y => ENNReal.ofReal y) estack⟨⟩ := by
  simp only [holdUntilExit, mBind_mPure, ite_true]
  vcgen [mForInLoop_invariant_spec_of_tendsto_lintegral, holdStep_spec]
  all_goals try fun_prop
  · have hstep : (fun t : ForInStep ℝ => match t with
        | .done z => dirac (.done z)
        | .yield z => dirac (.yield z)) = dirac := by
      funext t
      cases t <;> rfl
    simpa [hstep] using holdStep_residual_tendsto x
  · simp (disch := fun_prop) [← add_mul, half_add_half]
  · dsimp only [binderNameHint]
    apply measurable_fun_forInStep <;> fun_prop

-- A loop which never exits has zero result, not an arbitrary normalized completion.
lemma spin_exit (n : Nat) (a : Unit) :
    loopExit (fun a : Unit => dirac (.yield a)) n a = 0 := by
  induction n generalizing a with
  | zero => simp (disch := (apply measurable_fun_forInStep <;> fun_prop)) [loopExit, dirac_bind]
  | succ n ih =>
    simp (disch := (apply measurable_fun_forInStep <;> fun_prop)) [loopExit, dirac_bind, ih]

example : loop (fun a : Unit => dirac (.yield a)) () = 0 := by
  simp [loop, spin_exit]

-- An upper invariant proves the zero reward of this nonterminating loop without a tail limit.
example : wp (loop (fun a : Unit => dirac (.yield a)) ()) (fun _ => 1) estack⟨⟩ = 0 := by
  refine le_antisymm ?_ bot_le
  refine wp_loop_le (fun _ => 0) (fun _ => 1) estack⟨⟩ (by fun_prop) (by fun_prop) ?_ ()
  intro a
  simp (disch := fun_prop)

-- A body that never returns has vanishing continuation mass, but no probability-one result.
-- This distinguishes disappearance inside the body from a successful exit from the loop.
example :
    Tendsto (fun n => loopContinue (fun _ : Unit => (0 : Measure (ForInStep Unit))) n () Set.univ)
      atTop (𝓝 0) ∧
    ¬ IsProbabilityMeasure (loop (fun _ : Unit => (0 : Measure (ForInStep Unit))) ()) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [loopContinue, mBind]
  · have h (n : ℕ) : loopExit (fun _ : Unit => (0 : Measure (ForInStep Unit))) n () = 0 := by
      cases n <;> simp [loopExit, mBind]
    simp [isProbabilityMeasure_iff, loop, h]

-- The mass bounds also accept a body of mass strictly below one.
noncomputable def lossyStep (_ : Unit) : Measure (ForInStep Unit) :=
  (2 : ℝ≥0∞)⁻¹ • dirac (.done ())

example (n : ℕ) :
    loopUpTo lossyStep n () Set.univ + loopContinue lossyStep n () Set.univ ≤ 1 ∧
      loop lossyStep () Set.univ ≤ 1 := by
  have hsub (a : Unit) : lossyStep a Set.univ ≤ 1 := by norm_num [lossyStep]
  exact ⟨loopUpTo_add_loopContinue_le_one measurable_const hsub n (),
    loop_apply_univ_le_one measurable_const hsub ()⟩

-- A Bool state chooses exit or an absorbing nonterminating state at the first step.
noncomputable def partialStep (start : Bool) : Measure (ForInStep Bool) :=
  if start then (2 : ℝ≥0∞)⁻¹ • dirac (.done true) + (2 : ℝ≥0∞)⁻¹ • dirac (.yield false)
  else dirac (.yield false)

lemma partialStep_false_exit (n : Nat) : loopExit partialStep n false = 0 := by
  induction n with
  | zero =>
    simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
      [loopExit, partialStep, dirac_bind]
  | succ n ih =>
    simp (disch := (apply measurable_fun_forInStep <;> fun_prop))
      [loopExit, partialStep, dirac_bind, ih]

lemma partialStep_exit (n : Nat) :
    loopExit partialStep n true = if n = 0 then (2 : ℝ≥0∞)⁻¹ • dirac true else 0 := by
  cases n with
  | zero =>
    ext s hs
    simp only [loopExit, mBind]
    rw [bind_apply hs (by exact (measurable_fun_forInStep
      measurable_dirac measurable_const).aemeasurable)]
    simp only [partialStep, ↓reduceIte, lintegral_add_measure, lintegral_smul_measure]
    rw [lintegral_dirac' _ (by
      apply measurable_fun_forInStep
      · exact (measurable_coe hs).comp measurable_dirac
      · exact measurable_const), lintegral_dirac' _ (by
      apply measurable_fun_forInStep
      · exact (measurable_coe hs).comp measurable_dirac
      · exact measurable_const)]
    simp
  | succ n =>
    ext s hs
    simp only [loopExit, mBind]
    rw [bind_apply hs (by exact (measurable_fun_forInStep
      measurable_const (measurable_loopExit (by fun_prop) n)).aemeasurable)]
    simp only [partialStep, ↓reduceIte, lintegral_add_measure, lintegral_smul_measure]
    rw [lintegral_dirac' _ (by
      apply measurable_fun_forInStep
      · exact measurable_const
      · exact (measurable_coe hs).comp (measurable_loopExit (by fun_prop) n)),
      lintegral_dirac' _ (by
      apply measurable_fun_forInStep
      · exact measurable_const
      · exact (measurable_coe hs).comp (measurable_loopExit (by fun_prop) n))]
    simp [partialStep_false_exit]

example : loop partialStep true = (2 : ℝ≥0∞)⁻¹ • dirac true := by
  ext s hs
  simp only [loop, sum_apply _ hs, partialStep_exit]
  have h (n : Nat) : (if n = 0 then (2 : ℝ≥0∞)⁻¹ • dirac true else 0) s =
      if n = 0 then ((2 : ℝ≥0∞)⁻¹ • dirac true) s else 0 := by split_ifs <;> rfl
  simp_rw [h]
  simp

-- An annotated real-state loop exercises stock vcgen with quantitative assertions.
noncomputable def realLoop (x : ℝ) : Measure ℝ := rdo
  let mut y := x
  while true
    invariant _ => (1 : ℝ≥0∞)
  rdo
    y := y + 1
    break
  return y

example (x : ℝ) : Triple (realLoop x) 1 (fun _ => 1) estack⟨⟩ := by
  simp only [realLoop, mBind_mPure]
  vcgen
  all_goals first
    | fun_prop
    | exact ⟨1, by simp⟩
    | simp
  simpa using Measure.tendsto_loopContinue_apply_univ_done (g := fun a : ℝ => a + 1) (by fun_prop) x

-- A well-founded variant works with the quantitative Measure interpretation.
noncomputable def countdown (n : ℕ) : Measure ℕ := rdo
  let mut remaining := n
  while remaining > 0
    invariant _ => (1 : ℝ≥0∞)
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

example (n : ℕ) : Triple (countdown n) 1 (fun _ => 1) estack⟨⟩ := by
  simp only [countdown, mBind_mPure]
  vcgen
  all_goals try fun_prop
  all_goals try (solve | simp_all)
  all_goals try exact measurable_fun_forInStep measurable_from_nat measurable_from_nat
  rename_i remaining bound h
  by_cases heq : remaining = bound
  · subst bound
    simp_all [Nat.sub_lt h Nat.zero_lt_one]
  · simp [heq]

end TestNext.WP.MeasureLoop
