/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import RandomDo.RDo.Core
public import RandomDo.Sampling.Measure
public import RandomDo.WP.Measure
import Lean.Elab.Tactic.VCGen

/-!
# A probability checkpoint between two coin flips

`twoHeads` samples two Bernoulli variables and returns whether both are heads.
`twoHeadsAnnotated` adds a verification assertion after the first sample: a lower bound on the
remaining probability of success is `q` if that sample was heads, and zero otherwise.

The assertion uses `Measure`'s quantitative assertion language, `ℝ≥0∞`. It is a proof annotation,
not conditioning or a runtime check. `twoHeadsAnnotated_eq` proves that it does not change the
distribution. The verification proof separates the first sample from the continuation at this
checkpoint, then uses core's `vcgen` to check the assertion and the second sample. The resulting
triple gives a probability of at least `p * q` for two heads.
-/

set_option experimental.vcgen true
set_option experimental.intrinsic true

@[expose] public section

open MeasureTheory Measure ProbabilityTheory HasBernoulli Std.WP unitInterval
open scoped ENNReal

namespace TestNext.Assertions

/-- Sample two coins and return whether both are heads. -/
def twoHeads {m : (α : Type) → [MeasurableSpace α] → Type*} [MeasurableSpaceMonad m]
    {P : Type} [HasBernoulli m P] (p q : P) : m Bool := rdo
  let first ← bernoulli p
  let second ← bernoulli q
  return first && second

/-- The same program with a lower bound on its remaining success probability after the first
flip. -/
noncomputable def twoHeadsAnnotated (p q : unitInterval) : Measure Bool := rdo
  let first ← bernoulli p
  assert (if first then (toNNReal q : ℝ≥0∞) else 0)
  let second ← bernoulli q
  return first && second

theorem twoHeadsAnnotated_eq (p q : unitInterval) :
    twoHeadsAnnotated p q = twoHeads p q := by
  simp [twoHeadsAnnotated, twoHeads, WP.assertGadget]

-- The sampling rule is supplied explicitly to vcgen; the assertion rule is registered
-- in WP.MeasurableSpaceMonad.
private theorem bernoulli_spec (p : unitInterval) (Q : Bool → ℝ≥0∞) :
    Triple (bernoulli (m := Measure) p)
      (toNNReal p * Q true + toNNReal (σ p) * Q false) Q estack⟨⟩ := by
  constructor
  simp [wp_eq_lintegral, bernoulli, bernoulliMeasure, lintegral_add_measure,
    lintegral_smul_measure, ENNReal.smul_def, -coe_nnreal_smul, lintegral_dirac]

theorem twoHeadsAnnotated_spec (p q : unitInterval) :
    Triple (twoHeadsAnnotated p q) ((toNNReal p : ℝ≥0∞) * toNNReal q)
      (fun b => if b then 1 else 0) estack⟨⟩ := by
  unfold twoHeadsAnnotated
  refine Triple.mBind _ _ (fun first => if first then (toNNReal q : ℝ≥0∞) else 0) ?_ ?_ ?_ ?_
  · simpa using bernoulli_spec p (fun first => if first then (toNNReal q : ℝ≥0∞) else 0)
  · intro first
    vcgen [bernoulli_spec]
    all_goals first | fun_prop | cases first <;> simp [mPure, wp_eq_lintegral]
  · exact measurable_of_finite _
  · fun_prop

theorem twoHeads_probability_lower_bound (p q : unitInterval) :
    (toNNReal p : ℝ≥0∞) * toNNReal q ≤ twoHeads (m := Measure) p q {true} := by
  have h := (twoHeadsAnnotated_spec p q).le_wp
  rw [twoHeadsAnnotated_eq, wp_eq_lintegral] at h
  rw [← lintegral_indicator_one (measurableSet_singleton true)]
  simpa [Set.indicator_apply] using h

end TestNext.Assertions
