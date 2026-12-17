/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import RandomDo.RDo.Core
public import RandomDo.WP.Measure.Distributions
import Lean.Elab.Tactic.VCGen

/-!
# A Gaussian with random variance

`gaussian` returns the zero measure for negative variances. The bounds on the uniform draw
let `vcgen` prove that the sampled variance is nonnegative.
-/

open MeasureTheory Distributions Std.WP
open MeasureTheory.WP MeasureTheory.WP.Spec

set_option experimental.vcgen true

@[expose] public section

namespace Examples.RandomVariance

/-- Draw a variance uniformly from `[1, 2)`, then sample a centered Gaussian with that variance. -/
noncomputable def test : Measure ℝ := rdo
  let x ← uniformInterval (1 : ℝ) 2
  let y ← gaussian (0 : ℝ) x
  return y

example : IsProbabilityMeasure test := by
  apply (Measure.isProbabilityMeasure_iff_triple_one _ estack⟨⟩).2
  vcgen [test, uniformInterval_real] with try finish
  all_goals fun_prop

end Examples.RandomVariance
