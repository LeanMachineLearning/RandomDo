/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

import Lean.Elab.Tactic.VCGen
import RandomDo.RDo.Loop
import RandomDo.Utils.MeasureTheory.Measure.Prod
import RandomDo.WP.Distributions

/-!
# Expectations under the distributions

These tests check that `vcgen` goes through a uniform draw by itself, and that the expectations of
the distributions compute probabilities on programs.
-/

set_option linter.privateModule false
set_option experimental.vcgen true

open MeasureTheory Measure ProbabilityTheory Distributions Std.WP
open scoped ENNReal

namespace Test.DistributionSpecs

private noncomputable def die : Measure ℕ := rdo
  let i ← uniformInterval (m := Measure) 1 7
  return i

-- This checks that `vcgen` finds `uniformInterval_spec`, which is not given to it.
example : Triple die (1 / 6) (fun i ↦ if i = 3 then 1 else 0) estack⟨⟩ := by
  unfold die
  vcgen
  simp

-- The same on `ℤ`, with the equality that the specification does not give.
example : (uniformInterval (-1) 2 : Measure ℤ) {0} = 1 / 3 := by
  rw [← lintegral_indicator_one (measurableSet_singleton 0), lintegral_uniformInterval]
  simp [Set.indicator_apply]

-- Two independent draws in a program are a draw from the product measure.
example (μ ν : Measure ℝ) [SFinite ν] : (rdo
    let x ← μ
    let y ← ν
    return x + y : Measure ℝ) = (μ.prod ν).bind fun z ↦ dirac (z.1 + z.2) := by
  rw [prod_bind _ _ (by fun_prop)]
  rfl

end Test.DistributionSpecs
