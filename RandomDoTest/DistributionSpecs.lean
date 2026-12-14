/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

import Lean.Elab.Tactic.VCGen
import RandomDo.RDo.Loop
import RandomDo.Polymorphic.Distributions.Measure
import RandomDo.Utils.MeasureTheory.Measure.Prod
import RandomDo.WP.Measure.WP

/-!
# Expectations under the distributions

These tests check that the expectations of the distributions compute the integrals that `vcgen`
leaves for the draws of a program.
-/

set_option linter.privateModule false
set_option experimental.vcgen true

open MeasureTheory Measure ProbabilityTheory Distributions Std.WP
open MeasureTheory.WP ExpectationBounds HasBernoulli HasUniformInterval
open scoped ENNReal Lean.Order

namespace Test.DistributionSpecs

private noncomputable def die : Measure ℕ := rdo
  let i ← uniformInterval (m := Measure) 1 7
  return i

-- This checks that `vcgen` needs no specification for a uniform draw: it leaves an integral, which
-- `lintegral_uniformInterval` computes.
example : ⦃ exactly (1 / 6) ⦄ die ⦃ fun i ↦ exactly (if i = 3 then 1 else 0) ⦄ := by
  unfold die
  vcgen
  simp [lintegral_uniformInterval, -uniformInterval_measure]

-- The probability of an event, on `ℤ`.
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
