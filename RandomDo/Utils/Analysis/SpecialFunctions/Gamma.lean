/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of the Gamma function

The Gamma function is measurable, as it is continuous outside of the nonpositive integers.
-/

@[expose] public section

namespace Real

@[fun_prop]
theorem measurable_Gamma : Measurable Gamma := by
  refine measurable_of_countable_not_continuousAt <|
    (Set.countable_range fun m : ℕ ↦ -(m : ℝ)).mono fun s hs ↦ ?_
  by_contra h
  exact hs (differentiableAt_Gamma fun m hm ↦ h ⟨m, hm.symm⟩).continuousAt

end Real
