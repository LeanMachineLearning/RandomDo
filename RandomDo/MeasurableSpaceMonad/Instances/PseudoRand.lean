/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs
public import Mathlib.Control.Random

/-!
# The measurable space adapter for `Rand`

`PseudoRandomM` adapts the existing `Rand` monad by forgetting the measurable-space argument.
-/

@[expose] public section

open MeasureTheory

/-- A measurable space monad for pseudo random number generation. -/
abbrev PseudoRandomM := Monad.toMeasurableSpaceMonad Rand
