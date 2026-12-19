/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Discrete.Geometric
import RandomDo.RDo.Core

/-!
# The geometric distribution on `VariatesIO`

This file gives the instance of `HasGeometric` on `VariatesIO`. It samples `Variates.geometric`,
imitating NumPy's `Generator.geometric`. It throws unless `0 < p ≤ 1`.
-/

@[expose] public section

open Variates
open scoped MeasureTheory

/-- `Variates.geometric` counts the trials up to the first success, as numpy, and `HasGeometric`
the failures before it, as Mathlib's `geometricMeasure`: the sample is one less. -/
instance : HasGeometric VariatesIO Float where
  geometric p := rdo return (← (geometric p).sample) - 1
