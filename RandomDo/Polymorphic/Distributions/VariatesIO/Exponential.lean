/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Exponential

/-!
# The exponential distribution on `VariatesIO`

This file gives the instance of `HasExponential` on `VariatesIO`. It draws `x / r` for `x` drawn
from `Variates.standardExponential`, imitating NumPy's `Generator.standard_exponential`. It throws
for a nonpositive, NaN or infinite rate.
-/

@[expose] public section

open Variates

instance : HasExponential VariatesIO Float Float where
  exponential r := Distribution.sample {
    check := do
      if r ≤ 0 then throw "rate <= 0"
      checkFinite "rate" r
    draw := do return (← standardExponential.draw) / r }
