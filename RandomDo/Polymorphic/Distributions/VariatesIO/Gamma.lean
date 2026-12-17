/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Gamma

/-!
# The gamma distribution on `VariatesIO`

This file gives the instance of `HasGamma` on `VariatesIO`. It draws `x / r` for `x` drawn from
`Variates.standardGamma a`, imitating NumPy's `Generator.standard_gamma`. It throws for a
nonpositive, NaN or infinite parameter.
-/

@[expose] public section

open Variates

instance : HasGamma VariatesIO Float Float where
  gamma a r := Distribution.sample {
    check := do
      if a ≤ 0 then throw "shape <= 0"
      if r ≤ 0 then throw "rate <= 0"
      checkFinite "shape" a
      checkFinite "rate" r
    draw := do return (← (standardGamma a).draw) / r }
