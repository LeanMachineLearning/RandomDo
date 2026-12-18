/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Cauchy

/-!
# The Cauchy distribution on `VariatesIO`

This file gives the instance of `HasCauchy` on `VariatesIO`. It draws `x₀ + γ * x` for `x` drawn
from `Variates.standardCauchy`, imitating NumPy's `Generator.standard_cauchy`. It throws for a
negative, NaN or infinite scale, or a NaN or infinite location.
-/

@[expose] public section

open Variates

instance : HasCauchy VariatesIO Float Float where
  cauchy x₀ γ := Distribution.sample {
    check := do
      if signBitSet γ then throw "scale < 0"
      checkFinite "loc" x₀
      checkFinite "scale" γ
    draw := do return Float.fma γ (← standardCauchy.draw) x₀ }
