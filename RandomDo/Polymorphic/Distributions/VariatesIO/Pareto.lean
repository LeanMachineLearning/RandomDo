/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Pareto

/-!
# The Pareto distribution on `VariatesIO`

This file gives the instance of `HasPareto` on `VariatesIO`. It draws `t * (x + 1)` for `x` drawn
from `Variates.pareto r`, imitating NumPy's `Generator.pareto`, which is the Pareto distribution of
minimum `1` shifted to `0`. It throws for a nonpositive, NaN or infinite parameter.
-/

@[expose] public section

open Variates

instance : HasPareto VariatesIO Float Float where
  pareto t r := Distribution.sample {
    check := do
      if t ≤ 0 then throw "scale <= 0"
      if r ≤ 0 then throw "shape <= 0"
      checkFinite "scale" t
      checkFinite "shape" r
    draw := do return t * ((← (pareto r).draw) + 1) }
