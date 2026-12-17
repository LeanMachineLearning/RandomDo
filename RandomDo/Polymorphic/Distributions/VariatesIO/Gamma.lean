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

This file gives the instance of `HasGamma` on `VariatesIO`. It samples `Variates.gamma`, imitating
NumPy's `Generator.gamma` with the scale `1 / r`. It throws for a nonpositive shape, a nonpositive
rate, or a NaN or infinite parameter.
-/

@[expose] public section

open Variates

/-- Variates draws `0` for a zero shape, which this instance rejects. -/
instance : HasGamma VariatesIO Float Float where
  gamma a r :=
    let d := gamma a (1 / r)
    Distribution.sample { d with check := do d.check; if a == 0 then throw "shape = 0" }
