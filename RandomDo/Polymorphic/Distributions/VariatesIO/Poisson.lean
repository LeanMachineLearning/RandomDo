/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Discrete.Poisson

/-!
# The Poisson distribution on `VariatesIO`

This file gives the instance of `HasPoisson` on `VariatesIO`. It samples `Variates.poisson`,
imitating NumPy's `Generator.poisson`. It throws for a negative or NaN rate, and for a rate too
large for its draws to fit in an `Int64`.
-/

@[expose] public section

open Variates

instance : HasPoisson VariatesIO Float where
  poisson r := (Variates.poisson r).sample
