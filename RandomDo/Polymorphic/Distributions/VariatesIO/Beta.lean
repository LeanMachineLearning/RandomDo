/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Beta

/-!
# The beta distribution on `VariatesIO`

This file gives the instance of `HasBeta` on `VariatesIO`. It samples `Variates.beta`, imitating
NumPy's `Generator.beta`. It throws for a nonpositive, NaN or infinite parameter.
-/

@[expose] public section

open Variates

instance : HasBeta VariatesIO Float Float where
  beta a b := (beta a b).sample
