/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Continuous.Normal

/-!
# The Gaussian distribution on `VariatesIO`

This file gives the instance of `HasGaussian` on `VariatesIO`. It samples
`Variates.normalOfVariance`, imitating NumPy's `Generator.normal` with the standard deviation `√v`.
It throws for a negative, NaN or infinite variance, or a NaN or infinite mean.
-/

@[expose] public section

open Variates

instance : HasGaussian VariatesIO Float Float Float where
  gaussian μ v := (normalOfVariance μ v).sample
