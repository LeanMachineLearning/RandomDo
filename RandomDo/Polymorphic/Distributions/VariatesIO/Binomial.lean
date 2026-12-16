/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Discrete.Binomial

/-!
# The binomial distribution on `VariatesIO`

This file gives the instance of `HasBinomial` on `VariatesIO`. It samples `Variates.binomial`,
imitating NumPy's `Generator.binomial`. It throws unless `0 ≤ p ≤ 1`.
-/

@[expose] public section

open Variates

instance : HasBinomial VariatesIO Float where
  binomial n p := (Variates.binomial n p).sample
