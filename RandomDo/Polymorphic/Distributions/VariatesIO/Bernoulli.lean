/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.MeasurableSpaceMonad.Instances.VariatesIO
public import Variates.Discrete.Binomial
import RandomDo.RDo.Core

/-!
# The Bernoulli distribution on `VariatesIO`

This file gives the instance of `HasBernoulli` on `VariatesIO`. It samples `Variates.bernoulli`,
imitating NumPy's `Generator.binomial(1, p)`, and reads the draw `1` as `true`. It throws unless
`0 ≤ p ≤ 1`.
-/

@[expose] public section

open Variates
open scoped MeasureTheory

instance : HasBernoulli VariatesIO Float where
  bernoulli p := rdo return (← (bernoulli p).sample) == 1
