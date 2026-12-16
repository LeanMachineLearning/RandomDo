/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Polymorphic.Distributions.VariatesIO.Basic
public import Variates.Discrete.Binomial

/-!
# The Bernoulli distribution on `VariatesIO`

This file gives the instance of `HasBernoulli` on `VariatesIO`. It samples `Variates.bernoulli`,
NumPy's `Generator.binomial(1, p)`, which throws unless `0 ≤ p ≤ 1`, and reads the draw `1` as
`true`.
-/

@[expose] public section

open Variates

instance : HasBernoulli VariatesIO Float where
  bernoulli p := return (← Variates.bernoulli p) == 1
