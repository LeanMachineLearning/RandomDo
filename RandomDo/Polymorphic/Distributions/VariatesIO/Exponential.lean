/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Polymorphic.Distributions.VariatesIO.Basic
public import Variates.Continuous.Exponential

/-!
# The exponential distribution on `VariatesIO`

This file gives the instance of `HasExponential` on `VariatesIO`. It samples
`Variates.exponential`, NumPy's `Generator.exponential`, of mean `1 / r`.
-/

@[expose] public section

open Variates

/-- `Variates.exponential` takes the mean `1 / r`. Its check rejects a rate that is not positive. -/
instance : HasExponential VariatesIO Float Float where
  exponential r := (Variates.exponential (1 / r)).sample
