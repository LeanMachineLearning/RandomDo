/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Polymorphic.Distributions.VariatesIO.Basic
public import Variates.Continuous.Uniform
public import Variates.Discrete.Integers

/-!
# The uniform distribution on an interval on `VariatesIO`

This file gives the instances of `HasUniformInterval` on `VariatesIO`, on `ℕ` and `ℤ`, which sample
`Variates.uniformBoundedNat` and `Variates.uniformBoundedInt`, NumPy's `Generator.integers`, and on
`Float`, which samples `Variates.uniform`, NumPy's `Generator.uniform`. They throw for an empty
interval.
-/

@[expose] public section

open Variates

instance : HasUniformInterval VariatesIO Nat where
  uniformInterval a b := (uniformBoundedNat a b).sample

instance : HasUniformInterval VariatesIO Int where
  uniformInterval a b := (uniformBoundedInt a b).sample

instance : HasUniformInterval VariatesIO Float where
  uniformInterval a b := (Variates.uniform a b).sample
