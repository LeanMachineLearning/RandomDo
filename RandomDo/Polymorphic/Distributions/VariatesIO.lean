/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
public import RandomDo.Polymorphic.Distributions.Defs
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float
public import Variates.Distributions

/-!
# The sampling monad `VariatesIO` and its distributions

This file defines the sampling monad `VariatesIO` and gives it the distributions of
`RandomDo.Polymorphic.Distributions.Defs`, so that a polymorphic program read at `m := VariatesIO`
samples. `VariatesIO` is the pseudorandom monad `PseudoRandT` whose state is a PCG-64 generator and
whose base monad is `IO`, so that a computation can throw on invalid parameters. The generator
produces uniform random bits, and the samplers of `Variates.Distributions` turn them into samples,
with the algorithms of numpy's `Generator`.

## Main definitions

* `VariatesIO`: the pseudorandom monad with the samplers of Variates.
* `VariatesIO.runWith`: run a computation of `VariatesIO` from a seed.
-/

@[expose] public section

open Variates MeasureTheory

/-- The tag of the samplers of `Variates`. Other samplers on a PCG-64 generator would use another
tag, so that their instances do not conflict with those of `VariatesIO`. -/
inductive VariatesTag

/-- The pseudorandom monad with the samplers of `Variates`, on a PCG-64 generator and over `IO`. -/
abbrev VariatesIO : (α : Type) → [MeasurableSpace α] → Type := PseudoRandT VariatesTag PCG64 IO

/-- Run `prog` with a PCG-64 generator initialized from `seed`. -/
def VariatesIO.runWith {α : Type} [MeasurableSpace α] (prog : VariatesIO α) (seed : ℕ) : IO α :=
  PseudoRandT.runWithSeed (fun s ↦ PCG64.seed s) seed prog

instance : HasGaussian VariatesIO Float Float Float where
  gaussian μ v := normalOfVariance μ v

/-- `Variates.exponential` takes the mean `1 / r`. The rate `r` must be positive: at `r = 0`, the
mean would be infinite, and `expMeasure 0` is the zero measure. -/
instance : HasExponential VariatesIO Float Float where
  exponential r := do
    unless 0 < r do throw <| IO.userError s!"expected 0 < r, got {r}"
    Variates.exponential (1 / r)

instance : HasUniformInterval VariatesIO Nat where
  uniformInterval a b := uniformBoundedNat a b

instance : HasUniformInterval VariatesIO Int where
  uniformInterval a b := uniformBoundedInt a b

instance : HasUniformInterval VariatesIO Float where
  uniformInterval a b := Variates.uniform a b

instance : HasBernoulli VariatesIO Float where
  bernoulli p := return (← Variates.bernoulli p) == 1

instance : HasBinomial VariatesIO Float where
  binomial n p := Variates.binomial n p

instance : HasDistributions VariatesIO Float Float where
