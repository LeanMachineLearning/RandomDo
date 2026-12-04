/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Defs
public import RandomDo.Polymorphic.Distributions
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float
public import Sampler

/-!
# The sampling monad

`RandM` is the monad in which polymorphic programs are run. A computation in `RandM` reads and
updates the state of a PCG-64 generator to draw its samples, and runs in `IO` so that it can throw
on invalid parameters. This file equips `RandM` with a way to sample from each distribution of
`RandomDo.Polymorphic.Distributions`, given by the samplers of `Sampler.Distributions`.
-/

@[expose] public section

open Sampler

/-- `RandPCG IO` seen as a `MeasurableSpaceMonad`, so that polymorphic programs can be run in it. -/
abbrev RandM := Monad.toMeasurableSpaceMonad (RandPCG IO)

/-- Alias for `RandPCG.runWith` in `RandM`. -/
def RandM.runWith {α : Type} [MeasurableSpace α] (prog : RandM α) (seed : ℕ) : IO α :=
  RandPCG.runWith (m := IO) seed prog

instance : HasGaussian RandM Float Float Float where
  gaussian μ v := normalOfVariance μ v

instance : HasExponential RandM Float Float where
  exponential s := exponential s

instance : HasUniform RandM Nat where
  uniform a b := uniformBoundedNat a b

instance : HasUniform RandM Int where
  uniform a b := uniformBoundedInt a b

instance : HasUniform RandM Float where
  uniform a b := uniform a b

instance : HasBernoulli RandM Float where
  bernoulli p := return (← bernoulli p) == 1

instance : HasBinomial RandM Float where
  binomial n p := return (← binomial n p)
