/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
public import RandomDo.Polymorphic.Distributions
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float
public import Sampler.Distributions

/-!
# The sampling monad

`RandM` is the monad in which polymorphic programs are run. It is the pseudorandom monad
`PseudoRandT` whose state is a PCG-64 generator and whose base monad is `IO`, so that a computation
can throw on invalid parameters. The generator produces uniform random bits, and the samplers of
`Sampler.Distributions` turn them into samples from each distribution of
`RandomDo.Polymorphic.Distributions`, with the algorithms of numpy's `Generator`.
-/

@[expose] public section

open Sampler MeasureTheory

/-- The tag of the samplers of `Sampler`. Other samplers on a PCG-64 generator would use another
tag, so that their instances do not conflict with those of `RandM`. -/
inductive SamplerTag

/-- The pseudorandom monad with the samplers of `Sampler`, on a PCG-64 generator and over `IO`. -/
abbrev RandM := PseudoRandT SamplerTag Sampler.PCG64 IO

/-- Run `prog` with a PCG-64 generator initialized from `seed`. -/
def RandM.runWith {α : Type} [MeasurableSpace α] (prog : RandM α) (seed : ℕ) : IO α :=
  PseudoRandT.runWithSeed (fun s ↦ mkPCG64 s) seed prog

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
