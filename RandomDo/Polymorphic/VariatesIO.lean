/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
public import RandomDo.Polymorphic.Distributions
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float
public import Variates.Distributions

/-!
# The sampling monad

`VariatesIO` is the monad in which polymorphic programs are run. It is the pseudorandom monad
`PseudoRandT` whose state is a PCG-64 generator and whose base monad is `IO`, so that a computation
can throw on invalid parameters. The generator produces uniform random bits, and the samplers of
`Variates.Distributions` turn them into samples from each distribution of
`RandomDo.Polymorphic.Distributions`, with the algorithms of numpy's `Generator`.
-/

@[expose] public section

open Variates MeasureTheory

/-- The tag of the samplers of `Variates`. Other samplers on a PCG-64 generator would use another
tag, so that their instances do not conflict with those of `VariatesIO`. -/
inductive VariatesTag

/-- The pseudorandom monad with the samplers of `Variates`, on a PCG-64 generator and over `IO`. -/
abbrev VariatesIO := PseudoRandT VariatesTag PCG64 IO

/-- Run `prog` with a PCG-64 generator initialized from `seed`. -/
def VariatesIO.runWith {α : Type} [MeasurableSpace α] (prog : VariatesIO α) (seed : ℕ) : IO α :=
  PseudoRandT.runWithSeed (fun s ↦ PCG64.seed s) seed prog

instance : HasGaussian VariatesIO Float Float Float where
  gaussian μ v := normalOfVariance μ v

instance : HasExponential VariatesIO Float Float where
  exponential s := exponential s

instance : HasUniformInterval VariatesIO Nat where
  uniformInterval a b := uniformBoundedNat a b

instance : HasUniformInterval VariatesIO Int where
  uniformInterval a b := uniformBoundedInt a b

instance : HasUniformInterval VariatesIO Float where
  uniformInterval a b := uniform a b

instance : HasBernoulli VariatesIO Float where
  bernoulli p := return (← bernoulli p) == 1

instance : HasBinomial VariatesIO Float where
  binomial n p := return (← binomial n p)
