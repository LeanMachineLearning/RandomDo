/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Control.Random
public import RandomDo.ForMathlib.MeasureTheory.MeasurableSpace.StdGen
public import RandomDo.Sampling.Float
public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

/-!
# Sampling with `StdGenM`

## Main definitions

* `StdGenM`: a pure state sampler with its own primitive instances.
* `PseudoRandM.run`: run from an explicit generator state and return the value and final state.
* `StdGenM.runWithSeed`: sample from a fresh generator initialized with a given seed.

`StdGenM` is an abbreviation for `PseudoRandM StdGenM.Tag StdGen`.
The shared wrapper supplies the measurable monad structure and laws, while the tag selects this
interpretation's sampling primitives. The shared `run` and `run'` use ordinary state values;
`runWithSeed` selects `mkStdGen` to initialize the generator.

Uniform sampling uses core's `randNat` through `Random.rand (Fin (2 ^ 53))`, then scales by
`2⁻⁵³` to obtain a `Float` in `[0, 1)`. It inherits core's approximate bounded sampling algorithm,
including its small modulo bias; it is not an exact continuous uniform distribution. Bernoulli
sampling uses `bernoulliOfUniform`. Both primitives thread the state without splitting it.
-/

@[expose] public section

namespace MeasureTheory

universe u

/-- Type-level label for the standard StdGen sampling primitives. -/
inductive StdGenM.Tag

/-- A pure `StdGen` sampler with independently selected primitive instances. -/
abbrev StdGenM := PseudoRandM StdGenM.Tag StdGen

instance : HasUniform StdGenM Float where
  uniform := PseudoRandT.Internal.ofState (do
    let x ← Random.rand (Fin (2 ^ 53))
    return x.val.toFloat * (Float.ofBits <| 0x3CA <<< (52 : UInt64)) : Rand Float)

instance : HasBernoulli StdGenM Float where
  bernoulli := bernoulliOfUniform

namespace StdGenM

/-- Run a sampler from a fresh seeded generator, returning only its result. -/
abbrev runWithSeed {α : Type u} [MeasurableSpace α] : Nat → StdGenM α → α :=
  PseudoRandM.runWithSeed (mkStdGen ·)

end StdGenM

end MeasureTheory
