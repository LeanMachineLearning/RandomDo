/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import RandomDo.NumLean.PCG64.MeasurableSpace
public import RandomDo.Sampling.Float
public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

/-!
# Sampling with `PCG64M`

## Main definitions

* `PCG64M`: a pure state sampler with its own primitive instances.
* `PseudoRandM.run`: run from an explicit generator state and return the value and final state.
* `PCG64M.runWithSeed`: sample from a fresh generator initialized with a given seed.

`PCG64M` is an abbreviation for `PseudoRandM PCG64M.Tag NumLean.PCG64`.
The shared wrapper supplies the measurable monad structure and laws, while the tag selects this
interpretation's sampling primitives. The shared `run` and `run'` use ordinary state values;
`runWithSeed` selects `mkPCG64` to initialize the generator.

Uniform sampling uses NumLean's PCG64 conversion: the top 53 bits of one 64-bit output are scaled
by `2⁻⁵³`. This preserves NumLean's uniform stream for the same seed. Bernoulli sampling uses
`bernoulliOfUniform`; it does not use NumLean's binomial algorithm or promise the same Bernoulli
stream. Both primitives thread the state and do not split the generator.
-/

@[expose] public section

namespace MeasureTheory

open NumLean

universe u

/-- Type-level label for the standard PCG64 sampling primitives. -/
inductive PCG64M.Tag

/-- A pure `PCG64` sampler with independently selected primitive instances. -/
abbrev PCG64M := PseudoRandM PCG64M.Tag PCG64

instance : HasUniform PCG64M Float where
  uniform := PseudoRandT.Internal.ofState (NumLean.random (m := Id))

instance : HasBernoulli PCG64M Float where
  bernoulli := bernoulliOfUniform

namespace PCG64M

/-- Run a sampler from a fresh seeded generator, returning only its result. -/
abbrev runWithSeed {α : Type u} [MeasurableSpace α] : Nat → PCG64M α → α :=
  PseudoRandM.runWithSeed (mkPCG64 ·)

end PCG64M

end MeasureTheory
