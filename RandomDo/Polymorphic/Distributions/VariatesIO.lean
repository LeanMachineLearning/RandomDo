/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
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
with the algorithms of NumPy's `Generator`.

The samplers reject invalid probabilities, negative variances, nonpositive rates and empty
intervals. For uniform draws, the integers in the interval must fit in `Int64` and the width of a
real interval must be finite in `Float`. These limits do not restrict the corresponding measures.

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
  -- Variates rejects a negative sign bit, but both signed zeros denote variance zero.
  gaussian μ v := normalOfVariance μ (if v == 0 then 0 else v)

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
  uniformInterval a b := do
    -- Variates accepts equal endpoints, whereas the interval [a, a) is empty.
    unless a < b do throw <| IO.userError s!"expected a < b, got {a} and {b}"
    Variates.uniform a b

instance : HasBernoulli VariatesIO Float where
  bernoulli p := return (← Variates.bernoulli p) == 1

instance : HasBinomial VariatesIO Float where
  binomial n p := Variates.binomial n p

instance : HasDistributions VariatesIO Float where
