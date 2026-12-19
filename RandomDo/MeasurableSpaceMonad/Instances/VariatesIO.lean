/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float
public import Variates.Distribution

/-!
# The sampling monad `VariatesIO`

This file defines the pseudorandom sampling monad `VariatesIO`. The other files of this folder give
its distributions instances of `RandomDo.Polymorphic.Distributions.Defs`, one per distribution, so
that a polymorphic `rdo` program read at `m := VariatesIO` defines a pseudorandom sampler. The
sampling algorithms used in `VariatesIO` are based on their `NumPy` counterparts. `VariatesIO` is
essentially a state monad (storing the state of the `PCG64` sampler) but is based over `IO` so that
it can throw errors on invalid inputs.

## Main definitions

* `VariatesIO`: the pseudorandom monad with the samplers of Variates.
* `VariatesIO.runWith`: run a computation of `VariatesIO` from a seed.

-/

@[expose] public section

open Variates MeasureTheory

instance PCG64.instMeasurableSpace : MeasurableSpace PCG64 := ⊤

/-- The tag of the samplers of `Variates`. Other samplers on a PCG-64 generator would use another
tag, so that their instances do not conflict with those of `VariatesIO`. -/
inductive VariatesTag

/-- The pseudorandom monad with the samplers of `Variates`, on a PCG-64 generator and over `IO`. -/
abbrev VariatesIO : (α : Type) → [MeasurableSpace α] → Type :=
  PseudoRandT VariatesTag PCG64 (Monad.toMeasurableSpaceMonad IO)

/-- Run `prog` with a PCG-64 generator initialized from `seed`. -/
def VariatesIO.runWith {α : Type} [MeasurableSpace α] (prog : VariatesIO α) (seed : ℕ) : IO α :=
  PseudoRandT.runWithSeed (fun s ↦ PCG64.seed s) seed prog
