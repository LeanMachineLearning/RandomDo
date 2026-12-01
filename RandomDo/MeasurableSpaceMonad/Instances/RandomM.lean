/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

public import Mathlib.Probability.ProductMeasure

/-!
# Random-source computations

The existing `RandomM` and `SampleM` representations of computations that consume a random
source while preserving its distribution.
-/

@[expose] public section

open MeasureTheory

universe u w

/-- A monad for random number generation. -/
structure RandomM (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω)
    (α : Type u) [MeasurableSpace α] where
  /-- Draws a value from a state of the source of randomness, and hands back the state left for the
  next draw. -/
  sample : Ω → α × Ω
  measurePreserving : MeasurePreserving sample P ((Measure.map (Prod.fst ∘ sample) P).prod P)

/-- A `RandomM` computation with a sequence of source states, using the product measure. -/
abbrev SampleM (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) :=
  RandomM (ℕ → Ω) (Measure.infinitePi fun _ : ℕ ↦ P)
