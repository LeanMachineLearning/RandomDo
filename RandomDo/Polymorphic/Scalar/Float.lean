/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import RandomDo.Polymorphic.Scalar.Defs
public import RandomDo.Utils.Float
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float

/-!
# Floating-point scalars

This file makes `Float` an instance of `Scalar`, with the functions of core, so that a polymorphic
program on it runs.
-/

@[expose] public section

instance : HasExp Float := ⟨Float.exp⟩

instance : HasLog Float := ⟨Float.log⟩

instance : HasSqrt Float := ⟨Float.sqrt⟩

instance : Scalar Float where
