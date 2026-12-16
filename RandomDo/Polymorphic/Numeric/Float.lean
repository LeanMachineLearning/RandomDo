/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Numeric.Arith
public import RandomDo.Utils.Float
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Float

/-!
# Floating-point scalars

This file specifies the `Float` instances for `HasExp`, `HasLog`, `HasSqrt` and `Scalar`
using the definitions from lean core.
-/

@[expose] public section

instance : HasExp Float := ⟨Float.exp⟩

instance : HasLog Float := ⟨Float.log⟩

instance : HasSqrt Float := ⟨Float.sqrt⟩

instance : Scalar Float where
