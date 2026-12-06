/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Measurable space structure on `Float`
-/

@[expose] public section

instance instMeasurableSpaceFloat : MeasurableSpace Float := ⊤
