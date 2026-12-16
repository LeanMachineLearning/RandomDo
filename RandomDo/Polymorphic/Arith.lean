/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Arithmetic of polymorphic programs

`Arith` gives the arithmetic of polymorphic `rdo` programs, shared by scalars and vectors.
-/

@[expose] public section

/-- A measurable space with `+`, `-`, `*`, `/` and negation, without any of their axioms. -/
class Arith (α : Type*) extends MeasurableSpace α, Add α, Sub α, Mul α, Div α, Neg α
