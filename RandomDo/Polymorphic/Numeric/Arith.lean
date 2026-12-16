/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import RandomDo.Polymorphic.Numeric.UFunc

/-!
# Arithmetic of polymorphic programs

This file gathers the typeclasses that bundle the operations polymorphic `rdo` programs use on
numbers. They only bundle existing classes, without axioms, so that both `ℝ` and `Float` are
instances.

## Main definitions

* `Arith`: a measurable space with `+`, `-`, `*`, `/` and negation, shared by scalars and vectors.
* `ScalarArith`: `Arith` with numerals.
* `Scalar`: `ScalarArith` with the functions `exp`, `log` and `sqrt` of
  `RandomDo.Polymorphic.Numeric.UFunc`.

## Implementation notes

`exp`, `log` and `sqrt` are not exported to the root namespace, so that they do not clash with
`Real.exp` and the like. `open UFunc` gives their short names.
-/

@[expose] public section

/-- A measurable space with `+`, `-`, `*`, `/` and negation, without any of their axioms. -/
class Arith (α : Type*) extends MeasurableSpace α, Add α, Sub α, Mul α, Div α, Neg α

/-- `ScalarArith R` is `Arith R` with numerals. -/
class ScalarArith (R : Type*) extends Arith R, Zero R, One R, NatCast R, OfScientific R

/-- `Scalar R` is `ScalarArith R` with `exp`, `log` and `sqrt`. -/
class Scalar (R : Type*) extends ScalarArith R, HasExp R, HasLog R, HasSqrt R
