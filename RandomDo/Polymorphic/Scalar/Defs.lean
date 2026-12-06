/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Scalars of polymorphic programs

The typeclasses of this file give the operations that polymorphic `rdo` programs use on numbers,
namely the arithmetic, the numerals and the functions `exp`, `log` and `sqrt`. None of these classes
has axioms, so that both `ℝ`, to compute the distribution of a program, and `Float`, to run it, are
instances.

The functions `HasExp.exp`, `HasLog.log` and `HasSqrt.sqrt` are not exported to the root namespace,
so that they do not clash with `Real.exp` and the like. `open Scalar` gives their short names, and
makes `exp` ambiguous on `ℝ` when `Real` is open too.

## Main definitions

* `ScalarArith`: a measurable space with `+`, `-`, `*`, `/`, negation and numerals.
* `HasExp`, `HasLog`, `HasSqrt`: a type with an exponential, a logarithm or a square root function.
* `Scalar`: `ScalarArith` with the functions `exp`, `log` and `sqrt`.
-/

@[expose] public section

/-- `ScalarArith R` equips `R` with a measurable space structure, `+`, `-`, `*`, `/`, negation and
numerals, without any of their axioms. -/
class ScalarArith (R : Type*) extends MeasurableSpace R, Add R, Sub R, Mul R, Div R, Neg R, Zero R,
    One R, NatCast R, OfScientific R

/-- A type with an exponential function. -/
class HasExp (R : Type*) where
  /-- The exponential function. -/
  exp : R → R

/-- A type with a logarithm function. -/
class HasLog (R : Type*) where
  /-- The logarithm function. -/
  log : R → R

/-- A type with a square root function. -/
class HasSqrt (R : Type*) where
  /-- The square root function. -/
  sqrt : R → R

/-- `Scalar R` is `ScalarArith R` with the functions `exp`, `log` and `sqrt`. -/
class Scalar (R : Type*) extends ScalarArith R, HasExp R, HasLog R, HasSqrt R

namespace Scalar

export HasExp (exp)
export HasLog (log)
export HasSqrt (sqrt)

end Scalar
