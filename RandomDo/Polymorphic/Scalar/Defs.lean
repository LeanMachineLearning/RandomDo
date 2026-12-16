/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Arith
public import RandomDo.Polymorphic.UFunc

/-!
# Scalars of polymorphic programs

The typeclasses of this file give the operations that polymorphic `rdo` programs use on numbers:
`ScalarArith` adds the numerals to `Arith`, and `Scalar` adds `exp`, `log` and `sqrt` of
`RandomDo.Polymorphic.UFunc`. None of these classes has axioms, so that both `ℝ` and `Float` are
instances.

These functions are not exported to the root namespace, so that they do not clash with `Real.exp`
and the like. `open Scalar` gives their short names, on scalars and on vectors.

## Main definitions

* `ScalarArith`: `Arith`, a measurable space with `+`, `-`, `*`, `/` and negation, with numerals.
* `Scalar`: `ScalarArith` with the functions `exp`, `log` and `sqrt`.
-/

@[expose] public section

/-- `ScalarArith R` is `Arith R` with numerals. -/
class ScalarArith (R : Type*) extends Arith R, Zero R, One R, NatCast R, OfScientific R

/-- `Scalar R` is `ScalarArith R` with `exp`, `log` and `sqrt`. -/
class Scalar (R : Type*) extends ScalarArith R, HasExp R, HasLog R, HasSqrt R

namespace Scalar

export UFunc (exp log sqrt)

end Scalar
