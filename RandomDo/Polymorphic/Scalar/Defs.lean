/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Arith
public import RandomDo.Polymorphic.SpecialFunctions

/-!
# Scalars of polymorphic programs

`ScalarArith` adds the numerals to `Arith`, and `Scalar` adds `exp`, `log` and `sqrt`.

These functions are not exported to the root namespace, so that they do not clash with `Real.exp`
and the like. `open Scalar` gives their short names, on scalars and on vectors.
-/

@[expose] public section

/-- `ScalarArith R` is `Arith R` with numerals. -/
class ScalarArith (R : Type*) extends Arith R, Zero R, One R, NatCast R, OfScientific R

/-- `Scalar R` is `ScalarArith R` with `exp`, `log` and `sqrt`. -/
class Scalar (R : Type*) extends ScalarArith R, HasExp R, HasLog R, HasSqrt R

namespace Scalar

export HasExp (exp)
export HasLog (log)
export HasSqrt (sqrt)

end Scalar
