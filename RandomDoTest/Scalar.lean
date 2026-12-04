module

import RandomDo.Polymorphic.Scalar
meta import RandomDo.Polymorphic.Scalar

set_option linter.style.header false
set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Scalars

These tests check that a function written once over `Scalar R` with `exp`, `log` and `sqrt` is
measurable at `ℝ` and `NNReal`, and runs at `Float`.
-/

namespace Test.Scalar

private def f {R : Type*} [Scalar R] (x : R) : R := sqrt (exp x + log x)

-- This checks that `fun_prop` proves the measurability of `f` on the reals.
example : Measurable (f (R := ℝ)) := by unfold f; fun_prop

-- This checks that `fun_prop` proves the measurability of `f` on the nonnegative reals.
example : Measurable (f (R := NNReal)) := by unfold f; fun_prop

-- This checks that `f` runs on `Float`.
#guard f (1 : Float) == Float.sqrt (Float.exp 1 + Float.log 1)

end Test.Scalar
