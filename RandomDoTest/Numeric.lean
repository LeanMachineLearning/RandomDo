module

import RandomDo.Polymorphic.Numeric
meta import RandomDo.Polymorphic.Numeric

set_option linter.style.header false
set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Numeric types

These tests check that a function written once over `Numeric R` is measurable at `ℝ` and runs at
`Float`.
-/

namespace Test.Numeric

private def f {R : Type*} [Numeric R] (x : R) : R := Numeric.sqrt (Numeric.exp x + Numeric.log x)

-- This checks that `fun_prop` proves the measurability of `f` on the reals.
example : Measurable (f (R := ℝ)) := by unfold f; fun_prop

-- This checks that `f` runs on `Float`.
#guard f (1 : Float) == Float.sqrt (Float.exp 1 + Float.log 1)

end Test.Numeric
