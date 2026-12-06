/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

meta import RandomDo.Polymorphic.Scalar.Float
import RandomDo.Polymorphic.Scalar.Float
import RandomDo.Polymorphic.Scalar.Real

/-!
# Scalars

These tests check that a function written once over `Scalar R` with `exp`, `log` and `sqrt` is
measurable at `ℝ` and `NNReal`, and runs at `Float`. They also check that these functions are
opt-in, so that they do not clash with those of Mathlib.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace Test.Scalar

-- Without `open Scalar`, `exp` is not the function of `HasExp`.
/-- error: Unknown identifier `exp` -/
#guard_msgs in
example {R : Type*} [Scalar R] (x : R) : R := exp x

-- Without `open Scalar`, `exp` is `Real.exp` under `open Real`.
open Real in
/-- info: rexp : ℝ → ℝ -/
#guard_msgs in
#check (exp : ℝ → ℝ)

-- Without `open Scalar`, `NNReal` has no negation, so it is not a `ScalarArith`.
/--
error: failed to synthesize instance of type class
  ScalarArith NNReal

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : ScalarArith NNReal := inferInstance

section

-- `open scoped Scalar` gives the instances on `NNReal`, but not the short names.
open scoped _root_.Scalar

example (x : NNReal) : -x = 0 := by simp

/-- error: Unknown identifier `exp` -/
#guard_msgs in
example {R : Type*} [Scalar R] (x : R) : R := exp x

end

-- Inside `Test.Scalar`, `open Scalar` would open this namespace.
open _root_.Scalar

private def f {R : Type*} [Scalar R] (x : R) : R := sqrt (exp x + log x)

-- This checks that `fun_prop` proves the measurability of `f` on the reals.
example : Measurable (f (R := ℝ)) := by unfold f; fun_prop

-- This checks that `fun_prop` proves the measurability of `f` on the nonnegative reals.
example : Measurable (f (R := NNReal)) := by unfold f; fun_prop

-- This checks that `simp` rewrites the functions of `Scalar` to those of Mathlib.
example (x : ℝ) : f x = Real.sqrt (Real.exp x + Real.log x) := by simp [f]

example (x : NNReal) :
    f x = NNReal.sqrt ((Real.exp x).toNNReal + (Real.log x).toNNReal) := by
  simp [f]

-- This checks that `f` runs on `Float`.
#guard f (1 : Float) == Float.sqrt (Float.exp 1 + Float.log 1)

end Test.Scalar
