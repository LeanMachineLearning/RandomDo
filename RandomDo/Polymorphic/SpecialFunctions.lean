/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

import Mathlib.Init

/-!
# Special functions of polymorphic programs

`HasExp`, `HasLog` and `HasSqrt` give the functions `exp`, `log` and `sqrt` of polymorphic `rdo`
programs, on scalars and on vectors. Like `Arith`, they have no axioms.
-/

@[expose] public section

/-- A type with an exponential function. -/
class HasExp (α : Type*) where
  /-- The exponential function. -/
  exp : α → α

/-- A type with a logarithm function. -/
class HasLog (α : Type*) where
  /-- The logarithm function. -/
  log : α → α

/-- A type with a square root function. -/
class HasSqrt (α : Type*) where
  /-- The square root function. -/
  sqrt : α → α
