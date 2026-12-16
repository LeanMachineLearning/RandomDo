/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module


/-!
# Typeclasses for polymorphic special functions

`HasExp`, `HasLog` and `HasSqrt` give the functions `exp`, `log` and `sqrt` of polymorphic `rdo`
This file defines typeclasses `HasExp`, `HasLog` and `HasSqrt` for defining polymorphic `exp`, `log` and `sqrt` on a type. It has no axioms so that (for example) `ℝ` and `Float` are both instances. 
-/

@[expose] public section

universe u v

/-- A type with an exponential function. -/
class HasExp (α : Type u) where
  /-- The exponential function. -/
  exp : α → α

/-- A type with a logarithm function. -/
class HasLog (α : Type u) where
  /-- The logarithm function. -/
  log : α → α

/-- A type with a square root function. -/
class HasSqrt (α : Type u) where
  /-- The square root function. -/
  sqrt : α → α

namespace UFunc

export HasExp (exp)

export HasLog (log)

export HasSqrt (sqrt)

end UFunc
