/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module


/-!
# Special functions of polymorphic programs

`HasExp`, `HasLog` and `HasSqrt` give the functions `exp`, `log` and `sqrt` of polymorphic `rdo`
programs, on scalars and on vectors. Like `Arith`, they have no axioms.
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

/-- A type of vectors with a scalar product. -/
class HasDot (V : Nat → Type u) (R : Type v) where
  /-- The scalar product of two vectors. -/
  dot {n : Nat} : (V n) → (V n) → R

namespace UFunc

export HasExp (exp)

export HasLog (log)

export HasSqrt (sqrt)

export HasDot (dot)

end UFunc
