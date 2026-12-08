/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Scalar.Defs

/-!
# Vectors of polymorphic programs

`VecArith V R` makes `V n` a type of vectors of `n` scalars of `R`, with `Arith` and functions to
build a vector, read an entry and replace it. `Vec` adds `exp`, `log` and `sqrt`. Like `Arith`,
these classes have no axioms.

`get` and `set` are not exported, so that they do not clash with those of state monads.

## Main definitions

* `VecArith`, `Vec`: classes of vector types indexed by their size.
* `VecArith.replicate`: the vector whose entries all equal a scalar.
-/

@[expose] public section

/-- `VecArith V R` makes `V n` a type of vectors of `n` scalars of `R`, with `Arith` applied
entry by entry. -/
class VecArith (V : ℕ → Type*) (R : outParam Type*) [ScalarArith R] where
  /-- The arithmetic on the vectors of size `n`. -/
  toArith (n : ℕ) : Arith (V n) := by infer_instance
  /-- The vector of size `n` whose `i`-th entry is `f i`. -/
  ofFn (n : ℕ) (f : Fin n → R) : V n
  /-- The `i`-th entry of the vector `x`. -/
  get {n : ℕ} (x : V n) (i : Fin n) : R
  /-- The vector `x` with its `i`-th entry replaced by `a`. -/
  set {n : ℕ} (x : V n) (i : Fin n) (a : R) : V n

attribute [instance_reducible, instance] VecArith.toArith

/-- `Vec V R` is `VecArith V R` with `exp`, `log` and `sqrt` applied entry by entry. -/
class Vec (V : ℕ → Type*) (R : outParam Type*) [Scalar R] extends VecArith V R where
  /-- The exponential function on the vectors of size `n`. -/
  toHasExp (n : ℕ) : HasExp (V n) := by infer_instance
  /-- The logarithm function on the vectors of size `n`. -/
  toHasLog (n : ℕ) : HasLog (V n) := by infer_instance
  /-- The square root function on the vectors of size `n`. -/
  toHasSqrt (n : ℕ) : HasSqrt (V n) := by infer_instance

attribute [instance_reducible, instance] Vec.toHasExp Vec.toHasLog Vec.toHasSqrt

namespace VecArith

variable {V : ℕ → Type*} {R : Type*} [ScalarArith R] [VecArith V R]

/-- The vector of size `n` whose entries all equal `a`. -/
def replicate (n : ℕ) (a : R) : V n :=
  ofFn n fun _ ↦ a

end VecArith
