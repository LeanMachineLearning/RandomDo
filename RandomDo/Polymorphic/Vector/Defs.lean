/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Scalar.Defs

/-!
# Vectors of polymorphic programs

Given a family `V : ℕ → Type*` representing vectors with entries in `R` and such that `V n` is
the type of the vectors of size `n`, this file equips vectors with the same arithmetic as scalars,
applied entry by entry. It defines the classes `VecArith V R` and `Vec V R` giving each `V n` the
operations of `Arith`, `HasExp`, `HasLog` and `HasSqrt`, and the functions `ofFn`, `get` and `set`,
which build a vector, read an entry and replace it.

`get` and `set` are not exported, so that they do not clash with those of state monads.

## Main definitions

* `VecArith`, `Vec`: classes of vector types indexed by their size.
* `VecArith.replicate`: the vector whose entries all equal a scalar.
-/

@[expose] public section

/-- `VecArith V R` gives the type `V n` of the vectors of size `n` with entries in `R` the
operations of `Arith`, applied entry by entry, and functions to build and read its vectors. -/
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

namespace VecArith

variable {V : ℕ → Type*} {R : Type*} [ScalarArith R] [VecArith V R]

/-- The vector of size `n` whose entries all equal `a`. -/
def replicate (n : ℕ) (a : R) : V n :=
  ofFn n fun _ ↦ a

end VecArith

/-- `Vec V R` is `VecArith V R` with `exp`, `log` and `sqrt` applied entry by entry. -/
class Vec (V : ℕ → Type*) (R : outParam Type*) [Scalar R] extends VecArith V R where
  /-- The exponential function on the vectors of size `n`. -/
  toHasExp (n : ℕ) : HasExp (V n) := by infer_instance
  /-- The logarithm function on the vectors of size `n`. -/
  toHasLog (n : ℕ) : HasLog (V n) := by infer_instance
  /-- The square root function on the vectors of size `n`. -/
  toHasSqrt (n : ℕ) : HasSqrt (V n) := by infer_instance
  HasDot : HasDot V R := by infer_instance

attribute [instance_reducible, instance] Vec.toHasExp Vec.toHasLog Vec.toHasSqrt Vec.HasDot
