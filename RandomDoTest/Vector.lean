module

meta import RandomDo.Polymorphic.Vector.Pi
meta import RandomDo.Polymorphic.Vector.Tensor
import Mathlib.Analysis.InnerProductSpace.PiL2
import RandomDo.Polymorphic.Scalar.Real
import RandomDo.Polymorphic.Vector.Pi
import RandomDo.Polymorphic.Vector.PiLp
import RandomDo.Polymorphic.Vector.Tensor

set_option linter.style.header false
set_option linter.privateModule false
set_option linter.hashCommand false

/-!
# Vectors

These tests check that a function written once over `Arith` runs on scalars and on vectors, and
that a function written once over `VecArith` or `Vec` is measurable at `fun n ↦ Fin n → ℝ` and
at `fun n ↦ WithLp p (Fin n → ℝ)`, such as `EuclideanSpace`, and runs at `fun n ↦ Fin n → Float`
and at `TensorVec`.
-/

namespace Test.Vector

open _root_.Scalar VecArith

/-! ## A function on scalars and on vectors alike -/

private def f {α : Type*} [Arith α] [HasExp α] (x y : α) : α := exp x * y - x / y + -y

-- This checks that `fun_prop` proves the measurability of `f` on reals and on vectors of reals.
example : Measurable fun p : ℝ × ℝ ↦ f p.1 p.2 := by unfold f; fun_prop

example : Measurable fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) ↦ f p.1 p.2 := by unfold f; fun_prop

-- This checks that `simp` computes `f` on vectors coordinate by coordinate.
example (x y : Fin 3 → ℝ) (i : Fin 3) :
    f x y i = Real.exp (x i) * y i - x i / y i + -y i := by
  simp [f]

example : Measurable (log : (Fin 3 → ℝ) → Fin 3 → ℝ) := by fun_prop

example : Measurable (sqrt : (Fin 3 → ℝ) → Fin 3 → ℝ) := by fun_prop

/-! ## Functions on vectors of any size -/

/-- Add `1` to each entry. -/
private def shift {V : ℕ → Type*} {R : Type*} [ScalarArith R] [VecArith V R] {n : ℕ}
    (x : V n) : V n :=
  x + replicate n 1

/-- Add `1` to the first entry only. -/
private def bump {V : ℕ → Type*} {R : Type*} [ScalarArith R] [VecArith V R] {n : ℕ}
    (x : V (n + 1)) : V (n + 1) :=
  set x 0 (get x 0 + 1)

/-- The sum of the entries. -/
private def sum {V : ℕ → Type*} {R : Type*} [ScalarArith R] [VecArith V R] {n : ℕ}
    (x : V n) : R :=
  (List.finRange n).foldl (fun s i ↦ s + get x i) 0

-- This checks that `fun_prop` goes through the functions of `VecArith` on vectors of reals.
example : Measurable (shift (V := fun n ↦ Fin n → ℝ) (n := 3)) := by unfold shift; fun_prop

example : Measurable (bump (V := fun n ↦ Fin n → ℝ) (n := 2)) := by unfold bump; fun_prop

example : Measurable fun a : ℝ ↦ ofFn (V := fun n ↦ Fin n → ℝ) 3 fun i ↦ a * i := by fun_prop

-- This checks that `simp` computes the functions of `VecArith` on vectors of reals.
example (x : Fin 3 → ℝ) (i : Fin 3) : shift (V := fun n ↦ Fin n → ℝ) x i = x i + 1 := by
  simp [shift]

example (x : Fin 3 → ℝ) : bump (V := fun n ↦ Fin n → ℝ) x 0 = x 0 + 1 := by simp [bump]

/-- The function `log (exp x + 1)`, entry by entry, through `Vec`. -/
private def softplus {V : ℕ → Type*} {R : Type*} [Scalar R] [Vec V R] {n : ℕ} (x : V n) :
    V n :=
  log (exp x + replicate n 1)

example : Measurable (softplus (V := fun n ↦ Fin n → ℝ) (n := 3)) := by unfold softplus; fun_prop

example (x : Fin 3 → ℝ) (i : Fin 3) :
    softplus (V := fun n ↦ Fin n → ℝ) x i = Real.log (Real.exp (x i) + 1) := by
  simp [softplus]

-- This checks that the instances given by default in `VecArith` and `Vec` are those on functions.
example {R : Type} [Scalar R] (n : ℕ) :
    VecArith.toArith (V := fun n ↦ Fin n → R) n = (inferInstance : Arith (Fin n → R)) := by
  with_reducible_and_instances rfl

example {R : Type} [Scalar R] (n : ℕ) :
    Vec.toHasExp (V := fun n ↦ Fin n → R) n = (inferInstance : HasExp (Fin n → R)) := by
  with_reducible_and_instances rfl

-- This checks that the functions run on vectors of floats.
#guard sum (V := fun n ↦ Fin n → Float) (fun i : Fin 3 ↦ (i : ℕ).toFloat) == 3

/-! ## Euclidean and `Lᵖ` spaces -/

/-- The Euclidean space `ℝ ^ n`, as a family of vector types. -/
private abbrev E : ℕ → Type := fun n ↦ EuclideanSpace ℝ (Fin n)

-- This checks that `fun_prop` goes through the functions on Euclidean spaces.
example : Measurable fun p : E 3 × E 3 ↦ f p.1 p.2 := by unfold f; fun_prop

example : Measurable (shift (V := E) (n := 3)) := by unfold shift; fun_prop

example : Measurable (bump (V := E) (n := 2)) := by unfold bump; fun_prop

example : Measurable (softplus (V := E) (n := 3)) := by unfold softplus; fun_prop

example : Measurable fun a : ℝ ↦ ofFn (V := E) 3 fun i ↦ a * i := by fun_prop

example : Measurable (sqrt : E 3 → E 3) := by fun_prop

-- This checks that the instances hold for any `p`.
example {p : ENNReal} : Measurable (softplus (V := fun n ↦ WithLp p (Fin n → ℝ)) (n := 3)) := by
  unfold softplus; fun_prop

example {p : ENNReal} : Measurable fun q : WithLp p (Fin 3 → ℝ) × WithLp p (Fin 3 → ℝ) ↦
    f q.1 q.2 := by
  unfold f; fun_prop

-- This checks that `simp` computes the functions on Euclidean spaces entry by entry.
example (x y : E 3) (i : Fin 3) : f x y i = Real.exp (x i) * y i - x i / y i + -y i := by
  simp [f]

example (x : E 3) (i : Fin 3) : softplus (V := E) x i = Real.log (Real.exp (x i) + 1) := by
  simp [softplus]

example (x : E 3) : bump (V := E) x 0 = x 0 + 1 := by simp [bump]

example (x : E 3) (i : Fin 3) : sqrt x i = Real.sqrt (x i) := by simp

example (u v : Fin 3 → ℝ) : ofFn (V := E) 3 (u * v) = ofFn (V := E) 3 u * ofFn (V := E) 3 v := by
  simp

-- This checks that the instances of `Arith` agree with those of Mathlib.
example (n : ℕ) : Arith.toAdd (α := E n) = (inferInstance : Add (E n)) := by
  with_reducible_and_instances rfl

example (n : ℕ) : Arith.toSub (α := E n) = (inferInstance : Sub (E n)) := by
  with_reducible_and_instances rfl

example (n : ℕ) : Arith.toNeg (α := E n) = (inferInstance : Neg (E n)) := by
  with_reducible_and_instances rfl

example (n : ℕ) :
    Arith.toMeasurableSpace (α := E n) = (inferInstance : MeasurableSpace (E n)) := by
  with_reducible_and_instances rfl

-- This checks that the instances given by default in `VecArith` and `Vec` are those on `E n`.
example (n : ℕ) : VecArith.toArith (V := E) n = (inferInstance : Arith (E n)) := by
  with_reducible_and_instances rfl

example (n : ℕ) : Vec.toHasExp (V := E) n = (inferInstance : HasExp (E n)) := by
  with_reducible_and_instances rfl

-- This checks that the lemmas of Mathlib apply to the functions on Euclidean spaces.
example (x y : E 3) : shift (V := E) x - shift y = x - y := by simp [shift]

example (x : E 3) : ‖shift (V := E) x‖ ≤ ‖x‖ + ‖replicate (V := E) 3 1‖ := norm_add_le _ _

/-! ## Tensors -/

/-- The vector `[1, 2, 3]`. -/
private def v : TensorVec 3 := ofFn 3 fun i ↦ (i : ℕ).toFloat + 1

-- This checks that `replicate` gives a tensor of the right size.
#guard (replicate (V := TensorVec) 4 (0 : Float)).tensor.shape == TensorLib.Shape.mk [4]

#guard List.ofFn (get (replicate (V := TensorVec) 2 (0 : Float))) == [0, 0]

#guard List.ofFn (get v) == [1, 2, 3]

#guard List.ofFn (get (shift v)) == [2, 3, 4]

#guard List.ofFn (get (bump v)) == [2, 2, 3]

#guard sum v == 6

-- This checks that `f` runs on tensors, and agrees with `f` on each entry.
#guard List.ofFn (get (f v (shift v))) == List.ofFn fun i ↦ f (get v i) (get (shift v) i)

#guard List.ofFn (get (log v)) == List.ofFn fun i ↦ Float.log (get v i)

#guard List.ofFn (get (softplus v)) == List.ofFn fun i ↦ Float.log (Float.exp (get v i) + 1)

#guard List.ofFn (get (sqrt v)) == List.ofFn fun i ↦ Float.sqrt (get v i)

-- This checks that a vector is displayed as the list of its entries.
/-- info: [1.000000, 2.000000, 3.000000] -/
#guard_msgs in
#eval v

end Test.Vector
