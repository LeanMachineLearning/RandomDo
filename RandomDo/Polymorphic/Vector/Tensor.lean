/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Scalar.Float
public import RandomDo.Polymorphic.Vector.Defs
public import TensorLib.Ufunc

/-!
# Tensors as vectors

This file defines `TensorVec n`, a vector of `n` floats stored in a tensor of TensorLib, and makes
`TensorVec` an instance of `VecArith` and `Vec`, with the operations of TensorLib.

## Implementation notes

The tensor is of type `float64` and of shape `[n]`, which is not proved. A failure of TensorLib,
for instance on tensors of different shapes, panics.
-/

@[expose] public section

open TensorLib

/-- A vector of `n` floats, stored in a tensor of TensorLib. -/
structure TensorVec (n : ℕ) where
  /-- The tensor holding the entries, of type `float64` and of shape `[n]`. -/
  tensor : Tensor

namespace TensorVec

variable {n : ℕ}

/-- The vector of size `n` whose `i`-th entry is `f i`. -/
def ofFn (n : ℕ) (f : Fin n → Float) : TensorVec n where
  tensor.dtype := .float64
  tensor.shape := Shape.mk [n]
  tensor.data := (List.ofFn f).foldl (fun data a ↦ data ++ toLEByteArray a) .empty

/-- The `i`-th entry of the vector `x`. -/
def get (x : TensorVec n) (i : Fin n) : Float :=
  Float.ofLEByteArray! (x.tensor.getDimIndex! [i])

/-- The vector `x` with its `i`-th entry replaced by `a`. -/
def set (x : TensorVec n) (i : Fin n) (a : Float) : TensorVec n :=
  ⟨get! (x.tensor.setDimIndex [i] (toLEByteArray a))⟩

/-- A vector is displayed as the list of its entries. -/
instance : Repr (TensorVec n) := ⟨fun x _ ↦ repr (List.ofFn x.get)⟩

instance : MeasurableSpace (TensorVec n) := ⊤

/-- TensorLib has no negation, so `-x` is `-1 * x`, which is exact on floats. -/
instance : Arith (TensorVec n) where
  add x y := ⟨Tensor.Ufunc.add! x.tensor y.tensor⟩
  sub x y := ⟨Tensor.Ufunc.sub! x.tensor y.tensor⟩
  mul x y := ⟨Tensor.Ufunc.mul! x.tensor y.tensor⟩
  div x y := ⟨Tensor.Ufunc.div! x.tensor y.tensor⟩
  neg x := ⟨Tensor.Ufunc.mul! (Tensor.arrayScalarFloat64! (-1)) x.tensor⟩

instance : VecArith TensorVec Float where
  ofFn := ofFn
  get := get
  set := set

instance : HasExp (TensorVec n) := ⟨fun x ↦ ⟨get! (Tensor.Ufunc.exp x.tensor)⟩⟩

instance : HasLog (TensorVec n) := ⟨fun x ↦ ⟨get! (Tensor.Ufunc.log x.tensor)⟩⟩

/-- TensorLib has no `Ufunc.sqrt`, so `Dtype.sqrt` is applied to each entry. -/
instance : HasSqrt (TensorVec n) :=
  ⟨fun x ↦ ⟨get! (Tensor.Ufunc.unop x.tensor Dtype.float64.sqrt)⟩⟩

instance : HasDot TensorVec Float where
  dot a b := Float.ofLEByteArray! (get! <| Tensor.Ufunc.dot a.tensor b.tensor).data

instance : Vec TensorVec Float where

end TensorVec
