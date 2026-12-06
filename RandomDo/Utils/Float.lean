/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

/-!
# Natural numbers as floats

This file provides the `NatCast Float` instance, through `Nat.toFloat`, that core lacks.
-/

@[expose] public section

/-- A natural number as a `Float`, which core does not provide as a `NatCast` instance. -/
instance instNatCastFloat : NatCast Float := ⟨Nat.toFloat⟩
