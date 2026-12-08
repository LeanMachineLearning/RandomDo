/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Measurable operations on `WithLp`

The addition, the subtraction and the negation of `WithLp p X` are measurable when those of `X`
are, for any `p`. Mathlib only gets them through `BorelSpace`, for `1 ≤ p` and a countable index.
-/

@[expose] public section

open scoped ENNReal

namespace WithLp

variable {p : ℝ≥0∞} {X : Type*} [AddCommGroup X] [MeasurableSpace X]

instance instMeasurableAdd₂ [MeasurableAdd₂ X] : MeasurableAdd₂ (WithLp p X) where
  measurable_add := by
    change Measurable fun q : WithLp p X × WithLp p X ↦ toLp p (ofLp q.1 + ofLp q.2)
    fun_prop

instance instMeasurableSub₂ [MeasurableSub₂ X] : MeasurableSub₂ (WithLp p X) where
  measurable_sub := by
    change Measurable fun q : WithLp p X × WithLp p X ↦ toLp p (ofLp q.1 - ofLp q.2)
    fun_prop

instance instMeasurableNeg [MeasurableNeg X] : MeasurableNeg (WithLp p X) where
  measurable_neg := by
    change Measurable fun x : WithLp p X ↦ toLp p (-ofLp x)
    fun_prop

end WithLp
