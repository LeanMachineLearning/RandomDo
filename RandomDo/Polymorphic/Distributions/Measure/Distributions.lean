/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.Measure.Bernoulli
public import RandomDo.Polymorphic.Distributions.Measure.Beta
public import RandomDo.Polymorphic.Distributions.Measure.Binomial
public import RandomDo.Polymorphic.Distributions.Measure.Cauchy
public import RandomDo.Polymorphic.Distributions.Measure.Exponential
public import RandomDo.Polymorphic.Distributions.Measure.Gamma
public import RandomDo.Polymorphic.Distributions.Measure.Gaussian
public import RandomDo.Polymorphic.Distributions.Measure.Geometric
public import RandomDo.Polymorphic.Distributions.Measure.Pareto
public import RandomDo.Polymorphic.Distributions.Measure.Poisson
public import RandomDo.Polymorphic.Distributions.Measure.UniformInterval

/-!
# Distribution instances on `Measure`

This file gathers the distribution instances for `Measure`, one per file of this folder, and gives
the instance of `HasDistributions` on `Measure`, with parameters in `ℝ`. For valid parameters the
distributions are defined to be their Mathlib counterparts. For invalid parameters they are defined
to be the zero measure.
-/

@[expose] public section

open MeasureTheory

noncomputable instance : HasDistributions Measure ℝ where
