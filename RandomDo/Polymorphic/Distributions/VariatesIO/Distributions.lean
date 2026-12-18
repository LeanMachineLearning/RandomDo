/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.Polymorphic.Distributions.VariatesIO.Bernoulli
public import RandomDo.Polymorphic.Distributions.VariatesIO.Beta
public import RandomDo.Polymorphic.Distributions.VariatesIO.Binomial
public import RandomDo.Polymorphic.Distributions.VariatesIO.Cauchy
public import RandomDo.Polymorphic.Distributions.VariatesIO.Exponential
public import RandomDo.Polymorphic.Distributions.VariatesIO.Gamma
public import RandomDo.Polymorphic.Distributions.VariatesIO.Gaussian
public import RandomDo.Polymorphic.Distributions.VariatesIO.Geometric
public import RandomDo.Polymorphic.Distributions.VariatesIO.Pareto
public import RandomDo.Polymorphic.Distributions.VariatesIO.Poisson
public import RandomDo.Polymorphic.Distributions.VariatesIO.UniformInterval

/-!
# Distribution instances on `VariatesIO`

This file gathers the distribution instances for `VariatesIO`, one per file of this folder, and
gives the instance of `HasDistributions` on `VariatesIO`, with parameters in `Float`. For valid
parameters they sample with Variates. For invalid parameters they throw an error.
-/

@[expose] public section

instance : HasDistributions VariatesIO Float where
