/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Positivity
public meta import RandomDo.Tactic.RDoMeasurable
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.Polymorphic.Distributions.Measure.Distributions

/-!
# The `rdo_prob` tactic

`rdo_prob` proves a goal `IsProbabilityMeasure prog` for an `rdo` program in the `Measure` monad.
It runs the engine of `RandomDo.Tactic.Core` with the lemmas of
`RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass`, proves as `rdo_measurable` does that what
follows a draw is measurable, closes the draws by instance search, and hands back the goals it
cannot prove. For draws that require a valid probability, variance, rate or interval,
`rdo_prob` proves the condition on the parameters or hands it back.
What follows a draw `x ← μ` only needs to be a probability measure for almost every `x`, so a
condition on `x` is handed back as a goal `∀ᵐ x ∂μ, P x`.

`rdo_prob` does not prove that a `while` or `repeat` loop terminates. A loop proved to be a
probability measure by hand, as an instance, can be used in other programs.

The attribute `@[rdo_prob]` adds the instance `isProbabilityMeasure_prog` for a program `prog`.
-/

public meta section

open Lean Meta Elab Tactic MeasureTheory

namespace RDo.Tactic

/-- `rdo_prob` proves that an `rdo` program in the `Measure` monad is a probability measure, that
is, a goal `IsProbabilityMeasure prog`. It closes the draws by instance search, and hands back the
goals it cannot prove, such as a `while` or `repeat` loop that is not an instance, or the condition
on the parameter of a distribution that is a probability measure only under it. A condition on a
value `x` drawn from `μ` is handed back as a goal `∀ᵐ x ∂μ, P x`.

* `rdo_prob (fuel := n)` looks through up to `n` definitions heading each program, `8` by default.
* On a goal `∀ᶠ x in l, IsProbabilityMeasure (prog x)`, `rdo_prob` proves the property for a
  variable `x`, and hands back what it cannot prove under `∀ᶠ x in l`.

Example:

```
noncomputable def prog (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

example (c : ℝ) : IsProbabilityMeasure (prog c) := by
  rdo_prob
```
-/
syntax (name := rdoProb) "rdo_prob" optConfig : tactic

/-! ### The rules -/

/-- The rules of a property of measures, such as being a probability measure, that goes through a
bind by the tactic `bind`, through a `for` loop by the lemmas `forIn`, or `forIn'` when its body
reads the membership of the element, and through an `if` or a `match` by cases. The tactic `self`
proves the property of a smaller program, and `measurable` the measurability of what follows a
draw. -/
def massRules (self measurable bind : TSyntax `tactic) (forIn forIn' : List Name) :
    MetaM (List Rule) := do
  let split ← `(tactic| split)
  return [
    { appliesTo := Rule.headIs ``MeasurableSpaceBind.mBind, step := bind,
      goals := [self, measurable, self] },
    { appliesTo := fun n ↦ return n == ``ite || n == ``dite || (← isMatcher n), step := split,
      rest := self },
    { appliesTo := Rule.headIs ``Break.runK, step := ← `(tactic| (unfold Break.runK; split)),
      rest := self }] ++
    (← Rule.ofLemmas ``MeasurableSpaceForIn.mForIn forIn [measurable, self]) ++
    (← Rule.ofLemmas ``MeasurableSpaceForIn'.mForIn' forIn' [measurable, self])

/-- The spec of `rdo_prob`, whose calls to the `rdo` tactics take the options `cfg`. -/
def probSpec (cfg : TSyntax ``Parser.Term.optConfig) : MetaM Spec := do
  let probability ← `(tactic| first | assumption | (norm_num; done))
  return {
    name := "rdo_prob"
    program? := fun e ↦ do
      let_expr IsProbabilityMeasure _ _ μ := e | return none
      return some μ
    rules := (← massRules (← `(tactic| rdo_prob $cfg))
      (measurable := ← `(tactic| rdo_measurable $cfg))
      -- `@` hands back the instance on the measure drawn as a goal, rather than synthesizing it.
      (bind := ← `(tactic|
        refine @isProbabilityMeasure_bind _ _ _ _ _ ?_ _ (Measurable.aemeasurable ?_) ?_))
      (forIn := [``Measure.isProbabilityMeasure_mForIn_list,
        ``Measure.isProbabilityMeasure_mForIn_array,
        ``Measure.isProbabilityMeasure_mForIn_vector])
      (forIn' := [``Measure.isProbabilityMeasure_mForIn'_list,
        ``Measure.isProbabilityMeasure_mForIn'_array,
        ``Measure.isProbabilityMeasure_mForIn'_vector])) ++
      (← Rule.ofLemmas ``HasBernoulli.bernoulli
        [``HasBernoulli.isProbabilityMeasure] [probability]) ++
      (← Rule.ofLemmas ``HasBinomial.binomial
        [``HasBinomial.isProbabilityMeasure] [probability]) ++
      (← Rule.ofLemmas ``HasGeometric.geometric
        [``HasGeometric.isProbabilityMeasure] [probability]) ++
      (← Rule.ofLemmas ``HasPoisson.poisson
        [``HasPoisson.isProbabilityMeasure] [← `(tactic| positivity)]) ++
      (← Rule.ofLemmas ``HasGaussian.gaussian
        [``HasGaussian.isProbabilityMeasure] [← `(tactic| positivity)]) ++
      (← Rule.ofLemmas ``HasExponential.exponential
        [``HasExponential.isProbabilityMeasure] [← `(tactic| positivity)]) ++
      (← Rule.ofLemmas ``HasUniform.uniform
        [``HasUniform.isProbabilityMeasure, ``HasUniform.isProbabilityMeasure_of_countable]
        [← `(tactic| assumption), ← `(tactic| assumption)]) ++
      (← Rule.ofLemmas ``HasUniformInterval.uniformInterval
        [``HasUniformInterval.isProbabilityMeasure_uniformInterval_real,
          ``HasUniformInterval.isProbabilityMeasure_uniformInterval_of_countable]
        [← `(tactic| first | assumption | (norm_num; done) | omega)])
    leaf := ← `(tactic| infer_instance) }

elab_rules : tactic
  | `(tactic| rdo_prob $cfg:optConfig) => do evalRDo (← probSpec cfg) (← elabRDoConfig cfg)

/-! ### The `@[rdo_prob]` attribute -/

/-- Prove with `rdo_prob` that the program `declName` is a probability measure, for all values of
its arguments. -/
def proveIsProbabilityMeasure (declName : Name) : MetaM Expr :=
  withProgram "rdo_prob" declName fun args prog ↦ do
    let goal ← mkAppM ``IsProbabilityMeasure #[prog]
    mkLambdaFVars args (← proveWith goal (← `(tactic| rdo_prob)))

/-- `@[rdo_prob]` on a program `prog` valued in `Measure` proves, with `rdo_prob`, that `prog` is a
probability measure for all values of its arguments. It adds this lemma as the instance
`isProbabilityMeasure_prog`, so that `rdo_prob` closes the programs calling `prog`:
```
@[rdo_prob]
noncomputable def centred (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x

example (c : ℝ) : IsProbabilityMeasure (centred c) := inferInstance
```
-/
syntax (name := rdoProbAttr) "rdo_prob" : attr

initialize registerBuiltinAttribute {
  name := `rdoProbAttr
  descr := "prove that this `rdo` program is a probability measure, and register the lemma as an \
    instance"
  applicationTime := .afterCompilation
  add := fun src ref kind ↦ match ref with
    | `(attr| rdo_prob) => addProgramLemma "rdo_prob" "isProbabilityMeasure_"
      proveIsProbabilityMeasure (addInstance · .global (eval_prio default)) src ref ⟨mkNullNode⟩
      kind
    | _ => throwUnsupportedSyntax
}

end RDo.Tactic

end
