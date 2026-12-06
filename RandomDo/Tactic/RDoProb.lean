/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import RandomDo.Tactic.RDoMeasurable
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass

/-!
# The `rdo_prob` tactic

`rdo_prob` proves a goal `IsProbabilityMeasure prog` for an `rdo` program in the `Measure` monad.
It goes through the constructs of the program with the lemmas of
`RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass`, proves with `rdo_measurable` that what
follows a draw is measurable, and closes the draws by instance search.

`rdo_prob` does not prove that a `while` or `repeat` loop terminates. A loop proved to be a
probability measure by hand, as an instance, can be used in other programs.

The attribute `@[rdo_prob]` adds the instance `isProbabilityMeasure_prog` for a program `prog`.
-/

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic MeasureTheory

namespace RDo.Tactic

/-! ### `rdo_prob_step` -/

/-- One step of `rdo_prob`, on the construct heading the program. More constructs can be added
with `macro_rules`. -/
syntax (name := rdoProbStep) "rdo_prob_step" : tactic

/-- `rdo_prob` proves that an `rdo` program in the `Measure` monad is a probability measure, that
is, a goal `IsProbabilityMeasure prog`. It closes the draws by instance search, and asks the
`while` and `repeat` loops to be instances.

* `rdo_prob (fuel := n)` looks through up to `n` definitions heading the program, `8` by default.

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

macro_rules
  | `(tactic| rdo_prob_step) => `(tactic| first
    | infer_instance
    | ((first
        | refine Measure.isProbabilityMeasure_mForIn_list ?_ ?_
        | refine Measure.isProbabilityMeasure_mForIn_array ?_ ?_
        | refine Measure.isProbabilityMeasure_mForIn_vector ?_ ?_) <;>
        [(intros; rdo_measurable); rdo_prob])
    | (refine Measure.isProbabilityMeasure_mBind (hμ := ?_) (Measurable.aemeasurable ?_) ?_ <;>
        [rdo_prob; rdo_measurable; rdo_prob])
    | (split <;> rdo_prob)
    | fail "`rdo_prob` cannot prove that this program is a probability measure")

/-! ### `rdo_prob` -/

elab_rules : tactic
  | `(tactic| rdo_prob $cfg:optConfig) => do
    evalRDoSteps (← `(tactic| rdo_prob_step)) (← elabRDoConfig cfg).fuel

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
