/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.FunProp
public meta import Mathlib.Tactic.Measurability
public meta import Mathlib.Util.AddRelatedDecl
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Mass
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable

/-!
# The `rdo_subprob` and `rdo_measurable` tactics

`rdo_subprob` proves a goal `prog Set.univ ≤ 1` for an `rdo` program in the `Measure` monad.
`rdo_measurable` proves a goal `Measurable prog`. It runs `fun_prop` with the lemmas of
`RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable`. Both tactics look through the
definitions heading the program.

The two tactics call each other: `rdo_measurable` needs the finiteness of the measures a program
binds, and `rdo_subprob` the measurability of what follows a draw.

The attribute `@[rdo_measurable]` adds the lemma `measurable_prog` for a program `prog`, and
registers it with `fun_prop`.

The functions that look through definitions and add the lemma of an attribute are shared with
`rdo_prob`.
-/

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic MeasureTheory

namespace RDo.Tactic

/-! ### Looking through the definitions heading a program -/

/-- Look through the definition heading the program of a goal: the body of `f` in a goal
`Measurable f`, as in `Measurable prog` or `Measurable fun c ↦ prog (c + 1)`, and the measure `μ`
in a goal `μ s ≤ 1` or `IsProbabilityMeasure μ`. Projections such as `mBind`, and the constructs
that the tactics handle themselves, such as `if` and `match`, are left alone: the tactic then
reports why it failed on them. -/
def unfoldProgram? (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let prog ← match_expr target with
    | Measurable _ _ _ _ f => pure f
    | LE.le _ _ lhs _ => match_expr lhs with
      | DFunLike.coe F _ _ _ μ _ => if F.isAppOf ``Measure then pure μ else return none
      | _ => return none
    | IsProbabilityMeasure _ _ μ => pure μ
    | _ => return none
  let some n ← lambdaTelescope prog fun _ body ↦ do
      let .const n _ := body.getAppFn | return none
      if ← isProjectionFn n then return none
      if n == ``ite || n == ``dite || n == ``_root_.cond || (← isMatcher n) then return none
      return if (← getConstInfo n).hasValue then some n else none
    | return none
  let target' ← deltaExpand target (· == n)
  if target' == target then return none
  return some (← g.replaceTargetDefEq target')

/-- Run `tac`. If it fails, look through the definition heading the program and try again, at most
`fuel` times. -/
def retryWithUnfolding (tac : TacticM Unit) : Nat → TacticM Unit
  | 0 => tac
  | fuel + 1 => do
    try tac
    catch e =>
      let some g ← unfoldProgram? (← getMainGoal) | throw e
      replaceMainGoal [g]
      retryWithUnfolding tac fuel

/-- The options of `rdo_subprob`, `rdo_measurable` and `rdo_prob`. -/
structure RDoConfig where
  /-- The number of definitions heading the program that the tactic looks through. -/
  fuel : Nat := 8

/-- Elaborate the options of `rdo_subprob`, `rdo_measurable` and `rdo_prob`. -/
declare_config_elab elabRDoConfig RDoConfig

/-- Prove a goal about a program one construct at a time with `step`, looking through up to `fuel`
definitions heading the program. This is `rdo_subprob` and `rdo_prob`. -/
def evalRDoSteps (step : TSyntax `tactic) (fuel : Nat) : TacticM Unit := do
  evalTactic (← `(tactic| intros))
  retryWithUnfolding (evalTactic (← `(tactic| ((try dsimp only); $step)))) fuel

/-! ### Syntax

The tactics call each other, so their syntax comes before their rules.
-/

/-- One step of `rdo_subprob`, on the construct heading the program. More constructs can be added
with `macro_rules`. -/
syntax (name := rdoSubprobStep) "rdo_subprob_step" : tactic

/-- `rdo_subprob` proves that an `rdo` program in the `Measure` monad has mass at most `1`, that
is, a goal `prog Set.univ ≤ 1`, without asking its loops to terminate. It closes the draws with
`prob_le_one` or with a hypothesis.

* `rdo_subprob (fuel := n)` looks through up to `n` definitions heading the program, `8` by
  default. -/
syntax (name := rdoSubprob) "rdo_subprob" optConfig : tactic

/-- `rdo_measurable_disch` proves the side goals of `rdo_measurable`: such as the measurability of
the set where the condition of an `if` holds, or the finiteness of the measures that a program
binds. More ways to prove them can be added with `macro_rules`. -/
syntax (name := rdoMeasurableDisch) "rdo_measurable_disch" : tactic

/-- `rdo_measurable` proves that an `rdo` program in the `Measure` monad depends measurably on its
parameter, that is, a goal `Measurable prog`.

It runs `fun_prop`, with `rdo_measurable_disch` for the side goals, and looks through the
definitions heading the program when `fun_prop` does not know it.

* `rdo_measurable [f, g]` also unfolds the definitions `f` and `g` wherever they appear, as
  `fun_prop [f, g]` does.
* `rdo_measurable (fuel := n)` looks through up to `n` definitions heading the program, `8` by
  default.

Example:

```
noncomputable def prog (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

example : Measurable prog := by
  rdo_measurable
```
-/
syntax (name := rdoMeasurable) "rdo_measurable" optConfig (" [" ident,* "]")? : tactic

/-! ### `rdo_subprob_step` -/

macro_rules
  | `(tactic| rdo_subprob_step) => `(tactic| first
    | exact prob_le_one
    | solve_by_elim only [*]
    | ((first
        | refine Measure.mForIn_list_apply_univ_le_one ?_ ?_
        | refine Measure.mForIn_array_apply_univ_le_one ?_ ?_
        | refine Measure.mForIn_vector_apply_univ_le_one ?_ ?_) <;>
        [(intros; rdo_measurable); rdo_subprob])
    | (refine Measure.mForIn_loop_apply_univ_le_one ?_ ?_ <;> [rdo_measurable; rdo_subprob])
    | (refine Measure.mBind_apply_univ_le_one ?_ (Measurable.aemeasurable ?_) ?_ <;>
        [rdo_subprob; rdo_measurable; rdo_subprob])
    | (split <;> rdo_subprob)
    | fail "`rdo_subprob` cannot prove that this program has mass at most `1`")

/-! ### `rdo_subprob` -/

elab_rules : tactic
  | `(tactic| rdo_subprob $cfg:optConfig) => do
    evalRDoSteps (← `(tactic| rdo_subprob_step)) (← elabRDoConfig cfg).fuel

/-! ### `rdo_measurable_disch` -/

macro_rules
  | `(tactic| rdo_measurable_disch) => `(tactic| first
    | (apply Measurable.setOf; fun_prop)
    | (intros; (try dsimp only); first
      | exact measure_ne_top _ _
      | (refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_; rdo_subprob))
    | measurability)

/-! ### `rdo_measurable` -/

elab_rules : tactic
  | `(tactic| rdo_measurable $cfg:optConfig $[[$ids?,*]]?) => do
    let cfg ← elabRDoConfig cfg
    let ids := ids?.map (·.getElems) |>.getD #[]
    let tac ← `(tactic| fun_prop (disch := rdo_measurable_disch) [$ids,*])
    retryWithUnfolding (evalTactic tac) cfg.fuel

/-! ### Adding the lemma of an attribute on a program -/

/-- Run `k` on the arguments of the program `declName` and on `declName` applied to them, after
checking that it is valued in `Measure`. The error names the attribute `attr`. -/
def withProgram {α : Type} (attr : String) (declName : Name) (k : Array Expr → Expr → MetaM α) :
    MetaM α := do
  let info ← getConstInfo declName
  forallTelescope info.type fun args body ↦ do
    unless body.isAppOfArity ``MeasureTheory.Measure 2 do
      throwError "`@[{attr}]` applies to a program valued in `Measure`, but \
        `{.ofConstName declName}` is valued in{indentExpr body}"
    k args (mkAppN (mkConst declName (info.levelParams.map .param)) args)

/-- Prove `goal` with the tactic `tac`. Fail, rather than give a proof with `sorry`, when `tac`
fails. -/
def proveWith (goal : Expr) (tac : TSyntax `tactic) : MetaM Expr := do
  let proof ← Term.TermElabM.run' <| Term.withoutErrToSorry do
    instantiateMVars (← Term.elabTermAndSynthesize (← `(by $tac:tactic)) goal)
  if proof.hasSyntheticSorry then throwAbortCommand
  return proof

/-- Add the lemma `pref ++ src` about the program `src`, proved by `prove`, and register it with
`register`. This is the attribute `@[attr]`. -/
def addProgramLemma (attr pref : String) (prove : Name → MetaM Expr)
    (register : Name → MetaM Unit) (src : Name) (ref : Syntax) (optAttr : TSyntax ``optAttrArg)
    (kind : AttributeKind) : AttrM Unit := MetaM.run' do
  unless kind == AttributeKind.global do
    throwError "`{attr}` must be a global attribute"
  let tgt := src.appendBefore pref
  addRelatedDecl src tgt ref optAttr fun _ levels ↦ return (← prove src, levels)
  register tgt

/-! ### The `@[rdo_measurable]` attribute -/

/-- Prove with `rdo_measurable` that the program `declName` is measurable in its last argument,
for all values of the arguments before it. -/
def proveMeasurable (declName : Name) : MetaM Expr :=
  withProgram "rdo_measurable" declName fun args prog ↦ do
    let some last := args.back? |
      throwError "`@[rdo_measurable]` needs a program with a parameter, but \
        `{.ofConstName declName}` has none"
    unless (← last.fvarId!.getDecl).binderInfo.isExplicit do
      throwError "`@[rdo_measurable]` reads the last argument of `{.ofConstName declName}` as \
        its parameter, so this argument must be explicit"
    let goal ← mkAppM ``Measurable #[(← mkLambdaFVars #[last] prog).eta]
    mkLambdaFVars args.pop (← proveWith goal (← `(tactic| rdo_measurable)))

/-- `@[rdo_measurable]` on a program `prog` valued in `Measure` proves, with `rdo_measurable`, that
`prog` is measurable in its last argument, which must be explicit. It adds this lemma as
`measurable_prog` and registers it with `fun_prop`, so that the programs calling `prog` can use it:
```
@[rdo_measurable]
noncomputable def centred (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x

example : Measurable centred := measurable_centred
```
`@[rdo_measurable (attr := simp)]` also applies `simp` to `prog` and to `measurable_prog`.
-/
syntax (name := rdoMeasurableAttr) "rdo_measurable" optAttrArg : attr

initialize registerBuiltinAttribute {
  name := `rdoMeasurableAttr
  descr := "prove that this `rdo` program is measurable in its parameter, and register the lemma \
    with `fun_prop`"
  applicationTime := .afterCompilation
  add := fun src ref kind ↦ match ref with
    | `(attr| rdo_measurable $optAttr) => addProgramLemma "rdo_measurable" "measurable_"
      proveMeasurable (Mathlib.Meta.FunProp.addTheorem ·) src ref optAttr kind
    | _ => throwUnsupportedSyntax
}

end RDo.Tactic

end
