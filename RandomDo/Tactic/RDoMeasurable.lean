/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public meta import Mathlib.Tactic.FunProp
public meta import Mathlib.Tactic.Measurability
public meta import Mathlib.Util.AddRelatedDecl
public meta import RandomDo.Tactic.RDoSubprob.Basic
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Measurable

/-!
# The `rdo_measurable` tactic

This file defines `rdo_measurable`, which proves `Measurable prog` for an `rdo` program with
`fun_prop`. Its discharger proves the finiteness of the draws with `rdo_subprob`, and splits the
`match`. The attribute `@[rdo_measurable]` adds the lemma `measurable_prog` for a program `prog`.
-/

@[expose] public section

namespace RDo

/-- `Measurable f`, under a name that `fun_prop` does not know, so that it hands the measurability
of a `match`, which it cannot split, to the discharger of `rdo_measurable`. -/
@[irreducible] def MeasurableByCases {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) : Prop := Measurable f

@[fun_prop]
theorem measurable_of_byCases {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    (h : MeasurableByCases f) : Measurable f := by
  unfold MeasurableByCases at h
  exact h

end RDo

end

public meta section

open Lean Meta Elab Tactic Mathlib.Tactic MeasureTheory

namespace RDo.Tactic

/-- Take apart a goal `Measurable fun a ↦ match d a, … with …`, where the value `d a` matched on
depends on `a`, by `measurable_bind_of_countable`. Return the goals that the function is measurable
for each value `i` matched on, `∀ i, Measurable fun a ↦ match i, … with …`, and that `d` is
measurable. Fail if no value matched on depends on `a`, or if its type is not countable with
measurable singletons. -/
def abstractMatch (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let_expr Measurable _ _ _ _ f := target.cleanupAnnotations | throwError "not a `Measurable` goal"
  let .lam n type body bi := f.consumeMData | throwError "not a function"
  let (hFType, hdType) ← withLocalDecl n bi type fun a ↦ do
    let body := (body.instantiate1 a).headBeta
    let some app ← matchMatcherApp? body | throwError "not a `match`"
    let some d := app.discrs.find? (·.containsFVar a.fvarId!) |
      throwError "no value matched on depends on the argument"
    withLocalDeclD `i (← inferType d) fun i ↦ do
      let F ← mkLambdaFVars #[a] ((← kabstract body d).instantiate1 i)
      unless ← isTypeCorrect F do throwError "the value matched on cannot be abstracted"
      return (← mkForallFVars #[i] (← mkAppM ``Measurable #[F]),
        ← mkAppM ``Measurable #[← mkLambdaFVars #[a] d])
  let hF ← mkFreshExprSyntheticOpaqueMVar hFType
  let hd ← mkFreshExprSyntheticOpaqueMVar hdType
  let proof ← mkAppM ``measurable_bind_of_countable #[hF, hd]
  unless ← isDefEq (← inferType proof) target do
    throwError "`measurable_bind_of_countable` does not give the goal"
  g.assign proof
  return [hF.mvarId!, hd.mvarId!]

/-- Take apart a goal `Measurable fun a ↦ match d a, … with …` with `abstractMatch`. -/
elab (name := rdoMeasurableMatch) "rdo_measurable_match" : tactic =>
  liftMetaTactic abstractMatch

macro_rules
  | `(tactic| rdo_measurable) => `(tactic| rdo_measurable [])
  | `(tactic| rdo_measurable [$ids,*]) => do
    let defs ← ids.getElems.mapM fun h ↦ `(Parser.Tactic.simpLemma| $h:term)
    /- A `match` reading a value that varies is split once this value is fixed: either the
    countable component of a pair that the value is computed from, or the value itself, when it has
    a countable type. `dsimp +instances only` reduces the projections of the pair also in the
    `Decidable` instance of an `if`, which `split` does not check. -/
    let byCases ← `(tactic| (unfold MeasurableByCases; first
      | (split <;> rdo_measurable [$ids,*])
      | (refine measurable_from_prod_countable_right fun _ ↦ ?_; try dsimp +instances only
         rdo_measurable [$ids,*])
      | (refine measurable_from_prod_countable_left fun _ ↦ ?_; try dsimp +instances only
         rdo_measurable [$ids,*])
      | (rdo_measurable_match <;> rdo_measurable [$ids,*])))
    let disch ← `(tactic| first
      | assumption
      | $byCases:tactic
      | apply Measurable.setOf; fun_prop
      | intros; refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_; rdo_subprob [$ids,*]; done
      | measurability)
    -- A countable component of the parameter is fixed first, for the `match` reading it. `vcgen`
    -- wraps the continuations in `binderNameHint`, which `fun_prop` does not know.
    `(tactic| first
      | exact measurable_of_countable _
      | (refine measurable_from_prod_countable_right fun _ ↦ ?_
         try dsimp +instances only [$defs,*]
         rdo_measurable [$ids,*])
      | (refine measurable_from_prod_countable_left fun _ ↦ ?_
         try dsimp +instances only [$defs,*]
         rdo_measurable [$ids,*])
      | fun_prop (disch := $disch:tactic) [binderNameHint, $ids,*])

/-! ### The `@[rdo_measurable]` attribute -/

/-- Prove with `rdo_measurable` that the program `declName` is measurable in its last argument,
for all values of the arguments before it. The tactic runs without turning errors into `sorry`, so
that the attribute fails rather than adding a lemma proved with `sorry`. -/
def proveMeasurable (declName : Name) : MetaM Expr := withoutExporting do
  let info ← getConstInfo declName
  forallTelescope info.type fun args body ↦ do
    unless body.isAppOfArity ``Measure 2 do
      throwError "`@[rdo_measurable]` applies to a program valued in `Measure`, but \
        `{.ofConstName declName}` is valued in{indentExpr body}"
    let prog := mkAppN (mkConst declName (info.levelParams.map .param)) args
    let some last := args.back? |
      throwError "`@[rdo_measurable]` needs a program with a parameter, but \
        `{.ofConstName declName}` has none"
    unless (← last.fvarId!.getDecl).binderInfo.isExplicit do
      throwError "`@[rdo_measurable]` reads the last argument of `{.ofConstName declName}` as \
        its parameter, so this argument must be explicit"
    let goal ← mkAppM ``Measurable #[(← mkLambdaFVars #[last] prog).eta]
    let g ← mkFreshExprSyntheticOpaqueMVar goal
    let tac ← `(tactic| rdo_measurable [$(mkIdent declName)])
    _ ← Term.TermElabM.run' <| Term.withoutErrToSorry <| Tactic.run g.mvarId! (evalTactic tac)
    let proof ← instantiateMVars g
    if proof.hasSyntheticSorry then throwAbortCommand
    -- The lemma is about `prog`, rather than about the definitions that `fun_prop` unfolded.
    mkLambdaFVars args.pop (← mkExpectedTypeHint proof goal)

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
    | `(attr| rdo_measurable $optAttr) => MetaM.run' do
      unless kind == AttributeKind.global do
        throwError "`@[rdo_measurable]` must be global"
      let tgt := src.appendBefore "measurable_"
      addRelatedDecl src tgt ref optAttr fun _ levels ↦ return (← proveMeasurable src, levels)
      Mathlib.Meta.FunProp.addTheorem tgt
    | _ => throwUnsupportedSyntax
}

end RDo.Tactic

end
