/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré, David Ledvinka
-/
module

public meta import Lean.Elab.Tactic.Config
public meta import Lean.Meta.Tactic.Delta
public meta import Lean.Meta.Tactic.Replace

/-!
# The engine of the `rdo` tactics

The `rdo` tactics prove a property of a program by walking through it, with the engine of this file.
A tactic describes its property by a `Spec`: how to read the program off a goal, and a list of
rules. A rule says, for a construct of `rdo` such as a bind, a loop or a `match`, which step
takes apart a program headed by this construct, and which step to run on each goal it leaves. A
step is a tactic, such as `refine` with a lemma or `split`, or a function taking the goal apart in
`MetaM`, for what a tactic cannot do. The step a rule runs on the goal about a smaller program is
the `rdo` tactic itself, so that the engine walks through the whole program.

On a goal asking for the property of a program, the engine
* closes it with a hypothesis, if one matches;
* applies the rules of the construct heading the program, and runs their steps on the goals the
  first step leaves;
* otherwise, proves it with the leaf step of the spec;
* otherwise, looks through the definitions heading the program, until a rule applies or a leaf is
  proved;
* otherwise, hands it back.

A goal on which a step fails is handed back unchanged. Set `trace.Tactic.rdo` to see the rules
the engine applies.
-/

public meta section

open Lean Meta Elab Tactic

namespace RDo.Tactic

initialize registerTraceClass `Tactic.rdo

/-- The options of the `rdo` tactics. -/
structure RDoConfig where
  /-- The number of definitions heading a program that the tactic looks through. -/
  fuel : Nat := 8

/-- Elaborate the options of the `rdo` tactics. -/
declare_config_elab elabRDoConfig RDoConfig

/-- A step of the engine on a goal. It returns the goals it leaves, and fails when it does not
apply. -/
inductive Step where
  /-- The step running the tactic `tac`. -/
  | tactic (tac : TSyntax `tactic)
  /-- The step running `f`, which takes the goal apart in `MetaM`: it assigns the goal and returns
  the goals it leaves. -/
  | metaM (f : MVarId → MetaM (List MVarId))

instance : Coe (TSyntax `tactic) Step :=
  ⟨.tactic⟩

instance : Coe (MVarId → MetaM (List MVarId)) Step :=
  ⟨.metaM⟩

/-- Run the step `s` on the goal `g`, a tactic without error recovery. Return the goals it leaves,
or `none`, with the state restored, if it fails or logs an error, as `done` does before aborting. -/
def Step.run? (s : Step) (g : MVarId) : TacticM (Option (List MVarId)) := do
  let saved ← saveState
  let log ← Core.getMessageLog
  Core.resetMessageLog
  try
    let gs ← match s with
      | .tactic tac => Lean.Elab.Tactic.run g (withoutRecover (evalTactic tac))
      | .metaM f => do
        let gs ← f g
        unless ← g.isAssigned do throwError "the step did not assign the goal"
        pure gs
    unless (← Core.getMessageLog).hasErrors do
      Core.setMessageLog (log ++ (← Core.getMessageLog))
      return some gs
  catch _ =>
    pure ()
  saved.restore
  return none

/-- How a property of programs goes through a construct of `rdo`. -/
structure Rule where
  /-- Whether this rule applies to the programs headed by a constant. -/
  appliesTo : Name → MetaM Bool
  /-- The step taking the program apart, such as `refine lemma ?_ ?_` or `split`. -/
  step : Step
  /-- The steps to run on the goals that `step` leaves, in order. -/
  goals : List Step := []
  /-- The step to run on the goals after those of `goals`, such as the branches of a `match` that
  `split` leaves. Without it, these goals are handed back. -/
  rest : Option Step := none

/-- Whether a constant is `c`, for the rules of the programs headed by `c`. -/
def Rule.headIs (c : Name) : Name → MetaM Bool :=
  (return · == c)

/-- The rules applying the lemmas `lemmas` to the programs headed by `head`, each by
`refine lemma ?_ … ?_`, with one `?_` for each step of `goals`. -/
def Rule.ofLemmas (head : Name) (lemmas : List Name) (goals : List Step) : MetaM (List Rule) := do
  let holes ← goals.toArray.mapM fun _ ↦ `(?_)
  lemmas.mapM fun n ↦ do
    return { appliesTo := Rule.headIs head, goals,
             step := ← `(tactic| refine $(Syntax.mkApp (mkCIdent n) holes)) }

/-- A property of programs, as the engine proves it. -/
structure Spec where
  /-- The name of the tactic, for its error message. -/
  name : String
  /-- The program that a goal asking for the property is about, such as `f` in `Measurable f`. -/
  program? : Expr → MetaM (Option Expr)
  /-- The rules of the constructs of `rdo`, tried in order. -/
  rules : List Rule
  /-- The step proving the property of a program to which no rule applies. -/
  leaf : Step

/-- The constant heading the program `prog`, or heading its body when `prog` is a function. -/
def headOf? (prog : Expr) : MetaM (Option Name) :=
  lambdaTelescope prog fun _ body ↦ return body.headBeta.getAppFn.constName?

/-- The program of the goal `g`, when `g` asks for the property of `spec`. -/
def Spec.programOf? (spec : Spec) (g : MVarId) : MetaM (Option Expr) := g.withContext do
  spec.program? (← instantiateMVars (← g.getType)).cleanupAnnotations

/-- The constant heading the program of the goal `g`, when `g` asks for the property of `spec`. -/
def Spec.headOf? (spec : Spec) (g : MVarId) : MetaM (Option Name) := g.withContext do
  let some prog ← spec.programOf? g | return none
  RDo.Tactic.headOf? prog

/-- Whether `spec` has a rule for the construct heading the program of the goal `g`. -/
def Spec.hasRule (spec : Spec) (g : MVarId) : MetaM Bool := do
  let some n ← spec.headOf? g | return false
  spec.rules.anyM (·.appliesTo n)

/-- Reduce the target of the goal `g` with `dsimp only`, which removes the `let`s and the β-redexes
that the elaboration of `rdo` leaves. Return `none` if this proves `g`, as `Lean.Meta.dsimpGoal`
does. -/
def dsimpOnly (g : MVarId) : TacticM (Option MVarId) := do
  match ← Step.run? (← `(tactic| dsimp only)) g with
  | some [] => return none
  | some [g'] => return some g'
  | _ => return some g

/-- Look through the definition heading the program of the goal `g`. The constructs that `spec`
has rules for are not looked through. -/
def Spec.unfold? (spec : Spec) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some n ← spec.headOf? g | return none
  if (← spec.rules.anyM (·.appliesTo n)) || (← isProjectionFn n) ||
      !(← getConstInfo n).hasValue then
    return none
  let target ← instantiateMVars (← g.getType)
  let target' ← deltaExpand target (· == n)
  if target' == target then return none
  return some (← g.replaceTargetDefEq target')

/-- Prove the goal `g` with a rule of `spec`, or as a leaf. Return the goals handed back, or `none`
if neither applies. -/
def Spec.applyRules? (spec : Spec) (g : MVarId) : TacticM (Option (List MVarId)) := do
  if let some n ← spec.headOf? g then
    for rule in spec.rules do
      unless ← rule.appliesTo n do continue
      let some gs ← rule.step.run? g | continue
      trace[Tactic.rdo] "{n}:{indentExpr (← g.getType)}"
      let mut handed : Array MVarId := #[]
      for g' in gs, i in [:gs.length] do
        match rule.goals[i]? <|> rule.rest with
        | some s => handed := handed ++ ((← s.run? g').getD [g'])
        | none => handed := handed.push g'
      return some handed.toList
  spec.leaf.run? g

/-- Look through the definitions heading the program of the goal `g`, at most `fuel` of them,
until a rule of `spec` applies or a leaf is proved. -/
def Spec.lookThrough? (spec : Spec) (g : MVarId) (fuel : Nat) :
    TacticM (Option (List MVarId)) := do
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    let some g ← spec.unfold? g | return none
    let some g ← dsimpOnly g | return some []
    if let some gs ← spec.applyRules? g then return some gs
    spec.lookThrough? g fuel

/-- Prove the goal `g` as far as the engine of `spec` can, looking through at most `fuel`
definitions, and return the goals it hands back. When the engine looks through a definition and
then gets stuck on a construct of its body, the goal about the definition is handed back rather
than the goal about the construct. -/
def Spec.walk (spec : Spec) (fuel : Nat) (g : MVarId) : TacticM (List MVarId) := g.withContext do
  if (← spec.programOf? g).isNone then return [g]
  if ← g.assumptionCore then return []
  let s ← saveState
  let some g' ← dsimpOnly g | return []
  if let some gs ← spec.applyRules? g' then return gs
  if let some gs ← spec.lookThrough? g' fuel then
    unless ← gs.anyM (spec.hasRule ·) do return gs
  s.restore
  return [g]

/-- Remove the duplicates from `gs`: a goal with the statement of an earlier goal, in a local
context extending it, is assigned to that goal. -/
def shareDuplicateGoals (gs : List MVarId) : MetaM (List MVarId) := do
  let mut kept : Array (MVarId × Expr) := #[]
  for g in gs do
    let decl ← g.getDecl
    let type ← instantiateMVars decl.type
    let dup ← kept.findM? fun (k, kType) ↦ do
      return (← k.getDecl).lctx.isSubPrefixOf decl.lctx && type == kType
    if let some (k, _) := dup then
      g.assign (mkMVar k)
    else
      kept := kept.push (g, type)
  return kept.toList.map (·.1)

/-- Run the engine of `spec` with the options `cfg` on the main goal, and replace it with the goals
handed back. Fail if the engine makes no progress. -/
def evalRDo (spec : Spec) (cfg : RDoConfig) : TacticM Unit := do
  let main ← getMainGoal
  let (_, g) ← main.intros
  let gs ← shareDuplicateGoals (← spec.walk cfg.fuel g)
  if gs == [g] then throwError "`{spec.name}` made no progress"
  let tag ← main.getTag
  for g' in gs do
    g'.setTag tag
  replaceMainGoal gs

end RDo.Tactic

end
