/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

import RandomDo.MeasurableSpaceMonad.Lift
import RandomDo.RDo.Core

/-!
# Known differences between `do` and `rdo`

Checked against Lean v4.35.0. Each case below shows syntax accepted for an abstract core monad
and the corresponding failure for an abstract measurable space monad. Where an explicit form
already works, its equation checks that it generates the intended operations. A wrapped core
monad such as MId can hide these limitations, so it is deliberately not the target monad here.

These expected failures document missing features; they are NOT behavior we intend to preserve.
When one starts working, replace its failure check with a positive regression. Diagnostic
substrings identify the relevant failure without fixing metavariable numbers or ancillary hints.
The core source references explain the current implementation boundary, not necessarily a bug.

Previously missing features that now have positive tests:
* inference without a result annotation and dependent matching: `Test.Inference`;
* terminal pattern bindings with fallback: `Test.Control`;
* comma loops, while and repeat: `Test.Loops`;
* verification assertions and loop annotations: `Test.Verification`.

Dependent matching currently needs a workaround for leanprover/lean4#16561. Assertion-type
aliases are also handled more generally than in core 4.35.0; `Test.Verification` tests the local
fix. Neither limitation should be reintroduced by copying core's implementation unchanged.
-/

set_option linter.privateModule false

open MeasureTheory

namespace Test.KnownDifferences

variable {n : Type → Type} [Monad n]
  {m : (α : Type) → [MeasurableSpace α] → Type} [MeasurableSpaceMonad m]

/-! ## Coercing the result of an action

Core's `Lean/Meta/Coe.lean`, `coerceMonadLift?`, can map a coercion over an ordinary action.
There is no corresponding automatic step for measurable monads. Coercing the value AFTER
binding works; coercing the action `m Nat` to `m Int` does not.
-/

-- The core control must compile: the Int annotation on the binding asks core to transform
-- `x : n Nat` into an action returning Int, before the body uses its result.
private def coreResultCoercion (x : n Nat) : n Int := do
  let a : Int ← x
  return a

-- With exactly the same binding annotation, rdo still expects x itself to have type m Int.
-- The diagnostic must be about that action mismatch, not a missing Nat-to-Int value coercion.
/-- error: Type mismatch
  x
has type
  m ℕ
but is expected to have type
  m ℤ -/
#guard_msgs (substring := true) in
private def resultCoercion (x : m Nat) : m Int := rdo
  let a : Int ← x
  return a

private def coerceAfterBind (x : m Nat) : m Int := rdo
  let a ← x
  return (a : Int)

-- Moving the coercion to the returned VALUE is supported. The equation checks one bind of
-- x at Nat followed by measurable pure at Int, rather than silently changing x's result type.
example (x : m Nat) : coerceAfterBind x = x >>=ₘ fun a ↦ mPure (a : Int) := rfl

/-! ## Parenthesized `return`

`Lean/Elab/Do/Switch.lean`, `expandTermReturn`, expands a term-level `(return …)` into an
ordinary `do` block. Unlike a return element of the enclosing rdo, it does not inherit our DoOps.
-/

-- Parenthesized return is a valid term in an ordinary monad; its nested block returns one.
private def coreTermReturn : n Nat := do
  let a ← (return 1)
  return a

-- Parentheses force the term macro, whose ordinary-do extractor cannot read m's extra
-- measurable-space argument. An unparenthesized `return` element is already supported.
/-- error: invalid `do` notation, expected type is not a monad application -/
#guard_msgs (substring := true) in
private def termReturn : m Nat := rdo
  let a ← (return 1)
  return a

private def explicitNestedBlock : m Nat := rdo
  let a ← (rdo return 1)
  return a

-- Writing the inner rdo explicitly selects the right elaborator. Both returns must use the
-- measurable operation, and the trivial outer bind is eliminated, leaving just mPure 1.
example : explicitNestedBlock (m := m) = (mPure 1 : m Nat) := rfl

/-! ## Automatic monad lifting

`Lean/Meta/Coe.lean`, `coerceMonadLift?`, inserts core MonadLiftT operations. It does not consult
MeasurableSpaceMonadLiftT, and DoOps has no hook for that insertion. Explicit `mMonadLift` works
with the existing instances. This also affects terms outside rdo; it is unnecessary when a
polymorphic program's actions already use the surrounding monad.
-/

-- Core supplies the Id-to-n lift automatically, so the action need not be written as liftM x.
private def coreLift (x : Id Nat) : n Nat := do
  let a ← x
  return a + 1

-- The Id-to-m measurable lift EXISTS, but elaboration does not insert it: x is still rejected
-- as an Id action where m Nat is expected. The explicit-lift check below separates these two facts.
/-- error: Type mismatch
  x
has type
  Id ℕ
but is expected to have type -/
#guard_msgs (substring := true) in
private def automaticLift (x : Id Nat) : m Nat := rdo
  let a ← x
  return a + 1

private def explicitLift (x : Id Nat) : m Nat := rdo
  let a ← mMonadLift (m := MId) x
  return a + 1

-- No lift instance is added for the test. Instance search must find the existing Id-to-m
-- lift, and the translated program must bind that lifted action before adding one to its result.
example (x : Id Nat) :
    explicitLift (m := m) x = mMonadLift (m := MId) x >>=ₘ fun a ↦ mPure (a + 1) := rfl

/-! ## Forwarding control flow through a wrapper

In `Lean/Elab/BuiltinDo/Forward.lean`, `tryElabForwardApp?` uses EffectForwarder and ordinary
monad transformers. `do←` forwards return, break, continue and mutation through a wrapper;
an ordinary nested rdo is not an equivalent replacement for that behavior.
-/

-- Core accepts a polymorphic wrapper around an early return. The return is intended to
-- target the enclosing do block, rather than just the argument passed to wrap.
private def coreForward (wrap : ∀ {α : Type}, n α → n α) : n Nat := do
  wrap do←
    return 1
  return 2

-- Supplying the space on the internal Except type avoids an unrelated missing-instance error.
-- The remaining failure is the core Monad dependency of the forwarding machinery itself.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
private def forward [MeasurableSpace (Except Nat Unit)]
    (wrap : ∀ {α : Type} [MeasurableSpace α], m α → m α) : m Nat := rdo
  wrap do←
    return 1
  return 2

/-! ## Exception handling and finalization

`Lean/Elab/BuiltinDo/TryCatch.lean`, `elabDoTry`, uses the same core control-flow machinery,
plus MonadExceptOf/MonadExcept or MonadFinally. We have not defined measurable counterparts
to those interfaces. Merely wrapping syntax or adding a measurable space does not provide them.
-/

-- Given the actual exception interface, ordinary do accepts a typed catch clause.
private def coreCatch [MonadExceptOf Nat n] (x fallback : n Nat) : n Nat := do
  try x catch _e : Nat => fallback

-- MeasurableSpaceMonad alone provides no exception interface, and the reused elaborator asks
-- for an ordinary Monad. Record this separately from forwarding: it is a different syntax path.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
private def catchException (x fallback : m Nat) : m Nat := rdo
  try x catch _e : Nat => fallback

-- Finalization has its own core interface; it is not supplied merely by MonadExceptOf.
private def coreFinally [MonadFinally n] (x : n Nat) (cleanup : n Unit) : n Nat := do
  try x finally cleanup

-- The finally path is likewise not available for an abstract measurable monad. This check
-- should become a positive cleanup-order test if measurable finalization is implemented.
/-- error: failed to synthesize instance of type class
  Monad m -/
#guard_msgs (substring := true) in
private def finalization (x : m Nat) (cleanup : m Unit) : m Nat := rdo
  try x finally cleanup

end Test.KnownDifferences
