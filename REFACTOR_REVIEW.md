# Refactor review tracker

<!-- Authors: David Ledvinka, Gaëtan Serré -->

This records David's explicit review approvals, including partial file reviews.
Files and portions of files not listed below are still pending review and approval.

Review preference: finish the generic APIs and WP support, then complete and review
`RDo/Core.lean` and `RDo/Loop.lean` before reviewing monad-specific
implementations. Include concrete prerequisites where required, such as the list traversal
API used by the generic collection-loop specifications. This order does not imply approval
of any file.

Migration plan: upstream the cleaned-up `RDo/Core.lean` together after the
terminal-pattern fallback code is reviewed. The older comma-loop and dependent-match
drafts are not the planned standalone migration path.

| File | Status | Approval date |
| --- | --- | --- |
| [ForMathlib/MeasureTheory/Measure/GiryMonad.lean](RandomDo/ForMathlib/MeasureTheory/Measure/GiryMonad.lean) | Pending review: compositional measure evaluation and countable measure sums, both registered with `fun_prop`. | — |
| [MeasurableSpaceMonad/Defs.lean](RandomDo/MeasurableSpaceMonad/Defs.lean) | Needs re-review: moved `MId`, its measurable-space instance, and its lawful instance here from `Instances/Id.lean`, with unchanged definitions and proofs. Previously approved code is unchanged. | 2026-11-17 |
| [MeasurableSpaceMonad/ForIn.lean](RandomDo/MeasurableSpaceMonad/ForIn.lean) | Needs re-review: added the root `ForInStep.elim` API (following `Sum.elim`), its constructor lemmas, and `Measurable.forInStepElim`. Added the requested `MeasurableSpaceLoop` abbreviation and used it throughout the scaffold for unbounded-loop assumptions and instance declarations. The loop operations, laws, and imports are unchanged. | 2026-11-17 |
| [MeasurableSpaceMonad/ForInInstances/Array.lean](RandomDo/MeasurableSpaceMonad/ForInInstances/Array.lean) | Pending review: moved the direct array/vector instances and array-to-list correspondence from `Array/Basic.lean`. Helpers now live in the root `Array` namespace; removed redundant sections and shared variables across the file. The reference and optimized loop bodies are unchanged. Added checks for the corresponding core declarations. | — |
| [MeasurableSpaceMonad/Instances/Measure.lean](RandomDo/MeasurableSpaceMonad/Instances/Measure.lean) | Pending review: consolidated the monad and lawfulness instances, finite-exit loop semantics, and termination API in that order. After consolidation, measure-level loop equations use `match`, while integral formulas retain `ForInStep.elim`; the affected proofs were adjusted. Includes `loop`, `loopUpTo`, `loopContinue`, the least-solution bound, subprobability bounds, and probability-one characterizations via finite exits and continuation mass. Exact conservation and the continuation criterion require body mass one; the finite-exit criterion has no body hypothesis. | — |
| [MeasurableSpaceMonad/ForInInstances/Iterators/Loop.lean](RandomDo/MeasurableSpaceMonad/ForInInstances/Iterators/Loop.lean) | Needs re-review through `LawfulMeasurableSpaceIteratorLoop`: producer generalized to a measurable monad, state/output spaces moved to class parameters, and termination relations adapted. Pure/core compatibility moved to `CoreLoop.lean`. Loop operations and associated lemmas renamed to `mForIn`/`mForIn'`. Later declarations and new `Basic.lean`/`Core.lean` remain pending. | 2026-11-15 |
| [MeasurableSpaceMonad/ForInInstances/Iterators/Ranges.lean](RandomDo/MeasurableSpaceMonad/ForInInstances/Iterators/Ranges.lean) | Pending review: moved from `ForInInstances/Ranges.lean` to sit alongside the iterator consumers it uses. Implementation unchanged. | — |
| [WP/MeasurableSpaceMonad.lean](RandomDo/WP/MeasurableSpaceMonad.lean) | Needs re-review: added `section Assert` (wrapper, measurability lemma, and specification) and the identity WP instance immediately below the class (moved from `WP/Id.lean`), and factored shared variables across the file. Previously approved proofs are unchanged. Moved the class and its associated laws to `MeasureTheory`, and the generic specification rules to `MeasureTheory.WP.Spec`; the triple lemmas remain in `Std.WP.Triple`. | 2026-11-17 |
| [WP/Measure.lean](RandomDo/WP/Measure.lean) | Pending review: probability/WP bridges, an upper invariant rule, finite residual estimates, and a lower invariant rule under vanishing residual expectation. The bounded rule retains its original hypotheses and default `vcgen` specifications; explicit residual specifications support bespoke proofs with unbounded invariants. WP loop statements and specifications now use explicit `match`; integral formulas retain `ForInStep.elim`. Loop semantics and the generic WP and elaboration APIs are unchanged. | — |
| [WP/ForIn.lean](RandomDo/WP/ForIn.lean) | Approved outside `section Loop`; all current proofs are now approved, including the list base case and both well-founded loop proofs. The approved `fun_prop` registration for `measurable_fun_sum` in `ForMathlib` replaces its explicit use in `Spec.repeatM_of_eq`. All theorem statements and hypotheses are unchanged. The loop API still awaits explicit approval. | 2026-11-21 |
| [RDo/Core.lean](RandomDo/RDo/Core.lean) | Needs re-review: added `extractMonadInfo`, `mkContext`, and `elabRDoWith` following core; `elabRDo` delegates to them. Unknown-monad initialization retains the measurable-space parameter, and extraction preserves expected types before unfolding. `randOps.mkMonadApp` now uses a temporary depth-sensitive workaround for core's dependent-match refinement probe; `randOps`, `mkContext`, and `elabRDo` have corresponding signature/call changes. Terminal pattern bindings now use `elabRDoLetElse` to supply `mPure PUnit.unit` for an omitted success body and delegate to core, preserving ordinary term inference and coercions. Core comparison comments and `#check` references accompany the adapter. `section TerminalPatternBindings` awaits review. Added `elabRDoAssertion` for verification assertions; this is separate from the terminal-pattern section and also awaits review. | — |
| [RDo/Loop.lean](RandomDo/RDo/Loop.lean) | Needs re-review: updated the optional WP class lookup to `MeasureTheory.WPMeasurableSpaceMonad`; the elaboration logic is unchanged. | 2026-11-17 |

Only explicit approval updates a file to this status. Passing builds or tests,
assistant audits, and merged PRs do not establish approval.

Approval applies to the reviewed version. After substantive changes to an approved
file, mark it as **Needs re-review** until those changes are explicitly approved.
