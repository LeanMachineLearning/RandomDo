/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka, Gaëtan Serré
-/
module

import RandomDo.MeasurableSpaceMonad.List
import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand
meta import RandomDo.MeasurableSpaceMonad.List
meta import RandomDo.MeasurableSpaceMonad.Instances.PseudoRand

/-!
# Monadic list operations

These tests check the order of effects in list operations and when those operations stop.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open MeasureTheory

namespace Test.List

private inductive TestTag

-- `record x` returns `x` and writes it in a log. The final log shows which actions ran.
private def record (x : Nat) : PseudoRandM TestTag (List Nat) Nat :=
  PseudoRandT.ofState fun s ↦ (x, s ++ [x])

-- This checks that `mMapM` preserves the order of both the results and the actions.
#guard ([1, 3, 7].mMapM record).run [] == ([1, 3, 7], [1, 3, 7])

-- This checks that `mZipWithM` runs each pair's actions in order and stops at the shorter
-- list: the unmatched 7 must not appear in the log.
#guard (List.mZipWithM
    (fun a b ↦ rdo let _ ← record a; record b) [1, 3, 7] [2, 4]).run [] ==
  ([2, 4], [1, 2, 3, 4])

-- This checks that `mFindSomeM?` continues after `none` at 1 and stops after `some 3`,
-- without running the action for 7.
#guard (List.mFindSomeM? (fun x ↦ rdo
    let x ← record x
    return if x = 3 then some x else none) [1, 3, 7]).run [] == (some 3, [1, 3])

end Test.List
