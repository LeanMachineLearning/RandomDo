module

public import RandomDo

set_option linter.style.header false

/-!
# The `rdo_subprob` tactic

These tests check that `rdo_subprob` proves the mass of `rdo` programs. The measurability goals it
hands back are closed by `rdo_measurable`.
-/

open MeasureTheory ProbabilityTheory Distributions Std.WP MeasureTheory.WP ExpectationBounds

@[expose] public section

namespace Test.RDoSubprob

/-! ## Draws and `return` -/

example (c : ℝ) : gaussianReal c 1 Set.univ ≤ 1 := by rdo_subprob

noncomputable def shiftBy (c : ℝ) : Measure ℝ := rdo
  return c + 1

example (c : ℝ) : shiftBy c Set.univ ≤ 1 := by rdo_subprob

/-- A second draw whose parameter depends on the first one. -/
noncomputable def twoStep (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

-- The measurability of what follows each draw is handed back, with that of the postconditions.
/--
error: unsolved goals
case vc1
c x y : ℝ
⊢ Measurable fun x ↦ atMost 1

case vc3
c x : ℝ
⊢ Measurable fun y ↦ mPure (x + y)

case vc4
c x : ℝ
⊢ Measurable fun x ↦ atMost 1

case vc6
c : ℝ
⊢ Measurable fun x ↦ gaussianReal (x + c) 1 >>=ₘ fun y ↦ mPure (x + y)

case vc7
c : ℝ
⊢ Measurable fun x ↦ atMost 1
-/
#guard_msgs in
example (c : ℝ) : twoStep c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : twoStep c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- A draw from a program that draws. -/
noncomputable def drawFromDraw (c : ℝ) : Measure ℝ := rdo
  let y ← (rdo
    let x ← gaussianReal c 1
    let w ← gaussianReal x 1
    return w)
  let z ← gaussianReal (y + c) 1
  return z

example (c : ℝ) : drawFromDraw c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-! ## Hypotheses -/

example {κ : ℝ → Measure ℝ} (hsub : ∀ c, κ c Set.univ ≤ 1) (c : ℝ) :
    (κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1) Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

example {κ : ℝ → Measure ℝ} [∀ c, IsProbabilityMeasure (κ c)] (hκ : Measurable κ) :
    (gaussianReal 0 1 >>=ₘ fun x ↦ κ (x + 1)) Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

-- The premise of a hypothesis is proved by another one.
example {κ : ℝ → Measure ℝ} (hsub : ∀ c, 0 < c → κ c Set.univ ≤ 1) (c : ℝ) (hc : 0 < c) :
    κ c Set.univ ≤ 1 := by
  rdo_subprob

-- A premise that bounds a mass is proved in the same way, under its binders if any.
example {κ ν : ℝ → Measure ℝ} [∀ c, IsProbabilityMeasure (κ c)]
    (hν : (∀ c, κ c Set.univ ≤ 1) → ∀ c, ν c Set.univ ≤ 1) (c : ℝ) :
    ν c Set.univ ≤ 1 := by
  rdo_subprob

-- `prob_le_one` is used at two universe levels.
example {α : Type} {β : Type 1} [MeasurableSpace α] [MeasurableSpace β] {ρ : Measure ℝ}
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : μ Set.univ ≤ 1 → ν Set.univ ≤ 1 → ρ Set.univ ≤ 1) : ρ Set.univ ≤ 1 := by
  rdo_subprob

-- A hypothesis on a kernel.
example (κ : Kernel ℝ ℝ) (hκ : ∀ x, κ x Set.univ ≤ 1) :
    (gaussianReal 0 1 >>=ₘ fun x ↦ κ x) Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

-- Hypotheses also close the measurability goals: only that of the postcondition is left.
example {κ : ℝ → ℝ → Measure ℝ} [∀ a b, IsProbabilityMeasure (κ a b)]
    (hκ : ∀ c, Measurable (κ c)) (c : ℝ) :
    (gaussianReal 0 1 >>=ₘ fun x ↦ κ c x) Set.univ ≤ 1 := by
  rdo_subprob
  guard_target = Measurable fun _ : ℝ ↦ atMost 1
  rdo_measurable

-- A hypothesis on another program is set aside without unfolding either program, then used on
-- the draw.
example (h : ∀ c, twoStep c Set.univ ≤ 1) (c : ℝ) :
    (twoStep c >>=ₘ fun y ↦ mPure (y + 1)) Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

-- A bound other than `1` is not used.
/--
error: `rdo_subprob` made no progress
μ : Measure ℝ
h : ∀ (ν : Measure ℝ), ν Set.univ ≤ 2
⊢ μ Set.univ ≤ 1
-/
#guard_msgs in
example (μ : Measure ℝ) (h : ∀ ν : Measure ℝ, ν Set.univ ≤ 2) : μ Set.univ ≤ 1 := by
  rdo_subprob

-- A hypothesis almost everywhere is not used: `vcgen` asks for the mass of the family at each
-- value.
/--
error: unsolved goals
case vc1
κ : ℝ → Measure ℝ
hκ : Measurable κ
hsub : ∀ᵐ (x : ℝ) ∂gaussianReal 0 1, (κ x) Set.univ ≤ 1
a✝ : ℝ
⊢ (κ a✝) Set.univ ≤ 1

case vc4
κ : ℝ → Measure ℝ
hκ : Measurable κ
hsub : ∀ᵐ (x : ℝ) ∂gaussianReal 0 1, (κ x) Set.univ ≤ 1
⊢ Measurable fun x ↦ atMost 1
-/
#guard_msgs in
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ)
    (hsub : ∀ᵐ x ∂gaussianReal 0 1, κ x Set.univ ≤ 1) :
    (gaussianReal 0 1 >>=ₘ κ) Set.univ ≤ 1 := by
  rdo_subprob

/-- A continuation that is not known to be measurable: its measurability is handed back. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (g x)] (hg : ∀ s, MeasurableSet s → Measurable fun x ↦ g x s) :
    (μ >>=ₘ g) Set.univ ≤ 1 := by
  rdo_subprob
  · guard_target = Measurable g
    exact Measure.measurable_of_measurable_coe g hg
  · rdo_measurable

/-! ## `if` and `match` -/

noncomputable def branchOn (c : ℝ) : Measure ℝ := rdo
  if 0 < c then
    let x ← gaussianReal c 1
    return x
  else
    let x ← gaussianReal 0 1
    return x

example (c : ℝ) : branchOn c Set.univ ≤ 1 := by rdo_subprob

/-- A `match` on the argument. -/
noncomputable def pickByArg (n : ℕ) : Measure ℝ := rdo
  match n with
  | 0 => gaussianReal 2 3
  | _ => gaussianReal 0 1

example (n : ℕ) : pickByArg n Set.univ ≤ 1 := by rdo_subprob

/-- A `match` on a draw. -/
noncomputable def shiftByCoin (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  match b with
  | true => return c
  | false => return c + 1

example (c : ℝ) : shiftByCoin c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-! ## Loops -/

/-- No termination argument is needed for a `while` loop. -/
noncomputable def walkTo (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    let x ← gaussianReal 1 1
    s := s + x
  return s

example (c : ℝ) : walkTo c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- A `repeat` loop left by `break`. -/
noncomputable def countPast (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  repeat rdo
    if c < s then
      break
    s := s + 1
  return s

example (c : ℝ) : countPast c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

noncomputable def walkFor (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for _ in List.range 3 rdo
    let x ← gaussianReal c 1
    s := s + x
  return s

example (c : ℝ) : walkFor c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- A loop over a list, whose body reads `i < 3` off `h : i ∈ List.range 3`. -/
noncomputable def walkMem (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : i in List.range 3 rdo
    let k : Fin 3 := ⟨i, List.mem_range.mp h⟩
    let x ← gaussianReal (k + c : ℝ) 1
    s := s + x
  return s

example (c : ℝ) : walkMem c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

noncomputable def walkForArray (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example (c : ℝ) : walkForArray c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

noncomputable def walkForVector (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #v[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example (c : ℝ) : walkForVector c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

noncomputable def walkMemArray (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : x in #[(1 : ℝ), 2, 3] rdo
    let y : {y // y ∈ #[(1 : ℝ), 2, 3]} := ⟨x, h⟩
    let z ← gaussianReal (y.val + c) 1
    s := s + z
  return s

example (c : ℝ) : walkMemArray c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

noncomputable def walkMemVector (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : x in #v[(1 : ℝ), 2, 3] rdo
    let y : {y // y ∈ #v[(1 : ℝ), 2, 3]} := ⟨x, h⟩
    let z ← gaussianReal (y.val + c) 1
    s := s + z
  return s

example (c : ℝ) : walkMemVector c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- An early `return`, which goes through `Break.runK`. -/
noncomputable def firstAboveOr (c : ℝ) : Measure ℝ := rdo
  for i in List.range 3 rdo
    if c < i then
      return (i : ℝ)
  return c

example (c : ℝ) : firstAboveOr c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- A `for` loop inside a `while` loop. -/
noncomputable def nestedWalk (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    for _ in List.range 2 rdo
      let x ← gaussianReal 1 1
      s := s + x
  return s

example (c : ℝ) : nestedWalk c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-! ## Annotations -/

set_option experimental.intrinsic true in
/-- The invariant and the decreasing measure of a loop do not bear on the mass. -/
noncomputable def countdown (n : ℕ) : Measure ℕ := rdo
  let mut remaining := n
  while remaining > 0
    invariant _ => atLeast 1
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

example (n : ℕ) : countdown n Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

set_option experimental.intrinsic true in
/-- Nor do the invariant of a `for` loop and an assertion. -/
noncomputable def sumAsserted (xs : List ℕ) : Measure ℕ := rdo
  let mut total := 0
  for x in xs invariant _ _ => atLeast 1 rdo
    total := total + x
  assert atLeast 1
  return total

example (xs : List ℕ) : sumAsserted xs Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

set_option experimental.intrinsic true in
/-- A `while` loop with an invariant only, and a draw in its body. -/
noncomputable def walkToAnnotated (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c invariant _ => atLeast 1 rdo
    let x ← gaussianReal 1 1
    s := s + x
  return s

example (c : ℝ) : walkToAnnotated c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

set_option experimental.intrinsic true in
/-- A `while` loop with a decreasing measure only. -/
noncomputable def countdownVariant (n : ℕ) : Measure ℕ := rdo
  let mut remaining := n
  while remaining > 0
    decreasing remaining
  rdo
    remaining := remaining - 1
  return remaining

example (n : ℕ) : countdownVariant n Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

set_option experimental.intrinsic true in
/-- A `for h : x in xs` loop with an invariant, and a draw in its body. -/
noncomputable def walkMemAnnotated (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : i in List.range 3 invariant _ _ => atLeast 1 rdo
    let k : Fin 3 := ⟨i, List.mem_range.mp h⟩
    let x ← gaussianReal (k + c : ℝ) 1
    s := s + x
  return s

example (c : ℝ) : walkMemAnnotated c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

set_option experimental.intrinsic true in
/-- A `for` loop over an array with an invariant, and a draw in its body. -/
noncomputable def walkForArrayAnnotated (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #[1, 2] invariant _ _ => atLeast 1 rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example (c : ℝ) : walkForArrayAnnotated c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-! ## Looking through definitions -/

noncomputable def layerOne (c : ℝ) : Measure ℝ := twoStep c

noncomputable def layerTwo : ℝ → Measure ℝ := layerOne

example (c : ℝ) : layerTwo c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

-- A hypothesis on the program that the definitions unfold to.
example (h : ∀ c, twoStep c Set.univ ≤ 1) (c : ℝ) : layerTwo c Set.univ ≤ 1 := by rdo_subprob

/-- A definition inside a program. -/
example (c : ℝ) : (gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c)) Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-- A definition that unfolds to a draw, not to a construct of `rdo`. -/
noncomputable def coin (p : ℝ) : Measure Bool := rdo
  let b ← bernoulli (m := Measure) p
  return b

example : coin (1 / 2) Set.univ ≤ 1 := by rdo_subprob

/-- A kernel whose function is a program. -/
noncomputable def shiftKernel : Kernel ℝ ℝ where
  toFun c := rdo
    let x ← gaussianReal c 1
    return x + c
  measurable' := by rdo_measurable

/-- A kernel whose function is a program defined elsewhere. -/
noncomputable def twoStepKernel : Kernel ℝ ℝ where
  toFun := twoStep
  measurable' := by rdo_measurable

example (c : ℝ) : shiftKernel c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

example (c : ℝ) : twoStepKernel c Set.univ ≤ 1 := by
  rdo_subprob
  all_goals rdo_measurable

/-! ## Names given to `rdo_subprob` -/

/-- A program that `rdo_subprob` cannot look through. -/
@[irreducible] noncomputable def blackBox (c : ℝ) : Measure ℝ := gaussianReal c 1

theorem blackBox_le_one (c : ℝ) : blackBox c Set.univ ≤ 1 := by
  unfold blackBox
  exact prob_le_one

theorem blackBox_spec (c : ℝ) : ⦃ atMost 1 ⦄ blackBox c ⦃ fun _ ↦ atMost 1 ⦄ :=
  (Measure.apply_univ_le_one_iff_triple _).1 (blackBox_le_one c)

-- Without a name, the mass of `blackBox` is handed back.
/--
error: unsolved goals
case vc1
c : ℝ
hm : Measurable blackBox
a✝ : ℝ
⊢ (blackBox a✝) Set.univ ≤ 1

case vc4
c : ℝ
hm : Measurable blackBox
⊢ Measurable fun x ↦ atMost 1
-/
#guard_msgs in
example (c : ℝ) (hm : Measurable blackBox) :
    (gaussianReal c 1 >>=ₘ fun x ↦ blackBox x) Set.univ ≤ 1 := by
  rdo_subprob

/-- A theorem `prog Set.univ ≤ 1` closes the draws of `prog`. -/
example (c : ℝ) (hm : Measurable blackBox) :
    (gaussianReal c 1 >>=ₘ fun x ↦ blackBox x) Set.univ ≤ 1 := by
  rdo_subprob [blackBox_le_one]
  rdo_measurable

theorem mass_le_one_of_lt {μ : Measure ℝ} (h : μ Set.univ < 1) : μ Set.univ ≤ 1 := h.le

-- The premises of a lemma given are proved from the hypotheses.
example (ρ : Measure ℝ) (h : ρ Set.univ < 1) : ρ Set.univ ≤ 1 := by
  rdo_subprob [mass_le_one_of_lt]

-- A dotted name such as `h.le` is accepted.
example (ρ : Measure ℝ) (h : ρ Set.univ < 1) : ρ Set.univ ≤ 1 := by
  rdo_subprob [h.le]

/-- `vcgen` uses a specification of `prog` before its own. -/
example (c : ℝ) (hm : Measurable blackBox) :
    (gaussianReal c 1 >>=ₘ fun x ↦ blackBox x) Set.univ ≤ 1 := by
  rdo_subprob [blackBox_spec]
  rdo_measurable

/-- `vcgen` unfolds the definitions given. -/
example (c : ℝ) : layerTwo c Set.univ ≤ 1 := by
  rdo_subprob [layerTwo, layerOne, twoStep]
  all_goals rdo_measurable

/-! ## Programs that `rdo_subprob` does not prove -/

-- `rdo_subprob` fails when it makes no progress, as on a measure that is not an `rdo` program.
/--
error: `rdo_subprob` made no progress
⊢ ℙ Set.univ ≤ 1
-/
#guard_msgs in
example : (volume : Measure ℝ) Set.univ ≤ 1 := by rdo_subprob

/-- A recursive program, which unfolds to a recursor rather than to a construct of `rdo`. -/
noncomputable def recWalk : ℕ → Measure ℝ
  | 0 => gaussianReal 0 1
  | n + 1 => recWalk n >>=ₘ fun x ↦ gaussianReal x 1

/--
error: `rdo_subprob` made no progress
n : ℕ
⊢ (recWalk n) Set.univ ≤ 1
-/
#guard_msgs in
example (n : ℕ) : recWalk n Set.univ ≤ 1 := by rdo_subprob

/-! ## The scope of the specifications -/

/-- Outside `rdo_subprob`, `vcgen` keeps `MeasureTheory.Measure.spec`, which gives the integral. -/
example (c : ℝ) : twoStep c Set.univ ≤ 1 := by
  refine (Measure.apply_univ_le_one_iff_triple _).2 ?_
  set_option experimental.vcgen true in vcgen
  guard_target = ∫⁻ _, 1 ∂twoStep c ≤ 1
  rw [lintegral_one]
  rdo_subprob
  all_goals rdo_measurable

end Test.RDoSubprob
