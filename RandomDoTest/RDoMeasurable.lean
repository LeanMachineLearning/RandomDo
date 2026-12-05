module

public import RandomDo

set_option linter.style.header false

/-!
# The `rdo_measurable` tactic on `rdo` programs

`rdo_measurable` proves that an `rdo` program depends measurably on its parameter. There is one
test here per construct of `rdo`, per distribution, and per option of the tactic, and tests of the
`@[rdo_measurable]` attribute.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace Test.RDoMeasurable

/-! ## `return` -/

noncomputable def shiftBy (c : ℝ) : Measure ℝ := rdo
  return c + 1

example : Measurable shiftBy := by rdo_measurable

/-! ## `let x ← _` -/

/-- A distribution whose parameter is read off the argument. -/
noncomputable def centred (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x

example : Measurable centred := by rdo_measurable

/-- A second draw whose parameter depends on the first one. -/
noncomputable def twoStep (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  let y ← gaussianReal (x + c) 1
  return x + y

example : Measurable twoStep := by rdo_measurable

/-! ## Families given as hypotheses -/

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) : Measurable fun c ↦ κ (c + 1) := by
  rdo_measurable

example {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] : Measurable fun c ↦ κ c >>=ₘ fun x ↦ κ (x + c) := by
  rdo_measurable

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) [∀ c, IsProbabilityMeasure (κ c)] :
    Measurable fun c ↦ κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable

/-! ## Distributions of Mathlib -/

example : Measurable fun c : ℝ ↦ gaussianReal c ⟨c ^ 2, sq_nonneg c⟩ := by rdo_measurable

example : Measurable fun c : ℝ ↦ expMeasure (c ^ 2 + 1) := by rdo_measurable

example : Measurable fun p : unitInterval ↦ binomial 10 p := by rdo_measurable

example (p : unitInterval) : Measurable fun n : ℕ ↦ binomial n p := by rdo_measurable

example : Measurable fun p : unitInterval ↦ bernoulliMeasure (1 : ℝ) 0 p := by rdo_measurable

/-! ## Draws through the classes `Has*`, followed by code that depends on the parameter -/

example : Measurable fun c : ℝ ↦ gaussian (m := Measure) c (1 : NNReal) >>=ₘ
    fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable

example : Measurable fun s : ℝ ↦ exponential (m := Measure) s >>=ₘ
    fun x ↦ gaussianReal (x + s) 1 := by
  rdo_measurable

example : Measurable fun c : ℝ ↦ uniformInterval (m := Measure) c (c + 1) >>=ₘ
    fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable

example : Measurable fun n : ℕ ↦ uniformInterval (m := Measure) n (2 * n + 1) >>=ₘ
    fun k ↦ gaussianReal (k + n) 1 := by
  rdo_measurable

example : Measurable fun p : ℝ ↦ bernoulli (m := Measure) p >>=ₘ
    fun b ↦ gaussianReal (if b then p else 0) 1 := by
  rdo_measurable

example : Measurable fun p : ℝ ↦ binomial (m := Measure) 3 p >>=ₘ
    fun k ↦ gaussianReal (k + p) 1 := by
  rdo_measurable

/-! ## `if … then … else` -/

noncomputable def branchOn (c : ℝ) : Measure ℝ := rdo
  if 0 < c then
    let x ← gaussianReal c 1
    return x
  else
    let x ← gaussianReal 0 1
    return x

example : Measurable branchOn := by rdo_measurable

-- The failure names the condition whose set is not known to be measurable.
/--
Failed to prove necessary assumption `MeasurableSet {a | a ∈ S}` when applying theorem
`Measurable.ite`.
-/
#guard_msgs (whitespace := lax, substring := true) in
example (S : Set ℝ) [DecidablePred (· ∈ S)] :
    Measurable fun c : ℝ ↦ if c ∈ S then (Measure.dirac 1 : Measure ℝ) else Measure.dirac 0 := by
  rdo_measurable

/-- A condition whose set is proved measurable by `measurability`. -/
noncomputable def branchOnMem (c : ℝ) : Measure ℝ := rdo
  if c ∈ Set.Icc (0 : ℝ) 1 then
    return 1
  else
    return 0

example : Measurable branchOnMem := by rdo_measurable

/-! ## `if h : … then … else` -/

/-- A branch that reads the proof of its condition. -/
noncomputable def branchWithProof (c : ℝ) : Measure ℝ := rdo
  if h : 0 < c then
    let x ← gaussianReal (Subtype.val (⟨c, h⟩ : {x : ℝ // 0 < x})) 1
    return x
  else
    return 0

example : Measurable branchWithProof := by rdo_measurable

/-! ## `for` over a fixed collection -/

noncomputable def countUp (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for _ in List.range 3 rdo
    s := s + 1
  return s

example : Measurable countUp := by rdo_measurable

noncomputable def countUpArray (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for x in #[1, 2, 3] rdo
    s := s + x
  return s

example : Measurable countUpArray := by rdo_measurable

noncomputable def countUpVector (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for x in #v[1, 2, 3] rdo
    s := s + x
  return s

example : Measurable countUpVector := by rdo_measurable

/-! ## `for` over a collection read off the argument -/

noncomputable def addAll (xs : List ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in xs rdo
    s := s + x
  return s

example : Measurable addAll := by rdo_measurable

noncomputable def addAllArray (xs : Array ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in xs rdo
    s := s + x
  return s

example : Measurable addAllArray := by rdo_measurable

noncomputable def addAllVector (xs : Vector ℝ 3) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in xs rdo
    s := s + x
  return s

example : Measurable addAllVector := by rdo_measurable

/-! ## `for` with an early `return`, which goes through `Break.runK` -/

noncomputable def firstAbove (c : ℝ) : Measure ℝ := rdo
  for i in List.range 3 rdo
    if c < i then
      return (i : ℝ)
  return 0

example : Measurable firstAbove := by rdo_measurable

/-! ## `while` and `repeat` -/

/-- The initial state is read off the argument. -/
noncomputable def countFrom (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  while s < 10 rdo
    s := s + 1
  return s

example : Measurable countFrom := by rdo_measurable

/-- The condition is read off the argument. -/
noncomputable def countTo (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    s := s + 1
  return s

example : Measurable countTo := by rdo_measurable

/-- A `repeat` loop left by `break`, whose exit test reads the argument. -/
noncomputable def countPast (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  repeat rdo
    if c < s then
      break
    s := s + 1
  return s

example : Measurable countPast := by rdo_measurable

/-- A draw in the body: the finiteness of the body is not proved by instances. -/
noncomputable def walkTo (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    let x ← gaussianReal 1 1
    s := s + x
  return s

example : True := by
  fail_if_success have : Measurable walkTo := by rdo_measurable
  trivial

/-- Code after the loop that reads the argument: the finiteness of the loop is not proved by
instances. -/
noncomputable def countToShift (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    s := s + 1
  return s + c

example : True := by
  fail_if_success have : Measurable countToShift := by rdo_measurable
  trivial

/-! ## Looking through definitions, and the `fuel` argument -/

noncomputable def layerOne (c : ℝ) : Measure ℝ := twoStep c

noncomputable def layerTwo : ℝ → Measure ℝ := layerOne

example : Measurable layerTwo := by rdo_measurable

example : Measurable layerTwo := by rdo_measurable (fuel := 3)

example : Measurable layerTwo := by
  fail_if_success rdo_measurable (fuel := 2)
  rdo_measurable

example : Measurable fun c ↦ layerOne (c + 1) := by rdo_measurable

/-! ## Definitions inside a program -/

/-- A definition in the middle of a program is not looked through: it is unfolded on demand. -/
example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c) := by
  fail_if_success rdo_measurable
  rdo_measurable [layerOne, twoStep]

/-- A program proved measurable once is then used as a building block by `fun_prop`. -/
@[fun_prop]
lemma measurable_twoStep : Measurable twoStep := by rdo_measurable

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c) := by
  rdo_measurable [layerOne]

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ twoStep (x + c) := by
  rdo_measurable

/-! ## The `@[rdo_measurable]` attribute -/

/-- The attribute adds `measurable_drift`, registered with `fun_prop`. -/
@[rdo_measurable]
noncomputable def drift (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x + 1

example : Measurable drift := measurable_drift

/-- The arguments before the parameter are bound in the lemma. -/
@[rdo_measurable]
noncomputable def driftBy (a : ℝ) (c : ℝ) : Measure ℝ := rdo
  let x ← drift (c + a)
  let y ← gaussianReal x 1
  return y

example (a : ℝ) : Measurable (driftBy a) := measurable_driftBy a

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ driftBy 2 (x * c) := by
  rdo_measurable

/-- error: `@[rdo_measurable]` needs a program with a parameter, but fixed has none -/
#guard_msgs in
@[rdo_measurable]
noncomputable def fixed : Measure ℝ := gaussianReal 0 1

/--
error: `@[rdo_measurable]` applies to a program valued in `Measure`, but notMeasure is valued in
  ℝ
-/
#guard_msgs (whitespace := lax) in
@[rdo_measurable]
noncomputable def notMeasure (c : ℝ) : ℝ := c

/--
error: `@[rdo_measurable]` reads the last argument of implicitLast as its parameter, so this
argument must be explicit
-/
#guard_msgs (whitespace := lax) in
@[rdo_measurable]
noncomputable def implicitLast {c : ℝ} : Measure ℝ := Measure.dirac c

/-- error: `rdo_measurable` must be a global attribute -/
#guard_msgs in
@[local rdo_measurable]
noncomputable def localAttr (c : ℝ) : Measure ℝ := Measure.dirac c

-- When `rdo_measurable` fails, the attribute reports the failure and adds no lemma.
/--
Failed to prove necessary assumption `MeasurableSet {a | a ∈ S}` when applying theorem
`Measurable.ite`.
-/
#guard_msgs (whitespace := lax, substring := true) in
@[rdo_measurable]
noncomputable def onSet (S : Set ℝ) [DecidablePred (· ∈ S)] (c : ℝ) : Measure ℝ :=
  if c ∈ S then Measure.dirac 1 else Measure.dirac 0

example : True := by
  fail_if_success exact (measurable_onSet : _)
  trivial

end Test.RDoMeasurable

end
