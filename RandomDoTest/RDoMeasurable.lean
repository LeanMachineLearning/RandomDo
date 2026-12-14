module

public import RandomDo

set_option linter.style.header false

/-!
# The `rdo_measurable` tactic on `rdo` programs

`rdo_measurable` proves that an `rdo` program depends measurably on its parameter. There is one
test here per construct of `rdo`, per distribution, and per option of the tactic, and tests of
`rdo_subprob` and of the `@[rdo_measurable]` attribute.
-/

open MeasureTheory ProbabilityTheory Distributions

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

/-- A draw from a program that draws, followed by code that reads the argument: the inner program
is finite because it has mass at most `1`. -/
noncomputable def drawFromDraw (c : ℝ) : Measure ℝ := rdo
  let y ← (rdo
    let x ← gaussianReal c 1
    let w ← gaussianReal x 1
    return w)
  let z ← gaussianReal (y + c) 1
  return z

example : Measurable drawFromDraw := by rdo_measurable

/-! ## Families given as hypotheses -/

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) : Measurable fun c ↦ κ (c + 1) := by
  rdo_measurable

example {κ : Kernel ℝ ℝ} [IsMarkovKernel κ] : Measurable fun c ↦ κ c >>=ₘ fun x ↦ κ (x + c) := by
  rdo_measurable

example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) [∀ c, IsProbabilityMeasure (κ c)] :
    Measurable fun c ↦ κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable

/-- A family of mass at most `1`, given as a hypothesis rather than by an instance. -/
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) (hsub : ∀ c, κ c Set.univ ≤ 1) :
    Measurable fun c ↦ κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable

/-- A family that is not known to be measurable: its measurability is handed back. -/
example {κ : ℝ → Measure ℝ} [∀ c, IsProbabilityMeasure (κ c)]
    (hκ : ∀ s, MeasurableSet s → Measurable fun c ↦ κ c s) :
    Measurable fun c ↦ κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1 := by
  rdo_measurable
  guard_target = Measurable κ
  exact Measure.measurable_of_measurable_coe κ hκ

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

-- The measurability of the set where the condition holds is handed back when it is not known.
/--
error: unsolved goals
S : Set ℝ
inst✝ : DecidablePred fun x ↦ x ∈ S
⊢ MeasurableSet {a | a ∈ S}
-/
#guard_msgs in
example (S : Set ℝ) [DecidablePred (· ∈ S)] :
    Measurable fun c : ℝ ↦ if c ∈ S then (Measure.dirac 1 : Measure ℝ) else Measure.dirac 0 := by
  rdo_measurable

/-- A hypothesis proves it. -/
example (S : Set ℝ) [DecidablePred (· ∈ S)] (hS : MeasurableSet S) :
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

/-! ## `match` -/

/-- A `match` on the argument. -/
noncomputable def pickByArg (n : ℕ) : Measure ℝ := rdo
  match n with
  | 0 => gaussianReal 2 3
  | _ => gaussianReal 0 1

/-- `fun_prop` proves it, since `ℕ` is countable. -/
example : Measurable pickByArg := by rdo_measurable

/-- A `match` whose second branch is the measure `μ`, for the tests of `rdo_prob`. -/
noncomputable def pickOr (μ : Measure ℝ) (n : ℕ) : Measure ℝ := rdo
  match n with
  | 0 => gaussianReal 0 1
  | _ => μ

/-- A `match` on a draw. -/
noncomputable def shiftByCoin (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  match b with
  | true => return c
  | false => return c + 1

example : Measurable shiftByCoin := by rdo_measurable

/-- A `match` on two draws, with a draw in a branch. -/
noncomputable def pickByTwo (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  let n ← binomial (m := Measure) 3 (1 / 2 : ℝ)
  match b, n with
  | true, 0 => return c
  | true, _ + 1 => return c + 1
  | false, k => gaussianReal (c + k) 1

/-- The two values matched on are fixed one after the other. -/
example : Measurable pickByTwo := by rdo_measurable

/-- A `match` on a draw, followed by the draw of a real number. -/
noncomputable def signByCoin (c : ℝ) : Measure ℝ := rdo
  let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
  let x ← gaussianReal c 1
  match b with
  | true => return x
  | false => return -x

example : Measurable signByCoin := by rdo_measurable

/-- A `match` on the countable component of the argument, after a draw. -/
noncomputable def addByPair (p : ℕ × ℝ) : Measure ℝ := rdo
  let x ← gaussianReal p.2 1
  match p.1 with
  | 0 => return x
  | _ => return x + p.1

example : Measurable addByPair := by rdo_measurable

/-- A `match` in the body of a loop, whose branches read the state. -/
noncomputable def walkByCoin (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for _ in List.range 3 rdo
    let b ← bernoulli (m := Measure) (1 / 2 : ℝ)
    match b with
    | true => s := s + 1
    | false => s := s - 1
  return s

example : Measurable walkByCoin := by rdo_measurable

/-! ### A `match` on a computed value -/

/-- A `match` on a value of type `Bool` computed from a draw of type `ℕ`. The draw is fixed, rather
than the `Bool`, whose measurability `fun_prop` does not prove. -/
noncomputable def shiftIfZero (c : ℝ) : Measure ℝ := rdo
  let n ← binomial (m := Measure) 3 (1 / 2 : ℝ)
  match decide (n = 0) with
  | true => return c
  | false => return c + n

example : Measurable shiftIfZero := by rdo_measurable

/-- A `match` on an `if` that reads a draw. The `Decidable` instance of the `if` reads the draw
too. -/
noncomputable def shiftIfNonzero (c : ℝ) : Measure ℝ := rdo
  let n ← binomial (m := Measure) 3 (1 / 2 : ℝ)
  match (if n = 0 then none else some n) with
  | some k => return c + k
  | none => return c

example : Measurable shiftIfNonzero := by rdo_measurable

/-- A `match` on a value of type `Option ℕ` computed from a real number. -/
noncomputable def shiftIfPos (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  match (if 0 < x then some 1 else none : Option ℕ) with
  | some k => return x + k
  | none => return x

example : Measurable shiftIfPos := by rdo_measurable

/-- A `match` on a value of type `Bool` computed from a real number: the measurability of this value
is handed back. -/
example : Measurable fun c : ℝ ↦ (rdo
    let x ← gaussianReal c 1
    match decide (x < 0) with
    | true => return -x
    | false => return x : Measure ℝ) := by
  rdo_measurable
  guard_target =ₛ Measurable fun p : ℝ × ℝ ↦ decide (p.2 < 0)
  refine measurable_to_bool ?_
  simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
  exact measurableSet_lt measurable_snd measurable_const

/-- A type without a `MeasurableSpace`. -/
inductive Color
  | red
  | blue

/-- A `match` on a value of type `Color` computed from a draw. -/
noncomputable def shiftByColor (c : ℝ) : Measure ℝ := rdo
  let n ← binomial (m := Measure) 3 (1 / 2 : ℝ)
  match (if n = 0 then Color.red else Color.blue) with
  | .red => return c
  | .blue => gaussianReal (c + n) 1

example : Measurable shiftByColor := by rdo_measurable

/-- A `match` on a value of type `Color` computed from the countable component of the argument. -/
noncomputable def pickByPair (p : ℕ × ℝ) : Measure ℝ := rdo
  match (if p.1 = 0 then Color.red else Color.blue) with
  | .red => gaussianReal p.2 1
  | .blue => gaussianReal 0 1

example : Measurable pickByPair := by rdo_measurable

/-- The color of a pair of natural numbers. -/
def colorOf (p : ℕ × ℕ) : Color :=
  if p.1 = p.2 then .red else .blue

/-- A `match` on a value of type `Color` computed from the whole argument. -/
noncomputable def pickByColorOf (p : ℕ × ℕ) : Measure ℝ := rdo
  match colorOf p with
  | .red => gaussianReal 0 1
  | .blue => gaussianReal 1 1

/-- `measurable_of_countable` proves it, since `ℕ × ℕ` is countable. -/
example : Measurable pickByColorOf := by rdo_measurable

/-- A `match` on a value of type `Option ℝ` computed from a real number. -/
noncomputable def shiftIfNeg (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal 0 1
  match (if x < 0 then some x else none) with
  | some y => return y + c
  | none => return c

-- `rdo_measurable` cannot split the `match` of `shiftIfNeg`, so it hands back the goal about
-- `shiftIfNeg`, which is the main goal: it makes no progress.
/--
error: `rdo_measurable` made no progress
-/
#guard_msgs in
example : Measurable shiftIfNeg := by rdo_measurable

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

/-- A draw in the body, from a distribution read off the argument. -/
noncomputable def walkFor (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for _ in List.range 3 rdo
    let x ← gaussianReal c 1
    s := s + x
  return s

example : Measurable walkFor := by rdo_measurable

noncomputable def walkForArray (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example : Measurable walkForArray := by rdo_measurable

noncomputable def walkForVector (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for x in #v[1, 2] rdo
    let y ← gaussianReal (c * x) 1
    s := s + y
  return s + c

example : Measurable walkForVector := by rdo_measurable

/-- A draw from `exponential`, which is a probability measure or zero depending on its mean. -/
noncomputable def waitFor (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  for _ in List.range 2 rdo
    let x ← exponential (m := Measure) c
    s := s + x
  return s

example : Measurable waitFor := by rdo_measurable

/-! ## `for h : x in xs`, whose body reads the membership of the element -/

/-- A loop over a list, whose body reads `i < 3` off `h : i ∈ List.range 3`. -/
noncomputable def walkMem (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : i in List.range 3 rdo
    let k : Fin 3 := ⟨i, List.mem_range.mp h⟩
    let x ← gaussianReal (k + c : ℝ) 1
    s := s + x
  return s

example : Measurable walkMem := by rdo_measurable

noncomputable def walkMemArray (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : x in #[(1 : ℝ), 2, 3] rdo
    let y : {y // y ∈ #[(1 : ℝ), 2, 3]} := ⟨x, h⟩
    let z ← gaussianReal (y.val + c) 1
    s := s + z
  return s

example : Measurable walkMemArray := by rdo_measurable

noncomputable def walkMemVector (c : ℝ) : Measure ℝ := rdo
  let mut s := c
  for h : x in #v[(1 : ℝ), 2, 3] rdo
    let y : {y // y ∈ #v[(1 : ℝ), 2, 3]} := ⟨x, h⟩
    let z ← gaussianReal (y.val + c) 1
    s := s + z
  return s

example : Measurable walkMemVector := by rdo_measurable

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

/-- The code after the loop reads the argument. -/
noncomputable def firstAboveOr (c : ℝ) : Measure ℝ := rdo
  for i in List.range 3 rdo
    if c < i then
      return (i : ℝ)
  return c

example : Measurable firstAboveOr := by rdo_measurable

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

/-- A draw in the body. -/
noncomputable def walkTo (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    let x ← gaussianReal 1 1
    s := s + x
  return s

example : Measurable walkTo := by rdo_measurable

/-- Code after the loop that reads the argument: the loop is finite without terminating. -/
noncomputable def countToShift (c : ℝ) : Measure ℝ := rdo
  let mut s : ℝ := 0
  while s < c rdo
    s := s + 1
  return s + c

example : Measurable countToShift := by rdo_measurable

/-! ## `rdo_subprob` -/

example (c : ℝ) : twoStep c Set.univ ≤ 1 := by rdo_subprob

/-- No termination argument is needed for a `while` loop. -/
example (c : ℝ) : walkTo c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkFor c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkForArray c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkForVector c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkMem c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkMemArray c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : walkMemVector c Set.univ ≤ 1 := by rdo_subprob

example {κ : ℝ → Measure ℝ} (hsub : ∀ c, κ c Set.univ ≤ 1) (c : ℝ) :
    (κ c >>=ₘ fun x ↦ gaussianReal (x + c) 1) Set.univ ≤ 1 := by
  rdo_subprob

/-- A family of mass at most `1` almost everywhere, by a hypothesis. -/
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ)
    (hsub : ∀ᵐ x ∂gaussianReal 0 1, κ x Set.univ ≤ 1) :
    (gaussianReal 0 1 >>=ₘ κ) Set.univ ≤ 1 := by
  rdo_subprob

-- Otherwise, the mass of the family is handed back almost everywhere.
/--
error: unsolved goals
κ : ℝ → Measure ℝ
hκ : Measurable κ
⊢ ∀ᵐ (x : ℝ) ∂gaussianReal 0 1, (κ (x + 1)) Set.univ ≤ 1
-/
#guard_msgs in
example {κ : ℝ → Measure ℝ} (hκ : Measurable κ) :
    (gaussianReal 0 1 >>=ₘ fun x ↦ κ (x + 1)) Set.univ ≤ 1 := by
  rdo_subprob

/-- A continuation that is not known to be measurable: its measurability is handed back. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → Measure ℝ)
    [∀ x, IsProbabilityMeasure (g x)] (hg : ∀ s, MeasurableSet s → Measurable fun x ↦ g x s) :
    (μ >>=ₘ g) Set.univ ≤ 1 := by
  rdo_subprob
  guard_target = Measurable g
  exact Measure.measurable_of_measurable_coe g hg

example (c : ℝ) : firstAboveOr c Set.univ ≤ 1 := by rdo_subprob

example (n : ℕ) : pickByArg n Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : shiftByCoin c Set.univ ≤ 1 := by rdo_subprob

-- `rdo_subprob` fails when it makes no progress.
/--
error: `rdo_subprob` made no progress
-/
#guard_msgs in
example : (volume : Measure ℝ) Set.univ ≤ 1 := by rdo_subprob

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

/-- A definition in the middle of a program is looked through too. -/
example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c) := by
  rdo_measurable

/-- `fun_prop` can also unfold it on the leaves. -/
example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c) := by
  rdo_measurable (fuel := 0) [layerOne, twoStep]

/-- A program proved measurable once is then used as a building block by `fun_prop`. -/
@[fun_prop]
lemma measurable_twoStep : Measurable twoStep := by rdo_measurable

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ layerOne (x + c) := by
  rdo_measurable [layerOne]

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ twoStep (x + c) := by
  rdo_measurable

/-! ## Kernels defined as structures -/

/-- A kernel whose function is a program: `rdo_measurable` proves its field `measurable'`. -/
noncomputable def shiftKernel : Kernel ℝ ℝ where
  toFun c := rdo
    let x ← gaussianReal c 1
    return x + c
  measurable' := by rdo_measurable

/-- A kernel whose function is a program defined elsewhere. -/
noncomputable def twoStepKernel : Kernel ℝ ℝ where
  toFun := twoStep
  measurable' := measurable_twoStep

/-- The coercion of `shiftKernel` to a function is looked through. -/
example : Measurable fun c ↦ shiftKernel c >>=ₘ fun x ↦ gaussianReal x 1 := by rdo_measurable

example (c : ℝ) : shiftKernel c Set.univ ≤ 1 := by rdo_subprob

example (c : ℝ) : twoStepKernel c Set.univ ≤ 1 := by rdo_subprob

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

/-- With `(attr := simp)`, `simp` also uses `measurable_shifted`. -/
@[rdo_measurable (attr := simp)]
noncomputable def shifted (c : ℝ) : Measure ℝ := rdo
  let x ← gaussianReal c 1
  return x - c

example : Measurable shifted := by simp

example : Measurable fun c ↦ gaussianReal c 1 >>=ₘ fun x ↦ driftBy 2 (x * c) := by
  rdo_measurable

/-- error: `@[rdo_measurable]` needs a program with a parameter, but `fixed` has none -/
#guard_msgs in
@[rdo_measurable]
noncomputable def fixed : Measure ℝ := gaussianReal 0 1

/--
error: `@[rdo_measurable]` applies to a program valued in `Measure`, but `notMeasure` is valued
in
  ℝ
-/
#guard_msgs (whitespace := lax) in
@[rdo_measurable]
noncomputable def notMeasure (c : ℝ) : ℝ := c

/--
error: `@[rdo_measurable]` reads the last argument of `implicitLast` as its parameter, so this
argument must be explicit
-/
#guard_msgs (whitespace := lax) in
@[rdo_measurable]
noncomputable def implicitLast {c : ℝ} : Measure ℝ := Measure.dirac c

/-- error: `@[rdo_measurable]` must be global -/
#guard_msgs in
@[local rdo_measurable]
noncomputable def localAttr (c : ℝ) : Measure ℝ := Measure.dirac c

-- When `rdo_measurable` hands back goals, the attribute reports them and adds no lemma.
/--
error: unsolved goals
S : Set ℝ
inst✝ : DecidablePred fun x ↦ x ∈ S
c : ℝ
⊢ MeasurableSet {a | a ∈ S}
-/
#guard_msgs in
@[rdo_measurable]
noncomputable def onSet (S : Set ℝ) [DecidablePred (· ∈ S)] (c : ℝ) : Measure ℝ :=
  if c ∈ S then Measure.dirac 1 else Measure.dirac 0

/-- error: Unknown identifier `measurable_onSet` -/
#guard_msgs in
#check measurable_onSet

end Test.RDoMeasurable

end
