/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure.Basic
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Constructions
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.List
public import RandomDo.Utils.Probability.Kernel.MeasurableLIntegral
public import RandomDo.Utils.Probability.Kernel.WithDensity

/-!
# Measurability of `rdo` programs

This file gives the `fun_prop` lemmas proving that an `rdo` program in the `Measure` monad depends
measurably on its parameter. Binding a family of measures is measurable when these measures are
finite, so the lemmas for `let x ← _` and for loops ask for the finiteness of what they bind.

## Main results
* `Measurable.mBind`: Binding a measurable family of finite measures with a family that is
  measurable in the parameter and in the bound variable is measurable.
* `Measurable.mForIn'_list`: A `for` loop over a list, whose initial state and body are measurable
  in the parameter and whose body is finite, is measurable in the parameter. Its body may read the
  membership of the element, as in `for h : x in xs`. `Measurable.mForIn_list` is the case of a body
  that does not.
* `Measurable.mForIn_loop`: `Measurable.mForIn_list` for a `while` or `repeat` loop.
* `Measurable.mForIn_list_comp`: The statement of `Measurable.mForIn_list` for a loop over a list
  read off the parameter. The body is then asked to be measurable jointly in the parameter and in
  the element.

## Implementation notes

The finiteness of a measure `μ` is stated as `μ univ ≠ ∞` rather than `IsFiniteMeasure μ`:
`fun_prop` hands a hypothesis whose type is a class to instance search only, never to its
discharger. Use `rdo_measurable`, whose discharger proves it.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Measurable

universe u

variable {γ : Type*} [MeasurableSpace γ] {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
  {ι σ : Type*} [MeasurableSpace σ]

/-- Binding a measurable family of finite measures with a family that is measurable in the
parameter and in the bound variable is measurable. -/
@[fun_prop]
lemma mBind {κ : γ → Measure α} (hκ : Measurable κ) (hfin : ∀ c, κ c Set.univ ≠ ∞)
    {η : γ → α → Measure β} (hη : Measurable fun p : γ × α ↦ η p.1 p.2) :
    Measurable fun c ↦ κ c >>=ₘ η c := by
  have (c : γ) : IsFiniteMeasure (κ c) := ⟨(hfin c).lt_top⟩
  have := Kernel.isSFiniteKernel_of_isFiniteMeasure ⟨κ, hκ⟩
  simp only [mBind_def]
  exact Kernel.measurable_bind ⟨κ, hκ⟩ hη

section Loops

variable {b : γ → σ} {f : γ → ι → σ → Measure (ForInStep σ)}

/-- The second half of one iteration of a loop: a case analysis on the step `done b` or
`yield b`, whose two branches are measurable in the parameter and in `b`. The continuation `η` is
left arbitrary and only asked to agree with that case analysis, so that it can be a `match`. -/
private lemma loop_step {δ : Type*} [MeasurableSpace δ] {η : γ × ForInStep σ → δ}
    {done yield : γ → σ → δ}
    (hdone : Measurable fun p : γ × σ ↦ done p.1 p.2)
    (hyield : Measurable fun p : γ × σ ↦ yield p.1 p.2)
    (hd : ∀ c b, η (c, .done b) = done c b) (hy : ∀ c b, η (c, .yield b) = yield c b) :
    Measurable η := by
  refine (measurable_snd.forInStepCasesOn (done := fun q ↦ done q.1) (yield := fun q ↦ yield q.1)
    (hdone.comp (f := fun p : (γ × ForInStep σ) × σ ↦ (p.1.1, p.2)) (by fun_prop))
    (hyield.comp (f := fun p : (γ × ForInStep σ) × σ ↦ (p.1.1, p.2)) (by fun_prop))).congr ?_
  rintro ⟨c, s⟩
  cases s with
  | done b => exact (hd c b).symm
  | yield b => exact (hy c b).symm

/-- `mForIn'_list`, with the initial state of the loop as a second parameter. -/
private lemma mForIn'_list_state {as : List ι}
    {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun p : γ × σ ↦ mForIn' (m := Measure) as p.2 (f p.1) := by
  induction as with
  | nil =>
    simp only [List.mForIn'_nil]
    fun_prop
  | cons a as ih =>
    simp only [List.mForIn'_cons]
    refine Measurable.mBind (hf a List.mem_cons_self)
      (fun p ↦ hfin a List.mem_cons_self p.1 p.2) ?_
    refine loop_step (done := fun _ b ↦ mPure b)
      (yield := fun p b ↦
        mForIn' (m := Measure) as b fun a' h ↦ f p.1 a' (List.mem_cons_of_mem a h))
      (by fun_prop) ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact (ih (fun a' h ↦ hf a' (List.mem_cons_of_mem a h))
      fun a' h ↦ hfin a' (List.mem_cons_of_mem a h)).comp
      (f := fun q : (γ × σ) × σ ↦ (q.1.1, q.2)) (by fun_prop)

/-- A `for` loop over a list, whose body reads the membership of the element, is measurable in the
parameter when its initial state and body are measurable in the parameter and its body is finite. -/
@[fun_prop]
lemma mForIn'_list {as : List ι} {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn' (m := Measure) as (b c) (f c) :=
  (mForIn'_list_state hf hfin).comp (f := fun c ↦ (c, b c)) (measurable_id.prodMk hb)

@[fun_prop]
lemma mForIn'_array {as : Array ι} {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn' (m := Measure) as (b c) (f c) := by
  have := mForIn'_list (as := as.toList) (f := fun c a h ↦ f c a (Array.mem_toList_iff.mp h)) hb
    (fun a _ ↦ hf a _) fun a _ ↦ hfin a _
  simpa only [Array.mForIn'_toList] using this

@[fun_prop]
lemma mForIn'_vector {n : ℕ} {as : Vector ι n}
    {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn' (m := Measure) as (b c) (f c) :=
  mForIn'_array (as := as.toArray) (f := fun c a h ↦ f c a ((Vector.mem_toArray_iff a as).mp h)) hb
    (fun a _ ↦ hf a _) fun a _ ↦ hfin a _

/-- A `for` loop over a list, whose initial state and body are measurable in the parameter and
whose body is finite, is measurable in the parameter. -/
@[fun_prop]
lemma mForIn_list {as : List ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) :=
  mForIn'_list (f := fun c a _ ↦ f c a) hb hf hfin

@[fun_prop]
lemma mForIn_array {as : Array ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) :=
  mForIn'_array (f := fun c a _ ↦ f c a) hb hf hfin

@[fun_prop]
lemma mForIn_vector {n : ℕ} {as : Vector ι n} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) :=
  mForIn'_vector (f := fun c a _ ↦ f c a) hb hf hfin

/-- `Measure.loopExit` is measurable jointly in the parameter of the body and in the initial state
of the loop. -/
private lemma loopExit_state {g : γ → σ → Measure (ForInStep σ)}
    (hg : Measurable fun p : γ × σ ↦ g p.1 p.2) (hfin : ∀ c s, g c s Set.univ ≠ ∞) (n : ℕ) :
    Measurable fun p : γ × σ ↦ Measure.loopExit (g p.1) n p.2 := by
  induction n with
  | zero =>
    simp only [Measure.loopExit_zero]
    refine Measurable.mBind hg (fun p ↦ hfin p.1 p.2) ?_
    exact loop_step (done := fun _ b ↦ mPure b) (yield := fun _ _ ↦ 0) (by fun_prop)
      measurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  | succ n ih =>
    have h (c : γ) : Measurable (g c) := hg.comp (measurable_const.prodMk measurable_id)
    simp only [fun c ↦ Measure.loopExit_succ (h c)]
    refine Measurable.mBind hg (fun p ↦ hfin p.1 p.2) ?_
    exact loop_step (done := fun _ _ ↦ 0) (yield := fun q b ↦ Measure.loopExit (g q.1) n b)
      measurable_const (ih.comp (f := fun q : (γ × σ) × σ ↦ (q.1.1, q.2)) (by fun_prop))
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- A `while` or `repeat` loop, whose initial state and body are measurable in the parameter and
whose body is finite, is measurable in the parameter. -/
@[fun_prop]
lemma mForIn_loop {f : γ → Unit → σ → Measure (ForInStep σ)} (hb : Measurable b)
    (hf : Measurable fun p : γ × σ ↦ f p.1 () p.2) (hfin : ∀ c s, f c () s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) Lean.Loop.mk (b c) (f c) := by
  simp only [Measure.mForIn_eq_loop, Measure.loop]
  refine Measure.measurable_sum.comp (Measurable.of_eval fun n ↦ ?_)
  exact (loopExit_state hf hfin n).comp (f := fun c ↦ (c, b c)) (measurable_id.prodMk hb)

section VaryingCollection

variable [MeasurableSpace ι]

/-- A `for` loop over a list read off the parameter is measurable in the parameter, when its body
is measurable jointly in the parameter and in the element, and finite. -/
@[fun_prop]
lemma mForIn_list_comp {as : γ → List ι} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) := by
  have : Measurable fun q : (γ × σ) × List ι ↦ mForIn (m := Measure) q.2 q.1.2 (f q.1.1) := by
    refine measurable_of_prodList fun n ↦ ?_
    simp only [List.ofFn_eq_map, List.mForIn_map]
    exact Measurable.mForIn_list (by fun_prop) (fun i _ ↦ hf.comp
      (f := fun p : ((γ × σ) × (Fin n → ι)) × σ ↦ ((p.1.1.1, p.1.2 i), p.2)) (by fun_prop))
      fun _ _ _ _ ↦ hfin _ _ _
  exact this.comp (f := fun c ↦ ((c, b c), as c)) (by fun_prop)

@[fun_prop]
lemma mForIn_array_comp {as : γ → Array ι} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) := by
  simp_rw [← Array.mForIn_toList]
  exact mForIn_list_comp (measurable_toList.comp has) hb hf hfin

@[fun_prop]
lemma mForIn_vector_comp {n : ℕ} {as : γ → Vector ι n} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) :=
  mForIn_array_comp (by fun_prop) hb hf hfin

end VaryingCollection

end Loops

end Measurable
