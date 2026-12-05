/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure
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
* `Measurable.forInList`: A `for` loop over a list, whose initial state and body are measurable in
  the parameter and whose body is finite, is measurable in the parameter.
* `Measurable.forInList_comp`: The same statement for a loop over a list read off the parameter.
  The body is then asked to be measurable jointly in the parameter and in the element.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Measurable

universe u

variable {γ : Type*} [MeasurableSpace γ] {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
  {ι σ : Type*} [MeasurableSpace σ]

/-- Binding a measurable family of finite measures with a family that is measurable in the
parameter and in the bound variable is measurable. -/
@[fun_prop]
lemma mBind {κ : γ → Measure α} (hκ : Measurable κ) (hfin : ∀ c, IsFiniteMeasure (κ c))
    {η : γ → α → Measure β} (hη : Measurable fun p : γ × α ↦ η p.1 p.2) :
    Measurable fun c ↦ κ c >>=ₘ η c := by
  have := Kernel.isSFiniteKernel_of_isFiniteMeasure ⟨κ, hκ⟩
  simp only [mBind_def]
  exact Kernel.measurable_bind ⟨κ, hκ⟩ hη

section Loops

variable {b : γ → σ} {f : γ → ι → σ → Measure (ForInStep σ)}

/-- The second half of one iteration of a `for` loop: on `done b` the loop stops there and hands
back `b`, on `yield b` it carries on with `rest`. The continuation `η` is left arbitrary and only
asked to agree with that case analysis, so that it can be the `match` of `List.mForIn_cons`. -/
private lemma loop_tail {η : γ × ForInStep σ → Measure σ} {rest : γ → σ → Measure σ}
    (hrest : Measurable fun p : γ × σ ↦ rest p.1 p.2)
    (hdone : ∀ c b, η (c, .done b) = mPure b) (hyield : ∀ c b, η (c, .yield b) = rest c b) :
    Measurable η := by
  refine (measurable_snd.forInStepCasesOn (done := fun _ b ↦ (mPure b : Measure σ))
    (yield := fun q ↦ rest q.1) (by fun_prop)
    (hrest.comp (f := fun p : (γ × ForInStep σ) × σ ↦ (p.1.1, p.2)) (by fun_prop))).congr ?_
  rintro ⟨c, s⟩
  cases s with
  | done b => exact (hdone c b).symm
  | yield b => exact (hyield c b).symm

/-- `forInList`, with the initial state of the loop as a second parameter. -/
private lemma forInList_state {as : List ι}
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, IsFiniteMeasure (f c a s)) :
    Measurable fun p : γ × σ ↦ mForIn (m := Measure) as p.2 (f p.1) := by
  induction as with
  | nil =>
    simp only [List.mForIn_nil]
    fun_prop
  | cons a as ih =>
    simp only [List.mForIn_cons]
    refine Measurable.mBind (hf a List.mem_cons_self)
      (fun p ↦ hfin a List.mem_cons_self p.1 p.2) ?_
    refine loop_tail (rest := fun p b ↦ mForIn (m := Measure) as b (f p.1)) ?_
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact (ih (fun a ha ↦ hf a (List.mem_cons_of_mem _ ha))
      fun a ha ↦ hfin a (List.mem_cons_of_mem _ ha)).comp
      (f := fun q : (γ × σ) × σ ↦ (q.1.1, q.2)) (by fun_prop)

/-- A `for` loop over a list, whose initial state and body are measurable in the parameter and
whose body is finite, is measurable in the parameter. -/
@[fun_prop]
lemma forInList {as : List ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) :=
  (forInList_state hf hfin).comp (f := fun c ↦ (c, b c)) (measurable_id.prodMk hb)

@[fun_prop]
lemma forInArray {as : Array ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) := by
  simp_rw [← Array.mForIn_toList]
  exact hb.forInList (fun a ha ↦ hf a (Array.mem_toList_iff.mp ha))
    fun a ha ↦ hfin a (Array.mem_toList_iff.mp ha)

@[fun_prop]
lemma forInVector {n : ℕ} {as : Vector ι n} (hb : Measurable b)
    (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) as (b c) (f c) :=
  hb.forInArray (fun a h ↦ hf a (by simpa using h)) fun a h ↦ hfin a (by simpa using h)

section VaryingCollection

variable [MeasurableSpace ι]

/-- A `for` loop over a list read off the parameter is measurable in the parameter, when its body
is measurable jointly in the parameter and in the element, and finite. -/
@[fun_prop]
lemma forInList_comp {as : γ → List ι} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) := by
  have : Measurable fun q : (γ × σ) × List ι ↦ mForIn (m := Measure) q.2 q.1.2 (f q.1.1) := by
    refine measurable_of_prodList fun n ↦ ?_
    simp only [List.ofFn_eq_map, List.mForIn_map]
    exact Measurable.forInList (by fun_prop) (fun i _ ↦ hf.comp
      (f := fun p : ((γ × σ) × (Fin n → ι)) × σ ↦ ((p.1.1.1, p.1.2 i), p.2)) (by fun_prop))
      fun _ _ _ _ ↦ hfin _ _ _
  exact this.comp (f := fun c ↦ ((c, b c), as c)) (by fun_prop)

@[fun_prop]
lemma forInArray_comp {as : γ → Array ι} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) := by
  simp_rw [← Array.mForIn_toList]
  exact forInList_comp (measurable_toList.comp has) hb hf hfin

@[fun_prop]
lemma forInVector_comp {n : ℕ} {as : γ → Vector ι n} (has : Measurable as) (hb : Measurable b)
    (hf : Measurable fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2)
    (hfin : ∀ c a s, IsFiniteMeasure (f c a s)) :
    Measurable fun c ↦ mForIn (m := Measure) (as c) (b c) (f c) :=
  forInArray_comp (by fun_prop) hb hf hfin

end VaryingCollection

end Loops

end Measurable
