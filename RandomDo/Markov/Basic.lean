/-
Copyright (c) 2026 Gaëtan Serré. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gaëtan Serré
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import RandomDo.Markov.Defs
public import RandomDo.MeasurableSpaceMonad.ForInInstances.Array
public import RandomDo.MeasurableSpaceMonad.Instances.Measure
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.List
public import RandomDo.Utils.MeasureTheory.MeasurableSpace.Option
public import RandomDo.Utils.Probability.Distributions.Bernoulli
public import RandomDo.Utils.Probability.Kernel.MeasurableLIntegral

/-!
# Markov property of `rdo` programs

This file contains lemmas about the Markov property of `rdo` programs, i.e. measurability and
probability measure conditions. The purpose of this file is to propagate the `IsMarkov` property
through the constructs of the `rdo` language, allowing the `is_markov` tactic to automatically
verify that a given `rdo` program is Markovian or to reduce the proof of the Markov property of a
complex program to the Markov property/measurability of its underlying mathematical components.

## Main results
There is one lemma per construct of the `rdo` language. The main ones are:
* `mBind`: Binding a Markov kernel `κ` with a family `η` that is Markovian in the parameter and in
  the bound variable is Markovian in the parameter.
* `forInList`: A `for` loop over a list, whose initial state depends measurably on the parameter and
  whose body is Markovian in the parameter and in the state, is Markovian in the parameter.
* `forInList_comp`: The same statement for a loop over a list the program takes as an argument. The
  body is then asked to be Markovian jointly in the parameter and in the element.
* `breakRunK`: The case analysis a program performs after a loop that returns early, on the `Option`
  slot holding the returned value, is Markovian as soon as both of its branches are.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IsMarkov

universe u v

variable {γ : Type*} [MeasurableSpace γ] {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
  {ι : Type*} {σ : Type v} [MeasurableSpace σ]

lemma mPure_comp {g : γ → α} (hg : Measurable g) : IsMarkov fun c ↦ (mPure (g c) : Measure α) := by
  refine ⟨Measure.measurable_dirac.comp hg, ?_⟩
  · intro c
    simp only [mPure_def]
    infer_instance

lemma mBind {κ : γ → Measure α} (hκ : IsMarkov κ) {η : γ → α → Measure β}
    (hη : IsMarkov fun p : γ × α ↦ η p.1 p.2) : IsMarkov fun c ↦ κ c >>=ₘ η c := by
  have hη' : Measurable η.uncurry := hη.measurable
  simp only [mBind_def]
  refine ⟨(toKernel κ).measurable_bind hη', fun c ↦ ?_⟩
  have := hκ.isProbabilityMeasure c
  exact isProbabilityMeasure_bind hη'.of_uncurry_left.aemeasurable
    (.of_forall fun a ↦ hη.isProbabilityMeasure (c, a))

lemma gaussianReal {m : γ → ℝ} {v : γ → NNReal} (hm : Measurable m) (hv : Measurable v) :
    IsMarkov fun c ↦ ProbabilityTheory.gaussianReal (m c) (v c) :=
  ⟨ProbabilityTheory.measurable_gaussianReal.comp (hm.prodMk hv), fun _ ↦ inferInstance⟩

lemma bernoulliMeasure {x y : γ → α} {p : γ → unitInterval} (hx : Measurable x)
    (hy : Measurable y) (hp : Measurable p) :
    IsMarkov fun c ↦ ProbabilityTheory.bernoulliMeasure (x c) (y c) (p c) :=
  ⟨by fun_prop, fun _ ↦ inferInstance⟩

lemma comp {κ : γ → Measure α} (hκ : IsMarkov κ) {g : σ → γ} (hg : Measurable g) :
    IsMarkov fun c ↦ κ (g c) := ⟨hκ.measurable.comp hg, fun _ ↦ hκ.isProbabilityMeasure _⟩

lemma ite {p : γ → Prop} [DecidablePred p] (hp : Measurable p)
    {κ η : γ → Measure α} (hκ : IsMarkov κ) (hη : IsMarkov η) :
    IsMarkov fun c ↦ if p c then κ c else η c := by
  refine ⟨hκ.measurable.ite hp.setOf hη.measurable, fun c ↦ ?_⟩
  by_cases h : p c
  · simpa [h] using hκ.isProbabilityMeasure c
  · simpa [h] using hη.isProbabilityMeasure c

lemma dite {p : γ → Prop} [inst : DecidablePred p] (hp : Measurable p)
    {κ : {c // p c} → Measure α} (hκ : IsMarkov κ)
    {η : {c // ¬ p c} → Measure α} (hη : IsMarkov η) :
    IsMarkov fun c ↦ if h : p c then κ ⟨c, h⟩ else η ⟨c, h⟩ := by
  refine ⟨.dite (s := {c | p c}) hκ.measurable hη.measurable hp.setOf, fun c ↦ ?_⟩
  by_cases h : p c
  · simpa [h] using hκ.isProbabilityMeasure _
  · simpa [h] using hη.isProbabilityMeasure _

lemma forInStepCasesOn {done yield : γ → σ → Measure β}
    (h_done : IsMarkov fun p : γ × σ ↦ done p.1 p.2)
    (h_yield : IsMarkov fun p : γ × σ ↦ yield p.1 p.2) :
    IsMarkov fun q : γ × ForInStep σ ↦
      ForInStep.casesOn (motive := fun _ ↦ Measure β) q.2 (done q.1) (yield q.1) := by
  refine ⟨by fun_prop, ?_⟩
  rintro ⟨c, s⟩
  cases s with
  | done b => exact h_done.isProbabilityMeasure (c, b)
  | yield b => exact h_yield.isProbabilityMeasure (c, b)

section Loops

variable {b : γ → σ} {f : γ → ι → σ → Measure (ForInStep σ)}

/-- The second half of one iteration of a `for` loop: on `done b` the loop stops there and hands
back `b`, on `yield b` it carries on with `rest`. The continuation `η` is left arbitrary and only
asked to agree with that case analysis, so that it can be the `match` of `List.mForIn_cons`. -/
private lemma loop_tail {η : γ × ForInStep σ → Measure σ} {rest : γ → σ → Measure σ}
    (hrest : IsMarkov fun p : γ × σ ↦ rest p.1 p.2)
    (hdone : ∀ c b, η (c, .done b) = mPure b) (hyield : ∀ c b, η (c, .yield b) = rest c b) :
    IsMarkov η := by
  refine IsMarkov.congr (hη := forInStepCasesOn (done := fun _ b ↦ (mPure b : Measure σ))
    (yield := rest) (mPure_comp measurable_snd) hrest) ?_
  rintro ⟨c, s⟩
  cases s with
  | done b => exact hdone c b
  | yield b => exact hyield c b

/-- `forInList`, with the initial state of the loop as a second parameter. -/
private lemma forInList_state {as : List ι} (hf : ∀ a ∈ as, IsMarkov fun p : γ × σ ↦ f p.1 a p.2) :
    IsMarkov fun p : γ × σ ↦ MeasurableSpaceForIn.mForIn (m := Measure) as p.2 (f p.1) := by
  induction as with
  | nil =>
    simpa only [List.mForIn_nil] using mPure_comp (γ := γ × σ) measurable_snd
  | cons a as ih =>
    simp only [List.mForIn_cons]
    refine mBind (hf a List.mem_cons_self) ?_
    refine loop_tail (rest := fun p b ↦ MeasurableSpaceForIn.mForIn (m := Measure) as b (f p.1))
      ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    exact (ih fun a ha ↦ hf a (List.mem_cons_of_mem _ ha)).comp
      (g := fun q : (γ × σ) × σ ↦ (q.1.1, q.2)) (by fun_prop)

lemma forInList {as : List ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, IsMarkov fun p : γ × σ ↦ f p.1 a p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) as (b c) (f c) :=
  (forInList_state hf).comp (g := fun c ↦ (c, b c)) (measurable_id.prodMk hb)

lemma forInArray {as : Array ι} (hb : Measurable b)
    (hf : ∀ a ∈ as, IsMarkov fun p : γ × σ ↦ f p.1 a p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) as (b c) (f c) := by
  simp_rw [← Array.mForIn_toList]
  exact forInList hb fun a ha ↦ hf a (Array.mem_toList_iff.mp ha)

lemma forInVector {n : ℕ} {as : Vector ι n} (hb : Measurable b)
    (hf : ∀ a ∈ as, IsMarkov fun p : γ × σ ↦ f p.1 a p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) as (b c) (f c) :=
  forInArray hb fun a h ↦ hf a (by simpa using h)

section VaryingCollection

variable [MeasurableSpace ι]

/-- A family of measures indexed by a list is Markov as soon as it is Markov on every stratum. -/
private lemma of_prodList {δ : Type*} [MeasurableSpace δ] {κ : δ × List ι → Measure σ}
    (h : ∀ n, IsMarkov fun q : δ × (Fin n → ι) ↦ κ (q.1, List.ofFn q.2)) : IsMarkov κ := by
  refine ⟨measurable_of_prodList fun n ↦ (h n).measurable, ?_⟩
  rintro ⟨d, l⟩
  simpa only [List.ofFn_get] using (h l.length).isProbabilityMeasure (d, l.get)

/-- `forInList` for a list read off the parameter, as in a program taking the list it iterates over
as an argument. The element handed to the body then varies with the parameter, so the body has to be
Markovian jointly in the two — which the fixed case does not need, and which is why the elements are
asked for a measurable structure here only. -/
lemma forInList_comp {as : γ → List ι} (has : Measurable as) (hb : Measurable b)
    (hf : IsMarkov fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) (as c) (b c) (f c) := by
  refine IsMarkov.comp ?_
    (κ := fun q : (γ × σ) × List ι ↦
      MeasurableSpaceForIn.mForIn (m := Measure) q.2 q.1.2 (f q.1.1))
    (g := fun c ↦ ((c, b c), as c)) (by fun_prop)
  refine of_prodList fun n ↦ ?_
  simp only [List.ofFn_eq_map, List.mForIn_map]
  exact forInList (by fun_prop) fun i _ ↦
    hf.comp (g := fun p : ((γ × σ) × (Fin n → ι)) × σ ↦ ((p.1.1.1, p.1.2 i), p.2)) (by fun_prop)

/-- `forInArray` for an array read off the parameter. -/
lemma forInArray_comp {as : γ → Array ι} (has : Measurable as) (hb : Measurable b)
    (hf : IsMarkov fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) (as c) (b c) (f c) := by
  simp_rw [← Array.mForIn_toList]
  exact forInList_comp (measurable_toList.comp has) hb hf

/-- `forInVector` for a vector read off the parameter. -/
lemma forInVector_comp {n : ℕ} {as : γ → Vector ι n} (has : Measurable as) (hb : Measurable b)
    (hf : IsMarkov fun p : (γ × ι) × σ ↦ f p.1.1 p.1.2 p.2) :
    IsMarkov fun c ↦ MeasurableSpaceForIn.mForIn (m := Measure) (as c) (b c) (f c) :=
  forInArray_comp (by fun_prop) hb hf

end VaryingCollection

end Loops

lemma breakRunK {o : α → Option γ} (ho : Measurable o)
    {breakK : α → Measure β} {successK : α → γ → Measure β} (h_break : IsMarkov breakK)
    (h_success : IsMarkov fun p : α × γ ↦ successK p.1 p.2) :
    IsMarkov fun a ↦ Break.runK (o a) (fun _ ↦ breakK a) (successK a) := by
  refine ⟨ho.breakRunK h_break.measurable h_success.measurable, fun a ↦ ?_⟩
  cases h : o a with
  | none => simpa [Break.runK] using h_break.isProbabilityMeasure a
  | some r => simpa [Break.runK] using h_success.isProbabilityMeasure (a, r)

end IsMarkov
