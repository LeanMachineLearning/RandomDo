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

This file provides `fun_prop` lemmas for programs in the `Measure` monad. When a parameter
occurs in both a draw and its continuation, the lemmas require the draw to have finite mass.
For a loop with a fixed body, varying the initial state needs no such assumption.

## Main results
* `Measurable.mBind`: Binding a measurable family of finite measures with a family that is
  measurable in the parameter and in the bound variable is measurable.
* `Measurable.mForIn_pure` and `Measurable.mForIn'_pure` apply to a fixed collection such as a
  list, array or vector. Both the initial state and the body may depend on the parameter.
* `Measurable.mRepeatM`: Measurability of a loop whose state and result types may differ.
  `Measurable.mForIn_loop` specializes this to `while` and `repeat` loops in `rdo`.
  When only the initial state varies, `Measurable.mForIn_loop_fixed` needs no finiteness assumption.
* `Measurable.mForIn_list_comp` also allows the list to depend on the parameter. The body
  must be measurable jointly in the parameter, the element and the state.

## Implementation notes

The finiteness of a measure `μ` is stated as `μ univ ≠ ∞` rather than `IsFiniteMeasure μ`:
`fun_prop` hands a hypothesis whose type is a class to instance search only, never to its
discharger. Use `rdo_measurable`, whose discharger proves it.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Internal ProbabilityTheory Std.Internal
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

/-- A `for` loop over a list, whose body reads the membership of the element, is measurable in the
parameter when its initial state and body are measurable in the parameter and its body is finite. -/
private lemma mForIn'_list {as : List ι} {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn' (m := Measure) as (b c) (f c) := by
  suffices h : Measurable fun p : γ × σ ↦ mForIn' (m := Measure) as p.2 (f p.1) from
    h.comp (measurable_id.prodMk hb)
  induction as with
  | nil => exact measurable_mPure.comp measurable_snd
  | cons a as ih =>
    simp only [List.mForIn'_cons]
    apply Measurable.mBind (hf a (.head ..)) (fun p ↦ hfin a (.head ..) p.1 p.2)
    apply measurable_fun_prod_forInStep
    · exact measurable_mPure.comp measurable_snd
    have htail := ih (fun a' h ↦ hf a' (.tail a h)) fun a' h ↦ hfin a' (.tail a h)
    exact htail.comp (measurable_fst.fst.prodMk measurable_snd)

variable {ρ : Type*} [ForIn Id ρ ι] {as : ρ}

/-- A loop over a fixed collection depends measurably on its parameter if its initial state
and body do and each step has finite mass. The body may use the membership proof. -/
@[fun_prop]
lemma mForIn'_pure [d : Membership ι ρ] [LawfulMemForInId ρ ι]
    [MeasurableSpaceForIn' Measure ρ ι d] [PureMeasurableSpaceForIn' Measure ρ ι]
    {f : γ → (a : ι) → a ∈ as → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : ∀ a (ha : a ∈ as), Measurable fun p : γ × σ ↦ f p.1 a ha p.2)
    (hfin : ∀ a (ha : a ∈ as) c s, f c a ha s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn' as (b c) (f c) := by
  have heq c := PureMeasurableSpaceForIn'.mForIn'_eq as (b c) (f c)
    (fun a ha ↦ (hf a ha).comp (measurable_const.prodMk measurable_id))
  simp_rw [heq]
  exact mForIn'_list hb (fun a _ ↦ hf a _) fun a _ ↦ hfin a _

variable [MeasurableSpaceForIn Measure ρ ι] [PureMeasurableSpaceForIn Measure ρ ι]

/-- A loop over a fixed collection depends measurably on its parameter if its initial state
and body do and each step has finite mass. -/
@[fun_prop]
lemma mForIn_pure
    (hb : Measurable b) (hf : ∀ a ∈ ForIn.toList as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ ForIn.toList as, ∀ c s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn as (b c) (f c) := by
  have heq c := PureMeasurableSpaceForIn.mForIn_eq as (b c) (f c)
    (fun a ha ↦ (hf a ha).comp (measurable_const.prodMk measurable_id))
  simp_rw [heq]
  exact mForIn'_list (f := fun c a _ ↦ f c a) hb hf hfin

@[fun_prop]
lemma mForIn_pure_of_mem [Membership ι ρ] [LawfulMemForInId ρ ι]
    (hb : Measurable b) (hf : ∀ a ∈ as, Measurable fun p : γ × σ ↦ f p.1 a p.2)
    (hfin : ∀ a ∈ as, ∀ c s, f c a s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn as (b c) (f c) := by
  simp only [← LawfulMemForInId.mem_toList_iff (xs := as)] at hf hfin
  exact mForIn_pure hb hf hfin

/-- The measure of results returned after exactly `n` continuations depends measurably on the
parameter if the initial state and body do and each step has finite mass. -/
@[fun_prop]
lemma repeatMExit {init : γ → α} {f : γ → α → Measure (α ⊕ β)}
    (hi : Measurable init) (hf : Measurable fun p : γ × α ↦ f p.1 p.2)
    (hfin : ∀ c a, f c a Set.univ ≠ ∞) (n : ℕ) :
    Measurable fun c ↦ Measure.repeatMExit (f c) n (init c) := by
  suffices h : Measurable fun p : γ × α ↦ Measure.repeatMExit (f p.1) n p.2 from
    h.comp (measurable_id.prodMk hi)
  induction n with
  | zero =>
    simp only [Measure.repeatMExit]
    exact Measurable.mBind hf (fun p ↦ hfin p.1 p.2) (by fun_prop)
  | succ n ih =>
    apply Measurable.mBind hf (fun p ↦ hfin p.1 p.2)
    apply measurable_fun_prod_sum
    · exact ih.comp (f := fun p : (γ × α) × α ↦ (p.1.1, p.2)) (by fun_prop)
    · exact measurable_const

/-- A loop depends measurably on its parameter if its initial state and body do, and each
step has finite mass. -/
@[fun_prop]
lemma mRepeatM [Nonempty β] {init : γ → α} {f : γ → α → Measure (α ⊕ β)} (hi : Measurable init)
    (hf : Measurable fun p : γ × α ↦ f p.1 p.2) (hfin : ∀ c a, f c a Set.univ ≠ ∞) :
    Measurable fun c ↦ mRepeatM (f c) (init c) :=
  Measure.measurable_sum.comp (Measurable.of_eval fun n ↦ hi.repeatMExit hf hfin n)

/-- For a fixed measurable loop body, the result of a `while` or `repeat` loop depends
measurably on its initial state, even if some steps have infinite mass. -/
@[fun_prop]
lemma mForIn_loop_fixed {l : Lean.Loop} {f : Unit → σ → Measure (ForInStep σ)}
    (hb : Measurable b) (hf : Measurable (f ())) :
    Measurable fun c ↦ mForIn l (b c) f :=
  (Measure.measurable_loop hf).comp hb

/-- A `while` or `repeat` loop, whose initial state and body are measurable in the parameter and
whose body is finite, is measurable in the parameter. -/
@[fun_prop]
lemma mForIn_loop {f : γ → Unit → σ → Measure (ForInStep σ)} (hb : Measurable b)
    (hf : Measurable fun p : γ × σ ↦ f p.1 () p.2) (hfin : ∀ c s, f c () s Set.univ ≠ ∞) :
    Measurable fun c ↦ mForIn (m := Measure) Lean.Loop.mk (b c) (f c) := by
  rcases isEmpty_or_nonempty γ with h | h
  · exact measurable_of_empty _
  have : Nonempty σ := h.map b
  apply Measurable.mRepeatM (f := fun c ↦ Lean.Loop.mForIn.step (f c ())) hb
  · simp only [Measure.mForIn_step_eq_map]
    exact (Measure.measurable_map _ (MeasurableEquiv.forInStepEquivSum σ).measurable).comp hf
  · simp [Measure.mForIn_step_apply_univ, hfin]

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
    exact Measurable.mForIn_pure (by fun_prop) (fun i _ ↦ hf.comp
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
