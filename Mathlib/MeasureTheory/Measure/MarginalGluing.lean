/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.ConditionalProduct
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Gluing finite measures on finite scopes

A joint finite measure on overlapping dependent tuples with a countable measurable
separator exists exactly when local measures agree on the intersection. By induction this
gives exact joint marginals for a running-intersection order of countable coordinate spaces.
This is the classical acyclic marginal problem, including null separator fibers.
-/

public section

open Finset

namespace MeasureTheory.FiniteMeasure

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]

private def mergeTuple (S T : Finset V)
    (uv : ((i : S) → A i) × ((i : T) → A i)) : (i : ↥(S ∪ T)) → A i :=
  fun x ↦ if hx : x.val ∈ S then uv.1 ⟨x.val, hx⟩
    else uv.2 ⟨x.val, (mem_union.1 x.property).resolve_left hx⟩

private theorem measurable_mergeTuple (S T : Finset V) :
    Measurable (mergeTuple (A := A) S T) := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x.val ∈ S
  · simpa [mergeTuple, hx, Function.comp_def] using
      (measurable_pi_apply ⟨x.val, hx⟩).comp
        (measurable_fst : Measurable (Prod.fst : ((i : S) → A i) × ((i : T) → A i) → _))
  · simpa [mergeTuple, hx, Function.comp_def] using
      (measurable_pi_apply ⟨x.val, (mem_union.1 x.property).resolve_left hx⟩).comp
        (measurable_snd : Measurable (Prod.snd : ((i : S) → A i) × ((i : T) → A i) → _))

omit [∀ i, MeasurableSpace (A i)] in
private theorem mergeTuple_left (S T : Finset V)
    (uv : ((i : S) → A i) × ((i : T) → A i)) :
    restrict₂ subset_union_left (mergeTuple S T uv) = uv.1 := by
  funext x
  simp [restrict₂, mergeTuple, x.property]

omit [∀ i, MeasurableSpace (A i)] in
private theorem mergeTuple_right (S T : Finset V)
    (uv : ((i : S) → A i) × ((i : T) → A i))
    (h : restrict₂ (π := A) (s := S ∩ T) inter_subset_left uv.1 =
      restrict₂ (π := A) inter_subset_right uv.2) :
    restrict₂ subset_union_right (mergeTuple S T uv) = uv.2 := by
  funext x
  change (if hx : x.val ∈ S then uv.1 ⟨x.val, hx⟩ else uv.2 ⟨x.val, _⟩) = uv.2 x
  split
  · rename_i hx
    exact congrFun h ⟨x.val, mem_inter.2 ⟨hx, x.property⟩⟩
  · rfl

omit [DecidableEq V] in
private theorem map_restrict₂_restrict₂ {S T U : Finset V}
    (μ : FiniteMeasure ((i : U) → A i)) (hST : S ⊆ T) (hTU : T ⊆ U) :
    (μ.map (restrict₂ hTU)).map (restrict₂ hST) = μ.map (restrict₂ (hST.trans hTU)) := by
  apply toMeasure_injective
  simp only [toMeasure_map]
  rw [Measure.map_map (measurable_restrict₂ _) (measurable_restrict₂ _),
    restrict₂_comp_restrict₂]

/-- Two local laws have an exact joint law on their union if and only if they agree on
their intersection. -/
theorem exists_map_restrict₂_union_iff (S T : Finset V)
    [Countable ((i : ↥(S ∩ T)) → A i)]
    [MeasurableSingletonClass ((i : ↥(S ∩ T)) → A i)]
    (p : FiniteMeasure ((i : S) → A i)) (q : FiniteMeasure ((i : T) → A i)) :
    (∃ r : FiniteMeasure ((i : ↥(S ∪ T)) → A i),
      r.map (restrict₂ subset_union_left) = p ∧
      r.map (restrict₂ subset_union_right) = q) ↔
      p.map (restrict₂ (π := A) inter_subset_left) =
      q.map (restrict₂ (π := A) inter_subset_right) := by
  constructor
  · rintro ⟨r, hp, hq⟩
    rw [← hp, ← hq, map_restrict₂_restrict₂, map_restrict₂_restrict₂]
  · intro h
    let f := restrict₂ (π := A) (s := S ∩ T) (t := S) inter_subset_left
    let g := restrict₂ (π := A) (s := S ∩ T) (t := T) inter_subset_right
    have hf : Measurable f := measurable_restrict₂ _
    have hg : Measurable g := measurable_restrict₂ _
    have h' : (p : Measure ((i : S) → A i)).map f = (q : Measure ((i : T) → A i)).map g :=
      congrArg (fun d : FiniteMeasure ((i : ↥(S ∩ T)) → A i) ↦ d.toMeasure) h
    obtain ⟨ρ, hp, hq, he⟩ := (Measure.exists_coupling_iff_map_eq_of_countable
      p.toMeasure q.toMeasure hf hg).2 h'
    have : IsFiniteMeasure (ρ.map Prod.fst) := by rw [hp]; infer_instance
    have : IsFiniteMeasure ρ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
    let j : FiniteMeasure (((i : S) → A i) × ((i : T) → A i)) := ⟨ρ, inferInstance⟩
    refine ⟨j.map (mergeTuple S T), ?_, ?_⟩
    · apply toMeasure_injective
      change ((ρ.map (mergeTuple S T)).map (restrict₂ subset_union_left)) = p.toMeasure
      rw [Measure.map_map (measurable_restrict₂ _) (measurable_mergeTuple S T), ← hp]
      apply Measure.map_congr
      exact Filter.Eventually.of_forall (mergeTuple_left S T)
    · apply toMeasure_injective
      change ((ρ.map (mergeTuple S T)).map (restrict₂ subset_union_right)) = q.toMeasure
      rw [Measure.map_map (measurable_restrict₂ _) (measurable_mergeTuple S T), ← hq]
      apply Measure.map_congr
      exact he.mono fun uv huv ↦ mergeTuple_right S T uv huv

/-- A local finite measure on a finite set of dependent coordinates. -/
structure ScopeLaw (V : Type*) (A : V → Type*) [∀ i, MeasurableSpace (A i)] where
  /-- The variable scope. -/
  scope : Finset V
  /-- The finite measure on tuples on the scope. -/
  law : FiniteMeasure ((i : scope) → A i)

namespace ScopeLaw

/-- The cumulative scope of a list of local laws. -/
def unionScopes : List (ScopeLaw V A) → Finset V
  | [] => ∅
  | r :: L => r.scope ∪ unionScopes L

theorem mem_unionScopes (L : List (ScopeLaw V A)) (x : V) :
    x ∈ unionScopes L ↔ ∃ r ∈ L, x ∈ r.scope := by
  induction L with
  | nil => simp [unionScopes]
  | cons r L ih =>
    rw [unionScopes, mem_union, ih]
    constructor
    · rintro (hr | ⟨s, hs, hx⟩)
      · exact ⟨r, List.mem_cons_self, hr⟩
      · exact ⟨s, List.mem_cons_of_mem r hs, hx⟩
    · rintro ⟨s, hs, hx⟩
      rcases List.mem_cons.1 hs with h | h
      · subst s
        exact Or.inl hx
      · exact Or.inr ⟨s, h, hx⟩

theorem scope_subset_union {L : List (ScopeLaw V A)} {r : ScopeLaw V A} (hr : r ∈ L) :
    r.scope ⊆ unionScopes L := by
  intro x hx
  exact (mem_unionScopes L x).2 ⟨r, hr, hx⟩

/-- An order stored in reverse insertion order: each new scope has an earlier parent
containing every variable shared with the old union, and the two local laws agree on their
whole separator. -/
inductive RunningIntersection : List (ScopeLaw V A) → Prop
  | nil : RunningIntersection []
  | singleton (r : ScopeLaw V A) : RunningIntersection [r]
  | insert {r p : ScopeLaw V A} {L : List (ScopeLaw V A)}
      (old : RunningIntersection L) (parent : p ∈ L)
      (edge : r.law.map (restrict₂ (π := A) (s := r.scope ∩ p.scope) inter_subset_left) =
        p.law.map (restrict₂ (π := A) inter_subset_right))
      (running : r.scope ∩ unionScopes L ⊆ p.scope) :
      RunningIntersection (r :: L)

/-- Each original law is an exact marginal of the joint law. -/
def ExactMarginals (L : List (ScopeLaw V A))
    (q : FiniteMeasure ((i : unionScopes L) → A i)) : Prop :=
  ∀ r (hr : r ∈ L), q.map (restrict₂ (π := A) (scope_subset_union hr)) = r.law

/-- Read an individual restriction from an exact marginal witness. -/
theorem ExactMarginals.map_eq {L : List (ScopeLaw V A)}
    {q : FiniteMeasure ((i : unionScopes L) → A i)}
    (h : ExactMarginals L q) (r : ScopeLaw V A) (hr : r ∈ L) :
    q.map (restrict₂ (π := A) (scope_subset_union hr)) = r.law := h r hr

private theorem cumulative_separator_agrees (r p : ScopeLaw V A) (L : List (ScopeLaw V A))
    (q : FiniteMeasure ((i : unionScopes L) → A i)) (hq : ExactMarginals L q) (hp : p ∈ L)
    (he : r.law.map (restrict₂ (π := A) (s := r.scope ∩ p.scope) inter_subset_left) =
      p.law.map (restrict₂ (π := A) inter_subset_right))
    (hrun : r.scope ∩ unionScopes L ⊆ p.scope) :
    r.law.map (restrict₂ (π := A) (s := r.scope ∩ unionScopes L) inter_subset_left) =
      q.map (restrict₂ (π := A) inter_subset_right) := by
  let C := r.scope ∩ unionScopes L
  have hsep : C ⊆ r.scope ∩ p.scope := by
    intro x hx
    exact mem_inter.2 ⟨(mem_inter.1 hx).1, hrun hx⟩
  have hm := congrArg (fun d : FiniteMeasure ((i : ↥(r.scope ∩ p.scope)) → A i) ↦
    d.map (restrict₂ (π := A) hsep)) he
  rw [map_restrict₂_restrict₂, map_restrict₂_restrict₂] at hm
  change r.law.map (restrict₂ (π := A) (s := C) inter_subset_left) =
    p.law.map (restrict₂ (π := A) hrun) at hm
  rw [← hq p hp, map_restrict₂_restrict₂] at hm
  exact hm

variable [∀ i, Countable (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- All laws of a running-intersection order are exact marginals of one joint finite measure on
the actual cumulative scope. No common positivity or finite-coordinate-carrier hypothesis
is required; coordinate carriers are countable. -/
theorem exists_exactMarginals (L : List (ScopeLaw V A)) (h : RunningIntersection L) :
    ∃ q : FiniteMeasure ((i : unionScopes L) → A i), ExactMarginals L q := by
  classical
  induction h with
  | nil =>
    exact ⟨0, by simp [ExactMarginals]⟩
  | singleton r =>
    have hu : unionScopes [r] ⊆ r.scope := by simp [unionScopes]
    refine ⟨r.law.map (restrict₂ (π := A) hu), ?_⟩
    intro s hs
    have he : s = r := by simpa using hs
    subst s
    rw [map_restrict₂_restrict₂]
    apply toMeasure_injective
    exact Measure.map_id
  | @insert r p L old hp hedge hrun ih =>
    obtain ⟨q, hq⟩ := ih
    have ha := cumulative_separator_agrees r p L q hq hp hedge hrun
    obtain ⟨w, hwR, hwL⟩ :=
      (exists_map_restrict₂_union_iff r.scope (unionScopes L) r.law q).2 ha
    refine ⟨w, ?_⟩
    intro s hs
    rcases List.mem_cons.1 hs with he | hs
    · subst s
      exact hwR
    · calc
        _ = (w.map (restrict₂ (π := A) (s := unionScopes L) subset_union_right)).map
            (restrict₂ (π := A) (scope_subset_union hs)) := by
          rw [map_restrict₂_restrict₂]
          rfl
        _ = q.map (restrict₂ (π := A) (scope_subset_union hs)) := by rw [hwL]
        _ = s.law := hq s hs

end ScopeLaw

end

end MeasureTheory.FiniteMeasure
