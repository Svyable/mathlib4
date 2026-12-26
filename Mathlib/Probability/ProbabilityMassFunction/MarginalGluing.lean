/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Finset.Pi
public import Mathlib.Probability.ProbabilityMassFunction.ConditionalProduct

/-!
# Gluing probability marginals on finite scopes

A joint law on overlapping dependent tuples exists exactly when the local laws agree on
their intersection. By induction this gives exact joint marginals for a running-intersection
order, the classical acyclic marginal problem. The conditional product construction also
handles null separator atoms, and coordinate carriers need not be finite.
-/

public section

open Finset

namespace PMF

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V]

private def mergeTuple (S T : Finset V)
    (uv : ((i : S) → A i) × ((i : T) → A i)) : (i : ↥(S ∪ T)) → A i :=
  fun x ↦ if hx : x.val ∈ S then uv.1 ⟨x.val, hx⟩
    else uv.2 ⟨x.val, (mem_union.1 x.property).resolve_left hx⟩

private theorem mergeTuple_left (S T : Finset V)
    (uv : ((i : S) → A i) × ((i : T) → A i)) :
    restrict₂ subset_union_left (mergeTuple S T uv) = uv.1 := by
  funext x
  simp [restrict₂, mergeTuple, x.property]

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

/-- Two local laws have an exact joint law on their union if and only if they agree on
their intersection. -/
theorem exists_map_restrict₂_union_iff (S T : Finset V)
    (p : PMF ((i : S) → A i)) (q : PMF ((i : T) → A i)) :
    (∃ r : PMF ((i : ↥(S ∪ T)) → A i),
      r.map (restrict₂ subset_union_left) = p ∧
      r.map (restrict₂ subset_union_right) = q) ↔
      p.map (restrict₂ (π := A) inter_subset_left) =
      q.map (restrict₂ (π := A) inter_subset_right) := by
  constructor
  · rintro ⟨r, hp, hq⟩
    rw [← hp, ← hq, map_comp, map_comp, restrict₂_comp_restrict₂,
      restrict₂_comp_restrict₂]
  · intro h
    let f := restrict₂ (π := A) (s := S ∩ T) (t := S) inter_subset_left
    let g := restrict₂ (π := A) (s := S ∩ T) (t := T) inter_subset_right
    let j := conditionalProduct p q f g h
    refine ⟨j.map (mergeTuple S T), ?_, ?_⟩
    · rw [map_comp, ← map_fst_conditionalProduct p q f g h]
      exact map_eq_of_eq_on_support j fun uv _ ↦ mergeTuple_left S T uv
    · rw [map_comp, ← map_snd_conditionalProduct p q f g h]
      exact map_eq_of_eq_on_support j fun uv huv ↦
        mergeTuple_right S T uv (eq_of_mem_support_conditionalProduct p q f g h huv)

/-- A local probability law on a finite set of dependent coordinates. -/
structure ScopeLaw (V : Type*) (A : V → Type*) where
  /-- The variable scope. -/
  scope : Finset V
  /-- The distribution on tuples on the scope. -/
  law : PMF ((i : scope) → A i)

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
    (q : PMF ((i : unionScopes L) → A i)) : Prop :=
  ∀ r (hr : r ∈ L), q.map (restrict₂ (π := A) (scope_subset_union hr)) = r.law

private theorem cumulative_separator_agrees (r p : ScopeLaw V A) (L : List (ScopeLaw V A))
    (q : PMF ((i : unionScopes L) → A i)) (hq : ExactMarginals L q) (hp : p ∈ L)
    (he : r.law.map (restrict₂ (π := A) (s := r.scope ∩ p.scope) inter_subset_left) =
      p.law.map (restrict₂ (π := A) inter_subset_right))
    (hrun : r.scope ∩ unionScopes L ⊆ p.scope) :
    r.law.map (restrict₂ (π := A) (s := r.scope ∩ unionScopes L) inter_subset_left) =
      q.map (restrict₂ (π := A) inter_subset_right) := by
  let C := r.scope ∩ unionScopes L
  have hsep : C ⊆ r.scope ∩ p.scope := by
    intro x hx
    exact mem_inter.2 ⟨(mem_inter.1 hx).1, hrun hx⟩
  have hm := congrArg (fun d : PMF ((i : ↥(r.scope ∩ p.scope)) → A i) ↦
    d.map (restrict₂ (π := A) hsep)) he
  rw [map_comp, map_comp] at hm
  change r.law.map (restrict₂ (π := A) (s := C) inter_subset_left) =
    p.law.map (restrict₂ (π := A) hrun) at hm
  rw [← hq p hp, map_comp] at hm
  exact hm

/-- All laws of a running-intersection order are exact marginals of one joint PMF on
the actual cumulative scope. No common positivity or finite-coordinate-carrier hypothesis
is required. -/
theorem exists_exactMarginals (L : List (ScopeLaw V A)) (h : RunningIntersection L) :
    ∃ q : PMF ((i : unionScopes L) → A i), ExactMarginals L q := by
  classical
  induction h with
  | nil =>
    let u : (i : unionScopes ([] : List (ScopeLaw V A))) → A i := fun x ↦
      False.elim (by simpa [unionScopes] using x.property)
    exact ⟨PMF.pure u, by simp [ExactMarginals]⟩
  | singleton r =>
    have hu : unionScopes [r] ⊆ r.scope := by simp [unionScopes]
    refine ⟨r.law.map (restrict₂ (π := A) hu), ?_⟩
    intro s hs
    have he : s = r := by simpa using hs
    subst s
    rw [map_comp]
    exact (show r.law.map id = r.law from map_id _)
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
          rw [map_comp]
          rfl
        _ = q.map (restrict₂ (π := A) (scope_subset_union hs)) := by rw [hwL]
        _ = s.law := hq s hs

end ScopeLaw

end

end PMF
