/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# First returns of permutations

Orbit segments starting in an embedded set and stopping just before the next visit are disjoint.
For finite permutations this bounds the sum of first positive return times by the ambient
cardinality. The first returns permute the labels of the embedded set.
-/

public section

open Function

variable {α ι : Type*}

/-- Orbit segments of an injective map are disjoint if no interior point is a starting point.
The endpoints at the specified times are excluded and need not themselves be starting points. -/
theorem Function.Injective.injective_iterate_sigma {f : α → α} (hf : Injective f)
    (s : ι ↪ α) (t : ι → ℕ)
    (h : ∀ i n, 0 < n → n < t i → f^[n] (s i) ∉ Set.range s) :
    Injective (fun x : Σ i, Fin (t i) => f^[x.2.val] (s x.1)) := by
  have aux {i j : ι} {a b : ℕ} (ha : a < t i)
      (e : f^[a] (s i) = f^[b] (s j)) : a ≤ b := by
    by_contra! hba
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hba
    rw [hn, Nat.add_assoc, iterate_add_apply] at e
    exact h i (n + 1) (Nat.succ_pos _) (by omega) ⟨j, ((hf.iterate b) e).symm⟩
  rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ e
  change f^[a] (s i) = f^[b] (s j) at e
  obtain rfl := le_antisymm (aux ha e) (aux hb e.symm)
  obtain rfl := s.injective ((hf.iterate a) e)
  rfl

namespace Equiv.Perm

section
variable [Finite α] (p : Perm α) (s : ι ↪ α)

private theorem exists_return (i : ι) : ∃ n : ℕ, 0 < n ∧ p^[n] (s i) ∈ Set.range s := by
  obtain ⟨n, hn, he⟩ := p.injective.mem_periodicPts (s i)
  exact ⟨n, hn, i, Eq.symm he⟩

open scoped Classical in
/-- The first positive time at which the orbit of the label reenters the range. -/
noncomputable def firstReturnTimeAlong (i : ι) : ℕ :=
  Nat.find (p.exists_return s i)

theorem firstReturnTimeAlong_pos (i : ι) : 0 < p.firstReturnTimeAlong s i := by
  classical
  exact (Nat.find_spec (p.exists_return s i)).1

theorem iterate_firstReturnTimeAlong_mem (i : ι) :
    p^[p.firstReturnTimeAlong s i] (s i) ∈ Set.range s := by
  classical
  exact (Nat.find_spec (p.exists_return s i)).2

theorem firstReturnTimeAlong_le {i : ι} {n : ℕ} (hn : 0 < n) (h : p^[n] (s i) ∈ Set.range s) :
    p.firstReturnTimeAlong s i ≤ n := by
  classical
  exact Nat.find_min' (p.exists_return s i) ⟨hn, h⟩

theorem injective_iterate_firstReturnTimeAlong :
    Injective (fun x : Σ i, Fin (p.firstReturnTimeAlong s i) => p^[x.2.val] (s x.1)) :=
  p.injective.injective_iterate_sigma s _ fun _ _ hn ht h =>
    ht.not_ge (p.firstReturnTimeAlong_le s hn h)

/-- First returns permute the labels, even when the embedding has empty domain. -/
noncomputable def firstReturn (p : Perm α) (s : ι ↪ α) : Perm ι := by
  letI := Finite.of_injective s s.injective
  refine Equiv.ofBijective (fun i => (p.iterate_firstReturnTimeAlong_mem s i).choose)
    (Finite.injective_iff_bijective.mp ?_)
  intro i j h
  let last (k : ι) : Σ k, Fin (p.firstReturnTimeAlong s k) :=
    ⟨k, ⟨_, Nat.sub_lt (p.firstReturnTimeAlong_pos s k) Nat.one_pos⟩⟩
  apply congrArg Sigma.fst (a₁ := last i) (a₂ := last j)
  apply p.injective_iterate_firstReturnTimeAlong s
  apply p.injective
  have e := congrArg s h
  dsimp only at e ⊢
  rw [(p.iterate_firstReturnTimeAlong_mem s i).choose_spec,
    (p.iterate_firstReturnTimeAlong_mem s j).choose_spec] at e
  simpa only [last, ← iterate_succ_apply', Nat.succ_eq_add_one,
    Nat.sub_add_cancel (p.firstReturnTimeAlong_pos s _)] using e

theorem firstReturn_apply (i : ι) : s (p.firstReturn s i) = p^[p.firstReturnTimeAlong s i] (s i) :=
  (p.iterate_firstReturnTimeAlong_mem s i).choose_spec

end
/-- Total first return time is at most the number of ambient states. -/
theorem sum_firstReturnTimeAlong_le_card [Fintype α] [Fintype ι] (p : Perm α) (s : ι ↪ α) :
    ∑ i, p.firstReturnTimeAlong s i ≤ Fintype.card α := by
  simpa [Fintype.card_sigma] using
    Fintype.card_le_of_injective _ (p.injective_iterate_firstReturnTimeAlong s)

end Equiv.Perm
