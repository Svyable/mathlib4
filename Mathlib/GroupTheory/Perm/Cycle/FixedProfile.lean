/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.ReturnProfile

/-!
# First-return profiles on a prescribed embedding

An arbitrary relabelling of retained points extends to the ambient spaces when their
cardinalities agree. This transfers the disjoint cycle construction to a fixed embedding.
-/

public section

open Function

namespace Equiv.Perm

variable {ι κ α β : Type*} [Fintype α] [Fintype β]

/-- Transfer a labelled return profile by extending a bijection of retained points. -/
theorem exists_firstReturnTimeAlong_congr (p : Perm α) (s : ι ↪ α) (t : κ ↪ β)
    (d : ι ≃ κ) (h : Fintype.card α = Fintype.card β) :
    ∃ q : Perm β, ∀ i, q.firstReturnTimeAlong t (d i) = p.firstReturnTimeAlong s i := by
  classical
  let a := Equiv.ofInjective s s.injective
  let b := Equiv.ofInjective t t.injective
  let r := a.symm.trans (d.trans b)
  let c : {x // x ∉ Set.range s} ≃ {x // x ∉ Set.range t} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun x => x ∈ Set.range s),
        Fintype.card_subtype_compl (fun x => x ∈ Set.range t), Fintype.card_congr r, h])
  let e := (Equiv.sumCompl (fun x => x ∈ Set.range s)).symm.trans
    ((Equiv.sumCongr r c).trans (Equiv.sumCompl (fun x => x ∈ Set.range t)))
  have es (i : ι) : e (s i) = t (d i) := by
    change e ((Equiv.sumCompl (fun x => x ∈ Set.range s)) (.inl (a i))) = _
    simp [e, r]
    rfl
  let q := e.permCongr p
  have eq : Semiconj e p q := fun x => by simp [q, Equiv.permCongr_apply]
  have hit (i : ι) (n : ℕ) :
      q^[n] (t (d i)) ∈ Set.range t ↔ p^[n] (s i) ∈ Set.range s := by
    rw [← es, ← eq.iterate_right n (s i)]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := d.surjective j
      exact ⟨k, e.injective ((es k).trans hj)⟩
    · rintro ⟨j, hj⟩
      exact ⟨d j, (es j).symm.trans (congrArg e hj)⟩
  refine ⟨q, fun i => le_antisymm ?_ ?_⟩
  · exact q.firstReturnTimeAlong_le t (p.firstReturnTimeAlong_pos s i)
      ((hit i _).mpr (p.iterate_firstReturnTimeAlong_mem s i))
  · exact p.firstReturnTimeAlong_le s (q.firstReturnTimeAlong_pos t (d i))
      ((hit i _).mp (q.iterate_firstReturnTimeAlong_mem t (d i)))

/-- Positive profiles are realizable on a given embedding exactly when their sum fits. -/
theorem exists_firstReturnTimeAlong_iff [Fintype ι] (s : ι ↪ α) (L : ι → ℕ) :
    (∃ p : Perm α, p.firstReturnTimeAlong s = L) ↔
      (∀ i, 0 < L i) ∧ ∑ i, L i ≤ Fintype.card α := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.firstReturnTimeAlong_pos s, p.sum_firstReturnTimeAlong_le_card s⟩
  rintro ⟨pos, bound⟩
  let d := (Fintype.equivFin ι).symm
  let f := L ∘ d
  have hf (i) : 0 < f i := pos _
  have fit : ∑ i, f i ≤ Fintype.card α := (d.sum_comp L).le.trans bound
  let R := Fintype.card α - ∑ i, f i
  let S := returnProfileRetained f R hf
  let a := returnProfileEquiv f R hf
  obtain ⟨p, hp⟩ := (returnProfilePerm f R).exists_firstReturnTimeAlong_congr
    (Function.Embedding.subtype (· ∈ S)) s (a.symm.trans d)
    (card_returnProfileUniverse_of_sum_le f _ fit)
  refine ⟨p, ?_⟩
  funext i
  obtain ⟨j, rfl⟩ := d.surjective i
  have h := hp (a j)
  rw [Equiv.trans_apply, a.symm_apply_apply] at h
  exact h.trans (firstReturnTime_profile f R hf j)

/-- The same criterion with an already specified retained finset. -/
theorem exists_firstReturnTime_iff (S : Finset α) (L : S → ℕ) :
    (∃ p : Perm α, p.firstReturnTime S = L) ↔
      (∀ i, 0 < L i) ∧ ∑ i, L i ≤ Fintype.card α :=
  exists_firstReturnTimeAlong_iff (Function.Embedding.subtype (· ∈ S)) L

/-- For each fixed retained set every tail size up to the sharp bound occurs. -/
theorem exists_card_longReturnStarts_iff (S : Finset α) (k r : ℕ) (hk : 2 ≤ k) :
    (∃ p : Perm α, (p.longReturnStarts S k).card = r) ↔
      r ≤ min S.card ((Fintype.card α - S.card) / (k - 1)) := by
  classical
  constructor
  · rintro ⟨p, rfl⟩
    exact p.card_longReturnStarts_le S k hk
  intro hr
  obtain ⟨hs, hb⟩ := le_min_iff.mp hr
  obtain ⟨U, _, hu⟩ := Finset.exists_subset_card_eq
    (show r ≤ (Finset.univ : Finset S).card by simpa)
  let L (x : S) := (if x ∈ U then k - 1 else 0) + 1
  have hsum : ∑ x, L x ≤ Fintype.card α := by
    have h := (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mp hb
    have := Finset.card_le_univ S
    simp only [L, Finset.sum_add_distrib]
    have he : S.attach ∩ U = U := Finset.inter_eq_right.mpr
      (fun x _ => Finset.mem_attach S x)
    simpa [he, hu] using (show r * (k - 1) + S.card ≤ Fintype.card α by omega)
  obtain ⟨p, hp⟩ := (exists_firstReturnTime_iff S L).mpr ⟨fun _ => Nat.succ_pos _, hsum⟩
  refine ⟨p, ?_⟩
  have he : p.longReturnStarts S k = U := by
    ext x
    simp only [longReturnStarts, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [congrFun hp x]
    by_cases hx : x ∈ U <;> simp [L, hx] <;> omega
  rw [he, hu]

end Equiv.Perm
