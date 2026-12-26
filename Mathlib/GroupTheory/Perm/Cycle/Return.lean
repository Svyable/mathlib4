/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Dynamics.FirstReturn
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# First returns of finite permutations

For a permutation and a set of retained points, each retained point owns its
segment of the cycle up to (but excluding) the next retained point. These
segments partition exactly the cycles meeting the retained set.

The resulting cardinality identity gives deterministic mean and tail bounds on
positive first-return times, with no distributional assumption on the permutation.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {α : Type*} [Fintype α]
variable (p : Perm α) (S : Finset α)

omit [Fintype α] in
theorem exists_pos_return [Finite α] (x : S) :
    ∃ n : ℕ, 0 < n ∧ (p ^ n) x.val ∈ S := by
  exact ⟨orderOf p, orderOf_pos p, by simp [pow_orderOf_eq_one]⟩

/-- Positive return time along the inclusion of the retained points. -/
noncomputable abbrev firstReturnTime (x : S) : ℕ :=
  p.firstReturnTimeAlong (Function.Embedding.subtype (· ∈ S)) x

theorem firstReturnTime_pos (x : S) : 0 < p.firstReturnTime S x :=
  p.firstReturnTimeAlong_pos _ x

theorem firstReturnTime_mem (x : S) :
    (p ^ p.firstReturnTime S x) x.val ∈ S := by
  obtain ⟨y, hy⟩ := p.iterate_firstReturnTimeAlong_mem (Function.Embedding.subtype (· ∈ S)) x
  rw [coe_pow]
  exact (show y.val = p^[p.firstReturnTime S x] x.val from hy) ▸ y.property

theorem firstReturnTime_le (x : S) {n : ℕ} (hn : 0 < n) (h : (p ^ n) x.val ∈ S) :
    p.firstReturnTime S x ≤ n := by
  rw [coe_pow] at h
  exact p.firstReturnTimeAlong_le (Function.Embedding.subtype (· ∈ S)) hn
    ⟨⟨_, h⟩, rfl⟩

theorem not_mem_of_lt_firstReturnTime (x : S) {n : ℕ} (hn : 0 < n)
    (hlt : n < p.firstReturnTime S x) : (p ^ n) x.val ∉ S :=
  fun h => (not_le_of_gt hlt) (firstReturnTime_le p S x hn h)

/-- The induced permutation along the subtype inclusion. -/
noncomputable abbrev firstReturnPerm : Perm S :=
  p.firstReturn (Function.Embedding.subtype (· ∈ S))

/-- The next retained point. -/
noncomputable abbrev firstReturnMap (x : S) : S := p.firstReturnPerm S x

theorem firstReturnMap_apply (x : S) :
    (p.firstReturnMap S x).val = (p ^ p.firstReturnTime S x) x.val := by
  rw [coe_pow]
  exact p.firstReturn_apply (Function.Embedding.subtype (· ∈ S)) x

theorem firstReturnMap_injective : Function.Injective (p.firstReturnMap S) :=
  (p.firstReturnPerm S).injective

/-- All points on cycles meeting the retained set, including fixed points
that are themselves retained. -/
noncomputable def returnSaturation : Finset α := by
  classical
  exact univ.filter (fun y => ∃ x ∈ S, p.SameCycle x y)

theorem mem_returnSaturation (y : α) :
    y ∈ p.returnSaturation S ↔ ∃ x ∈ S, p.SameCycle x y := by
  classical
  simp [returnSaturation]

/-- Half-open orbit segments beginning at the retained points and ending
immediately before their next returns partition the cycle saturation. -/
noncomputable def returnSegmentEquiv :
    (Σ x : S, Fin (p.firstReturnTime S x)) ≃ p.returnSaturation S := by
  classical
  let f : (Σ x : S, Fin (p.firstReturnTime S x)) → p.returnSaturation S :=
    fun ⟨x, i⟩ => ⟨(p ^ (i : ℕ)) x.val, (mem_returnSaturation p S _).2
      ⟨x.val, x.property, sameCycle_pow_right.mpr (SameCycle.refl p x.val)⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    have he : (p ^ (i : ℕ)) x.val = (p ^ (j : ℕ)) y.val := congrArg Subtype.val h
    rw [coe_pow, coe_pow] at he
    exact p.injective_iterate_firstReturnTimeAlong (Function.Embedding.subtype (· ∈ S))
      (a₁ := ⟨x, i⟩) (a₂ := ⟨y, j⟩) he
  · intro y
    obtain ⟨x, hx, hxy⟩ := (mem_returnSaturation p S y.val).1 y.property
    obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
    have hr : ∃ n : ℕ, ∃ z : S, (p ^ n) z.val = y.val := ⟨m, ⟨x, hx⟩, hm⟩
    let n := Nat.find hr
    obtain ⟨z, hz⟩ := Nat.find_spec hr
    have hn : n < p.firstReturnTime S z := by
      by_contra! hle
      let w : S := p.firstReturnMap S z
      have he : (p ^ (n - p.firstReturnTime S z)) w.val = y.val := by
        dsimp only [w]
        rw [firstReturnMap_apply, ← mul_apply, ← pow_add, Nat.sub_add_cancel hle]
        exact hz
      have hh : n ≤ n - p.firstReturnTime S z := Nat.find_min' hr ⟨w, he⟩
      have hp := firstReturnTime_pos p S z
      omega
    exact ⟨⟨z, ⟨n, hn⟩⟩, Subtype.ext hz⟩

/-- Exact sum of positive first-return times over retained points. -/
theorem sum_firstReturnTime_eq_card_saturation :
    ∑ x : S, p.firstReturnTime S x = (p.returnSaturation S).card := by
  simpa [Fintype.card_sigma] using Fintype.card_congr (p.returnSegmentEquiv S)

/-- Deterministic total return-time budget; dividing by the nonzero retained
cardinality gives the mean bound for a uniform retained starting point. -/
theorem sum_firstReturnTime_le_card :
    ∑ x : S, p.firstReturnTime S x ≤ Fintype.card α :=
  (sum_firstReturnTime_eq_card_saturation p S).le.trans (Finset.card_le_univ _)

/-- The total number of rejected steps paid by the retained starts. -/
theorem sum_firstReturnTime_sub_one_le :
    ∑ x : S, (p.firstReturnTime S x - 1) ≤ Fintype.card α - S.card := by
  have h : ∑ x : S, ((p.firstReturnTime S x - 1) + 1) =
      ∑ x : S, p.firstReturnTime S x :=
    sum_congr rfl fun x _ => by have := firstReturnTime_pos p S x; omega
  rw [sum_add_distrib, ← Fintype.card_eq_sum_ones, Fintype.card_coe] at h
  have hsum := sum_firstReturnTime_le_card p S
  omega

/-- Worst-case positive return length. -/
theorem firstReturnTime_le_card_sub_card_add_one (x : S) :
    p.firstReturnTime S x ≤ Fintype.card α - S.card + 1 := by
  have h : p.firstReturnTime S x - 1 ≤ ∑ y : S, (p.firstReturnTime S y - 1) :=
    single_le_sum (f := fun y : S => p.firstReturnTime S y - 1)
      (fun _ _ => Nat.zero_le _) (mem_univ x)
  have hsum := sum_firstReturnTime_sub_one_le p S
  omega

/-- Retained starts taking at least `k` permutation applications to return. -/
noncomputable def longReturnStarts (k : ℕ) : Finset S := by
  classical
  exact univ.filter (fun x => k ≤ p.firstReturnTime S x)

/-- Every long first-return segment costs at least `k - 1` distinct rejected
points, and no rejected point is charged twice. -/
theorem card_longReturnStarts_mul_le (k : ℕ) :
    (p.longReturnStarts S k).card * (k - 1) ≤ Fintype.card α - S.card := by
  classical
  calc
    _ = ∑ _x ∈ p.longReturnStarts S k, (k - 1) := by simp
    _ ≤ ∑ x ∈ p.longReturnStarts S k, (p.firstReturnTime S x - 1) := by
      apply sum_le_sum
      intro x hx
      exact Nat.sub_le_sub_right (mem_filter.mp hx).2 1
    _ ≤ ∑ x : S, (p.firstReturnTime S x - 1) := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := sum_firstReturnTime_sub_one_le p S

/-- Sharp numerical form of the tail bound, for thresholds at least two. -/
theorem card_longReturnStarts_le (k : ℕ) (hk : 2 ≤ k) :
    (p.longReturnStarts S k).card ≤
      min S.card ((Fintype.card α - S.card) / (k - 1)) := by
  refine le_min ?_ ?_
  · simpa using (Finset.card_le_univ (p.longReturnStarts S k))
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).2
      (card_longReturnStarts_mul_le p S k)

end Equiv.Perm
