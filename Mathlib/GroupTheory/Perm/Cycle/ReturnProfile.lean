/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Cycle.Return
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Realization of positive first-return profiles

A prescribed positive wait is realized by a cycle with exactly one retained
point. A family of such cycles realizes every positive wait profile whose total
does not exceed the ambient cardinality; remaining points may be fixed and
unretained. This gives sharp deterministic tails.
-/

@[expose] public section

open Finset

namespace Equiv.Perm

variable {N : ℕ}

/-- A disjoint family of finite cycles, together with unused fixed points. -/
abbrev ReturnProfileUniverse (L : Fin N → ℕ) (R : ℕ) :=
  (Σ i : Fin N, Fin (L i)) ⊕ Fin R

/-- Rotate each prescribed cycle, leaving the unused rejected points fixed. -/
def returnProfilePerm (L : Fin N → ℕ) (R : ℕ) : Perm (ReturnProfileUniverse L R) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight (fun i => finRotate (L i))) (Equiv.refl _)

/-- Each positive-length cycle contributes its own zero as the retained point. -/
def returnProfileStart (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i) :
    Fin N ↪ ReturnProfileUniverse L R where
  toFun i := Sum.inl ⟨i, ⟨0, hL i⟩⟩
  inj' _ _ h := congrArg Sigma.fst (Sum.inl.inj h)

/-- The set of starts of all the prescribed cycles. -/
def returnProfileRetained (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i) :
    Finset (ReturnProfileUniverse L R) := univ.map (returnProfileStart L R hL)

theorem card_returnProfileUniverse (L : Fin N → ℕ) (R : ℕ) :
    Fintype.card (ReturnProfileUniverse L R) = (∑ i, L i) + R := by
  simp [Fintype.card_sigma]

theorem card_returnProfileRetained (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i) :
    (returnProfileRetained L R hL).card = N := by
  simp [returnProfileRetained]

/-- The retained starts are indexed bijectively by the prescribed profile. -/
noncomputable def returnProfileEquiv (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i) :
    Fin N ≃ returnProfileRetained L R hL := by
  let f : Fin N → returnProfileRetained L R hL := fun i =>
    ⟨returnProfileStart L R hL i, mem_map.mpr ⟨i, mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun a b h => (returnProfileStart L R hL).injective
    (congrArg Subtype.val h), ?_⟩
  intro x
  obtain ⟨i, _, hi⟩ := mem_map.mp x.property
  exact ⟨i, Subtype.ext hi⟩

theorem returnProfilePerm_pow_apply (L : Fin N → ℕ) (R n : ℕ) (i : Fin N)
    (j : Fin (L i)) :
    (returnProfilePerm L R ^ n) (Sum.inl ⟨i, j⟩) =
      Sum.inl ⟨i, (finRotate (L i) ^ n) j⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ', mul_apply, ih]
    rfl

/-- Prior to a full rotation, the orbit of zero has exactly its time index. -/
theorem finRotate_pow_zero_of_lt {a : ℕ} (ha : 0 < a) (n : ℕ) (hn : n < a) :
    (finRotate a ^ n) ⟨0, ha⟩ = ⟨n, hn⟩ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply, ih (by omega)]
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact finRotate_of_lt (by omega)

/-- The full period returns zero to itself, even for length one. -/
theorem finRotate_pow_zero_period {a : ℕ} (ha : 0 < a) :
    (finRotate a ^ a) ⟨0, ha⟩ = ⟨0, ha⟩ := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [pow_succ', mul_apply, finRotate_pow_zero_of_lt (by omega) b (by omega)]
  exact finRotate_last'

/-- Each retained point has precisely its prescribed positive return time. -/
theorem firstReturnTime_profile (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i) (i : Fin N) :
    (returnProfilePerm L R).firstReturnTime (returnProfileRetained L R hL)
      (returnProfileEquiv L R hL i) = L i := by
  let p := returnProfilePerm L R
  let S := returnProfileRetained L R hL
  let x := returnProfileEquiv L R hL i
  change p.firstReturnTime S x = L i
  have hx : x.val = Sum.inl ⟨i, ⟨0, hL i⟩⟩ := rfl
  have hle : p.firstReturnTime S x ≤ L i := by
    apply firstReturnTime_le _ _ _ (hL i)
    rw [hx, returnProfilePerm_pow_apply, finRotate_pow_zero_period]
    exact hx ▸ x.property
  have hge : L i ≤ p.firstReturnTime S x := by
    by_contra! hlt
    have hp := p.firstReturnTime_pos S x
    have hm := p.firstReturnTime_mem S x
    rw [hx, returnProfilePerm_pow_apply, finRotate_pow_zero_of_lt (hL i) _ hlt] at hm
    obtain ⟨j, _, hj⟩ := mem_map.mp hm
    have he : (⟨j, ⟨0, hL j⟩⟩ : Σ i : Fin N, Fin (L i)) =
        ⟨i, ⟨p.firstReturnTime S x, hlt⟩⟩ := Sum.inl.inj hj
    have hn : 0 = p.firstReturnTime S x :=
      congrArg (fun z : Σ i : Fin N, Fin (L i) => z.2.val) he
    omega
  exact le_antisymm hle hge

/-- Every positive profile with total at most `M` is realized in an ambient
finite type of cardinality exactly `M`. -/
theorem card_returnProfileUniverse_of_sum_le (L : Fin N → ℕ) (M : ℕ)
    (hM : (∑ i, L i) ≤ M) :
    Fintype.card (ReturnProfileUniverse L (M - ∑ i, L i)) = M := by
  rw [card_returnProfileUniverse, Nat.add_sub_of_le hM]

/-- Exact tail count in the realized profile. -/
theorem card_longReturnStarts_profile (L : Fin N → ℕ) (R : ℕ) (hL : ∀ i, 0 < L i)
    (k : ℕ) :
    ((returnProfilePerm L R).longReturnStarts (returnProfileRetained L R hL) k).card =
      (univ.filter (fun i : Fin N => k ≤ L i)).card := by
  classical
  let e := returnProfileEquiv L R hL
  have hset : (returnProfilePerm L R).longReturnStarts (returnProfileRetained L R hL) k =
      (univ.filter (fun i : Fin N => k ≤ L i)).map e.toEmbedding := by
    ext x
    obtain ⟨i, rfl⟩ := e.surjective x
    simp only [longReturnStarts, mem_filter, mem_univ, true_and, mem_map,
      Equiv.coe_toEmbedding, EmbeddingLike.apply_eq_iff_eq]
    rw [firstReturnTime_profile L R hL i]
    simp
  rw [hset, card_map]

/-- A sharp profile consists of `r` delays of size `k` and all others one. -/
def sharpReturnProfile (N k r : ℕ) (i : Fin N) : ℕ :=
  if i.val < r then k else 1

theorem sharpReturnProfile_pos (N k r : ℕ) (hk : 2 ≤ k) (i : Fin N) :
    0 < sharpReturnProfile N k r i := by
  unfold sharpReturnProfile
  split <;> omega

theorem sum_sharpReturnProfile (N k r : ℕ) (hk : 2 ≤ k) (hr : r ≤ N) :
    ∑ i : Fin N, sharpReturnProfile N k r i = N + r * (k - 1) := by
  calc
    _ = ∑ i : Fin N, (1 + if i.val < r then k - 1 else 0) :=
      sum_congr rfl fun i _ => by unfold sharpReturnProfile; split <;> omega
    _ = N + ∑ i : Fin N, if i.val < r then k - 1 else 0 := by rw [sum_add_distrib]; simp
    _ = N + r * (k - 1) := by
      rw [← sum_filter]
      simp [Fin.card_filter_val_lt, min_eq_right hr]

theorem card_filter_sharpReturnProfile (N k r : ℕ) (hk : 2 ≤ k) (hr : r ≤ N) :
    (univ.filter (fun i : Fin N => k ≤ sharpReturnProfile N k r i)).card = r := by
  have h : (univ.filter (fun i : Fin N => k ≤ sharpReturnProfile N k r i)) =
      univ.filter (fun i : Fin N => i.val < r) := by
    ext i
    constructor
    · intro hi
      have hki := (mem_filter.mp hi).2
      have hlt : i.val < r := by
        by_contra hc
        rw [sharpReturnProfile, ite_eq_right hc] at hki
        omega
      exact mem_filter.mpr ⟨mem_univ _, hlt⟩
    · intro hi
      have hlt := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, by simp [sharpReturnProfile, hlt]⟩
  rw [h, Fin.card_filter_val_lt, min_eq_right hr]

/-- The upper tail tariff is attained for all ambient/retained cardinalities
`N ≤ M` and thresholds `k ≥ 2`. The realized ambient type has cardinality
exactly `M`, and the retained set has cardinality `N`. -/
theorem sharp_longReturnStarts (N M k : ℕ) (hNM : N ≤ M) (hk : 2 ≤ k) :
    let r := min N ((M - N) / (k - 1))
    let L := sharpReturnProfile N k r
    let R := M - ∑ i, L i
    let hL := sharpReturnProfile_pos N k r hk
    Fintype.card (ReturnProfileUniverse L R) = M ∧
    (returnProfileRetained L R hL).card = N ∧
    ((returnProfilePerm L R).longReturnStarts (returnProfileRetained L R hL) k).card = r := by
  dsimp only
  let r := min N ((M - N) / (k - 1))
  have hr : r ≤ N := min_le_left _ _
  have hr' : r * (k - 1) ≤ M - N :=
    (Nat.le_div_iff_mul_le (by omega : 0 < k - 1)).mp (min_le_right _ _)
  have hM : (∑ i, sharpReturnProfile N k r i) ≤ M := by
    rw [sum_sharpReturnProfile N k r hk hr]
    omega
  refine ⟨card_returnProfileUniverse_of_sum_le _ _ hM, card_returnProfileRetained _ _ _, ?_⟩
  rw [card_longReturnStarts_profile, card_filter_sharpReturnProfile N k r hk hr]

end Equiv.Perm
