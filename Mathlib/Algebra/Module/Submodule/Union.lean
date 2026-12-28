/-
Copyright (c) 2025 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Unions of `Submodule`s

This file is a home for results about unions of submodules.

## Main results

* `Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt`: a finite union of proper submodules is
  a proper subset, provided the coefficients are a sufficiently large field.
-/

public section

open Function Set

variable {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M]

lemma Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (s : Finset ι) (p : ι → Submodule K M)
    (h₁ : ∀ i, p i ≠ ⊤) (h₂ : s.card < ENat.card K) :
    ⋃ i ∈ s, (p i : Set M) ⊂ univ := by
  -- Following https://mathoverflow.net/a/14241
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj hj' =>
    simp only [ssubset_univ_iff] at hj' ⊢
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using! h₁ j
    replace h₂ : s.card + 1 < ENat.card K := by simpa [Finset.card_insert_of_notMem hj] using! h₂
    specialize hj' (lt_trans ENat.natCast_lt_succ h₂)
    contrapose hj'
    replace hj' : (p j : Set M) ∪ (⋃ i ∈ s, p i) = univ := by
      simpa only [Finset.mem_insert, iUnion_iUnion_eq_or_left] using! hj'
    suffices (p j : Set M) ⊆ ⋃ i ∈ s, p i by rwa [union_eq_right.mpr this] at hj'
    intro x (hx : x ∈ p j)
    rcases eq_or_ne x 0 with rfl | hx₀
    · simpa using! hs
    obtain ⟨y, hy⟩ : ∃ y, y ∉ p j := by specialize h₁ j; contrapose! h₁; ext; simp [h₁]
    have hy₀ : y ≠ 0 := by aesop
    let sxy := {x + t • y | (t : K) (ht : t ≠ 0)}
    have hsxy : sxy ⊆ ⋃ i ∈ s, p i := by
      suffices Disjoint sxy (p j) from this.subset_right_of_subset_union <| hj' ▸ sxy.subset_univ
      rw [Set.disjoint_iff]
      rintro - ⟨⟨t, ht₀, rfl⟩, ht : x + t • y ∈ p j⟩
      rw [(p j).add_mem_iff_right hx, (p j).smul_mem_iff ht₀] at ht
      contradiction
    obtain ⟨k, hk, t₁, t₂, ht, ht₁, ht₂⟩ : ∃ k ∈ s, ∃ t₁ : K, ∃ t₂ : K,
        t₁ ≠ t₂ ∧ x + t₁ • y ∈ p k ∧ x + t₂ • y ∈ p k := by
      suffices ∃ k ∈ s, ∃ z₁ ∈ sxy, ∃ z₂ ∈ sxy, z₁ ≠ z₂ ∧ z₁ ∈ p k ∧ z₂ ∈ p k by
        obtain ⟨k, hk, -, ⟨t₁, -, rfl⟩, -, ⟨t₂, -, rfl⟩, htne, ht₁, ht₂⟩ := this
        exact ⟨k, hk, t₁, t₂, by aesop, ht₁, ht₂⟩
      choose f hf using fun z : sxy ↦ mem_iUnion.mp (hsxy z.property)
      have hf' : MapsTo f univ s := fun z _ ↦ by specialize hf z; aesop
      suffices ∃ z₁ z₂, z₁ ≠ z₂ ∧ f z₁ = f z₂ by
        obtain ⟨z₁, z₂, hne, heq⟩ := this
        exact ⟨f z₁, hf' (mem_univ _), z₁, z₁.property, z₂, z₂.property,
          Subtype.coe_ne_coe.mpr hne, by specialize hf z₁; simp_all, by specialize hf z₂; aesop⟩
      have key : s.card < sxy.encard := by
        refine lt_of_add_lt_add_right <| lt_of_lt_of_le h₂ ?_
        have : Injective (fun t : K ↦ x + t • y) :=
          fun t₁ t₂ ht ↦ smul_left_injective K hy₀ <| by simpa using! ht
        have aux : sxy = ((fun t : K ↦ x + t • y) '' {t | t ≠ 0}) := by ext; simp [sxy]
        rw [aux, this.encard_image, encard_ne_add_one]
      obtain ⟨z₁, -, z₂, -, h⟩ := exists_ne_map_eq_of_encard_lt_of_maps_to (by simpa) hf'
      exact ⟨z₁, z₂, h⟩
    replace ht : y ∈ p k := by
      have : (t₁ - t₂) • y ∈ p k := by convert sub_mem ht₁ ht₂; module
      refine ((p k).smul_mem_iff ?_).mp this
      rwa [sub_ne_zero]
    replace ht : x ∈ p k := by convert sub_mem ht₁ ((p k).smul_mem t₁ ht); simp
    simpa using! ⟨k, hk, ht⟩

/-- At most as many proper submodules as field elements cannot cover a vector space.
The endpoint is included because a projective pencil supplies one additional test point. -/
lemma Submodule.iUnion_ssubset_of_forall_ne_top_of_card_le (s : Finset ι)
    (p : ι → Submodule K M) (h₁ : ∀ i, p i ≠ ⊤) (h₂ : s.card ≤ ENat.card K) :
    ⋃ i ∈ s, (p i : Set M) ⊂ univ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  let S := s.erase j
  have hS : (S.card : ENat) < ENat.card K := by
    refine lt_of_lt_of_le ?_ h₂
    exact_mod_cast Finset.card_erase_lt_of_mem hj
  obtain ⟨x, hx⟩ : ∃ x : M, x ∉ ⋃ i ∈ S, (p i : Set M) := by
    by_contra! h
    apply ssubset_univ_iff.mp (iUnion_ssubset_of_forall_ne_top_of_card_lt S p h₁ hS)
    ext z
    simp [h z]
  have hx' : ∀ i ∈ S, x ∉ p i := by
    intro i hi hm
    exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hm⟩⟩)
  rw [ssubset_univ_iff]
  intro h
  have cover : ∀ z : M, ∃ i ∈ s, z ∈ p i := by
    intro z
    have hz : z ∈ ⋃ i ∈ s, (p i : Set M) := by rw [h]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨his, hip⟩ := mem_iUnion.mp hi
    exact ⟨i, his, hip⟩
  have hxj : x ∈ p j := by
    obtain ⟨i, hi, hm⟩ := cover x
    by_cases he : i = j
    · rwa [he] at hm
    · exact (hx' i (Finset.mem_erase.mpr ⟨he, hi⟩) hm).elim
  obtain ⟨y, hy⟩ : ∃ y : M, y ∉ p j := by
    specialize h₁ j
    contrapose! h₁
    ext z
    simp [h₁ z]
  let probe (t : K) : M := if t = 0 then y else x + t • y
  have hpj : ∀ t, probe t ∉ p j := by
    intro t ht
    by_cases ht0 : t = 0
    · exact hy (by simpa [probe, ht0] using ht)
    · have ht' : x + t • y ∈ p j := by simpa [probe, ht0] using ht
      rw [(p j).add_mem_iff_right hxj, (p j).smul_mem_iff ht0] at ht'
      exact hy ht'
  choose f hf hf' using fun t : K => cover (probe t)
  have hfne : ∀ t, f t ≠ j := by
    intro t he
    exact hpj t (by simpa only [he] using hf' t)
  let F : K → ↥S := fun t => ⟨f t, Finset.mem_erase.mpr ⟨hfne t, hf t⟩⟩
  have hF : Injective F := by
    intro t u htu
    have hfu : f t = f u := congrArg Subtype.val htu
    have ht := hf' t
    have hu : probe u ∈ p (f t) := by rw [hfu]; exact hf' u
    have hxi := hx' (f t) (Finset.mem_erase.mpr ⟨hfne t, hf t⟩)
    by_contra! htu'
    by_cases ht0 : t = 0
    · have hu0 : u ≠ 0 := by intro hu0; exact htu' (ht0.trans hu0.symm)
      have hym : y ∈ p (f t) := by simpa [probe, ht0] using ht
      have hu' : x + u • y ∈ p (f t) := by simpa [probe, hu0] using hu
      rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem u hym)] at hu'
      exact hxi hu'
    · have ht' : x + t • y ∈ p (f t) := by simpa [probe, ht0] using ht
      by_cases hu0 : u = 0
      · have hym : y ∈ p (f t) := by simpa [probe, hu0] using hu
        rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem t hym)] at ht'
        exact hxi ht'
      · have hu' : x + u • y ∈ p (f t) := by simpa [probe, hu0] using hu
        have hd : (t - u) • y ∈ p (f t) := by
          convert (p (f t)).sub_mem ht' hu' using 1
          module
        have hym := ((p (f t)).smul_mem_iff (sub_ne_zero.mpr htu')).mp hd
        rw [(p (f t)).add_mem_iff_left ((p (f t)).smul_mem t hym)] at ht'
        exact hxi ht'
  have hcard := ENat.card_le_card_of_injective hF
  rw [ENat.card_eq_coe_fintype_card (α := ↥S), Fintype.card_coe] at hcard
  exact (not_le_of_gt hS) hcard

variable [Finite ι] [Infinite K]

lemma Submodule.exists_forall_notMem_of_forall_ne_top (p : ι → Submodule K M) (h : ∀ i, p i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ p i := by
  let _i : Fintype ι := Fintype.ofFinite ι
  suffices ⋃ i, (p i : Set M) ⊂ univ by simpa [ssubset_univ_iff, iUnion_eq_univ_iff] using this
  simpa using iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p h (by simp)

lemma Module.Dual.exists_forall_ne_zero_of_forall_exists
    (f : ι → Dual K M) (h : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  let p i := LinearMap.ker (f i)
  replace h i : p i ≠ ⊤ := by specialize h i; aesop
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p h
  exact ⟨x, by simpa [p] using hx⟩

/-- A convenience variation of `Module.Dual.exists_forall_ne_zero_of_forall_exists` where we are
concerned only about behaviour on a fixed submodule. -/
lemma Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (p : Submodule K M)
    (f : ι → Dual K M) (h : ∀ i, ∃ x ∈ p, f i x ≠ 0) :
    ∃ x ∈ p, ∀ i, f i x ≠ 0 := by
  let f' (i : ι) : Dual K p := (f i).domRestrict p
  replace h (i : ι) : ∃ x : p, f' i x ≠ 0 := by obtain ⟨x, hxp, hx₀⟩ := h i; exact ⟨⟨x, hxp⟩, hx₀⟩
  obtain ⟨⟨x, hxp⟩, hx₀⟩ := exists_forall_ne_zero_of_forall_exists f' h
  exact ⟨x, hxp, hx₀⟩

lemma Module.exists_dual_forall_apply_ne_zero (v : ι → M) (hv : ∀ i, v i ≠ 0) :
    ∃ f : Dual K M, ∀ i, f (v i) ≠ 0 := by
  refine Dual.exists_forall_ne_zero_of_forall_exists (fun i ↦ Dual.eval K M (v i)) fun i ↦ ?_
  by_contra! contra
  simp_rw [Dual.eval_apply, forall_dual_apply_eq_zero_iff] at contra
  exact hv i contra
