/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.DisjointScopeRepair

/-!
# Simultaneous repair of disjoint marginal blocks

Each requested block can be repaired with exact marginal cost while leaving
every other disjoint block, including its internal correlations, untouched.
The accumulated cost is bounded by the sum of original block discrepancies.
-/

public section

open Finset

namespace MeasureTheory.FiniteMeasure

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- A target marginal on a block contained in a common finite scope. -/
structure BlockLaw (S : Finset V) where
  /-- The coordinates of the block. -/
  scope : Finset V
  /-- The block is contained in the original scope. -/
  sub : scope ⊆ S
  /-- Its prescribed marginal law. -/
  law : FiniteMeasure ((i : scope) → A i)

variable {S : Finset V}

/-- The half-L1 discrepancy between a prescribed block and its original marginal. -/
def BlockLaw.discrepancy (b : BlockLaw (A := A) S)
    (μ : FiniteMeasure ((i : S) → A i)) : ℝ :=
  (∑ x, |b.law.toMeasure.real {x} -
    (μ.map (restrict₂ b.sub)).toMeasure.real {x}|) / 2

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem map_restrict_twice' {S T U : Finset V}
    (μ : FiniteMeasure ((i : U) → A i)) (hST : S ⊆ T) (hTU : T ⊆ U) :
    (μ.map (restrict₂ hTU)).map (restrict₂ hST) = μ.map (restrict₂ (hST.trans hTU)) := by
  apply toMeasure_injective
  simp only [toMeasure_map]
  rw [Measure.map_map (measurable_restrict₂ _) (measurable_restrict₂ _),
    restrict₂_comp_restrict₂]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem mass_map_restrict {S T : Finset V}
    (μ : FiniteMeasure ((i : S) → A i)) (hT : T ⊆ S) :
    (μ.map (restrict₂ hT)).toMeasure.real Set.univ = μ.toMeasure.real Set.univ := by
  rw [FiniteMeasure.toMeasure_map, map_measureReal_apply (measurable_restrict₂ _)
    MeasurableSet.univ, Set.preimage_univ]

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem preserve_disjoint {S T U : Finset V} (hU : U ⊆ S)
    (hd : Disjoint T U) (ρ μ : FiniteMeasure ((i : S) → A i))
    (h : ρ.map (restrict₂ (π := A) (s := S \ T) sdiff_subset) =
      μ.map (restrict₂ sdiff_subset)) :
    ρ.map (restrict₂ hU) = μ.map (restrict₂ hU) := by
  have hUC : U ⊆ S \ T := by
    intro x hx
    exact mem_sdiff.2 ⟨hU hx, fun ht ↦ Finset.disjoint_left.1 hd ht hx⟩
  rw [← map_restrict_twice' ρ hUC sdiff_subset,
    ← map_restrict_twice' μ hUC sdiff_subset, h]

/-- Simultaneously prescribe pairwise-disjoint block marginals at no more than the
sum of their original half-L1 discrepancies, preserving every disjoint outside
marginal. All prescribed laws have the original total mass. -/
theorem exists_disjoint_block_replacement
    (μ : FiniteMeasure ((i : S) → A i)) (L : List (BlockLaw (A := A) S))
    (hd : L.Pairwise fun b c ↦ Disjoint b.scope c.scope)
    (hm : ∀ b ∈ L, b.law.toMeasure.real Set.univ = μ.toMeasure.real Set.univ) :
    ∃ ρ : FiniteMeasure ((i : S) → A i),
      ρ.toMeasure.real Set.univ = μ.toMeasure.real Set.univ ∧
      (∀ b ∈ L, ρ.map (restrict₂ b.sub) = b.law) ∧
      (∀ (U : Finset V) (hU : U ⊆ S), (∀ b ∈ L, Disjoint b.scope U) →
        ρ.map (restrict₂ hU) = μ.map (restrict₂ hU)) ∧
      (∑ z, |ρ.toMeasure.real {z} - μ.toMeasure.real {z}|) / 2 ≤
        (L.map fun b ↦ b.discrepancy μ).sum := by
  classical
  induction L with
  | nil => exact ⟨μ, rfl, by simp, by simp, by simp⟩
  | cons b L ih =>
    obtain ⟨hbd, hL⟩ := List.pairwise_cons.1 hd
    obtain ⟨u, hum, htargets, houtside, hcost⟩ := ih hL
      (fun c hc ↦ hm c (List.mem_cons_of_mem _ hc))
    have hbm : b.law.toMeasure.real Set.univ = μ.toMeasure.real Set.univ :=
      hm b List.mem_cons_self
    have hblock : u.map (restrict₂ b.sub) = μ.map (restrict₂ b.sub) :=
      houtside b.scope b.sub (fun c hc ↦ (hbd c hc).symm)
    obtain ⟨ρ, hnew, hcomp, hc⟩ :=
      exists_scope_complement_replacement S b.scope b.sub u b.law (hum.trans hbm.symm)
    have hρm : ρ.toMeasure.real Set.univ = μ.toMeasure.real Set.univ := by
      rw [← mass_map_restrict ρ b.sub, hnew, hbm]
    refine ⟨ρ, hρm, ?_, ?_, ?_⟩
    · intro c hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact hnew
      · rw [preserve_disjoint c.sub (hbd c hc') ρ u hcomp]
        exact htargets c hc'
    · intro U hU hu
      rw [preserve_disjoint hU (hu b List.mem_cons_self) ρ u hcomp]
      exact houtside U hU (fun c hc' ↦ hu c (List.mem_cons_of_mem _ hc'))
    · have htri :
          (∑ z, |ρ.toMeasure.real {z} - μ.toMeasure.real {z}|) ≤
            (∑ z, |ρ.toMeasure.real {z} - u.toMeasure.real {z}|) +
            ∑ z, |u.toMeasure.real {z} - μ.toMeasure.real {z}| := by
        rw [← sum_add_distrib]
        exact sum_le_sum fun _ _ ↦ abs_sub_le _ _ _
      rw [hc, hblock] at htri
      simp only [List.map_cons, List.sum_cons]
      have hprice : b.discrepancy μ =
          (∑ x, |b.law.toMeasure.real {x} -
            (μ.map (restrict₂ b.sub)).toMeasure.real {x}|) / 2 := rfl
      linarith only [htri, hcost, hprice]

end

end MeasureTheory.FiniteMeasure
