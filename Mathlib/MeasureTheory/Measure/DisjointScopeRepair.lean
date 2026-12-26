/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.ComplementMarginalReplacement

/-!
# Disjoint scope repair

Use the measurable equivalence for dependent tuples on disjoint finsets to
replace one marginal without changing the entire complementary marginal.
-/

public section

open Finset

namespace MeasureTheory.FiniteMeasure

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem map_restrict_twice {S T U : Finset V}
    (μ : FiniteMeasure ((i : U) → A i)) (hST : S ⊆ T) (hTU : T ⊆ U) :
    (μ.map (restrict₂ hTU)).map (restrict₂ hST) = μ.map (restrict₂ (hST.trans hTU)) := by
  apply toMeasure_injective
  simp only [toMeasure_map]
  rw [Measure.map_map (measurable_restrict₂ _) (measurable_restrict₂ _),
    restrict₂_comp_restrict₂]

/-- Replace the marginal on the first member of a disjoint pair, preserving the second
and paying exactly the first separator discrepancy. -/
theorem exists_union_disjoint_marginal_replacement (S T : Finset V) (h : Disjoint S T)
    (μ : FiniteMeasure ((i : ↥(S ∪ T)) → A i)) (ν : FiniteMeasure ((i : S) → A i))
    (hm : μ.toMeasure.real Set.univ = ν.toMeasure.real Set.univ) :
    ∃ ρ : FiniteMeasure ((i : ↥(S ∪ T)) → A i),
      ρ.map (restrict₂ subset_union_left) = ν ∧
      ρ.map (restrict₂ subset_union_right) = μ.map (restrict₂ subset_union_right) ∧
      (∑ z, |ρ.toMeasure.real {z} - μ.toMeasure.real {z}|) =
        ∑ x, |ν.toMeasure.real {x} -
          (μ.map (restrict₂ (π := A) subset_union_left)).toMeasure.real {x}| := by
  classical
  let e := MeasurableEquiv.piFinsetUnion A h
  let l := restrict₂ (π := A) (s := S) (t := S ∪ T) subset_union_left
  let r := restrict₂ (π := A) (s := T) (t := S ∪ T) subset_union_right
  have hl : l ∘ e = Prod.fst := by
    funext z
    funext i
    exact Equiv.piFinsetUnion_left A h i.property _
  have hr : r ∘ e = Prod.snd := by
    funext z
    funext i
    exact Equiv.piFinsetUnion_right A h i.property _
  have hls : Prod.fst ∘ e.symm = l := by
    funext z
    have he := congrFun hl (e.symm z)
    simpa [Function.comp_def] using he.symm
  have hrs : Prod.snd ∘ e.symm = r := by
    funext z
    have he := congrFun hr (e.symm z)
    simpa [Function.comp_def] using he.symm
  let μ' := μ.toMeasure.map e.symm
  have hμ' : μ'.real Set.univ = ν.toMeasure.real Set.univ := by
    dsimp only [μ']
    rw [map_measureReal_apply e.symm.measurable MeasurableSet.univ, Set.preimage_univ]
    exact hm
  obtain ⟨ρ', hf, hp, hq, hc⟩ := exists_measure_complement_preserving_replacement μ'
    ν.toMeasure hμ'
  let ρ : FiniteMeasure ((i : ↥(S ∪ T)) → A i) := ⟨ρ'.map e, inferInstance⟩
  have hμback : μ'.map e = μ.toMeasure := by
    dsimp only [μ']
    rw [Measure.map_map e.measurable e.symm.measurable]
    have he : (e : _ → _) ∘ e.symm = id := funext e.apply_symm_apply
    rw [he, Measure.map_id]
  have hp' : μ'.map Prod.fst = (μ.map l).toMeasure := by
    dsimp only [μ']
    rw [FiniteMeasure.toMeasure_map, Measure.map_map measurable_fst e.symm.measurable, hls]
  have hq' : μ'.map Prod.snd = (μ.map r).toMeasure := by
    dsimp only [μ']
    rw [FiniteMeasure.toMeasure_map, Measure.map_map measurable_snd e.symm.measurable, hrs]
  have hleft : ρ.map l = ν := by
    apply toMeasure_injective
    change (ρ'.map e).map l = ν.toMeasure
    rw [Measure.map_map (measurable_restrict₂ _) e.measurable, hl, hp]
  have hright : ρ.map r = μ.map r := by
    apply toMeasure_injective
    change (ρ'.map e).map r = (μ.map r).toMeasure
    rw [Measure.map_map (measurable_restrict₂ _) e.measurable, hr, hq, hq']
  refine ⟨ρ, hleft, hright, le_antisymm ?_ ?_⟩
  · change (∑ z, |(ρ'.map e).real {z} - μ.toMeasure.real {z}|) ≤ _
    rw [← hμback]
    have hle := sum_abs_measureReal_singleton_map_le ρ' μ' e e.measurable
    rw [hc, hp'] at hle
    exact hle
  · have hle := sum_abs_measureReal_singleton_map_le ρ.toMeasure μ.toMeasure l
      (measurable_restrict₂ _)
    change (∑ x, |(ρ.map l).toMeasure.real {x} - (μ.map l).toMeasure.real {x}|) ≤ _ at hle
    rwa [hleft] at hle

/-- Overwrite a block of a finite tuple, preserving the entire complementary tuple.
The exact half-L1 cost equals the original block marginal discrepancy. -/
theorem exists_scope_complement_replacement (S T : Finset V) (hT : T ⊆ S)
    (μ : FiniteMeasure ((i : S) → A i)) (ν : FiniteMeasure ((i : T) → A i))
    (hm : μ.toMeasure.real Set.univ = ν.toMeasure.real Set.univ) :
    ∃ ρ : FiniteMeasure ((i : S) → A i),
      ρ.map (restrict₂ hT) = ν ∧
      ρ.map (restrict₂ (π := A) (s := S \ T) sdiff_subset) = μ.map (restrict₂ sdiff_subset) ∧
      (∑ z, |ρ.toMeasure.real {z} - μ.toMeasure.real {z}|) =
        ∑ x, |ν.toMeasure.real {x} - (μ.map (restrict₂ hT)).toMeasure.real {x}| := by
  classical
  let U := S \ T
  have hu : T ∪ U = S := union_sdiff_of_subset hT
  have hd : Disjoint T U := disjoint_sdiff
  have hsu : S ⊆ T ∪ U := le_of_eq hu.symm
  have hus : T ∪ U ⊆ S := le_of_eq hu
  let m := μ.map (restrict₂ (π := A) hus)
  have hmass : m.toMeasure.real Set.univ = ν.toMeasure.real Set.univ := by
    change (μ.toMeasure.map (restrict₂ (π := A) hus)).real Set.univ = _
    rw [map_measureReal_apply (measurable_restrict₂ _) MeasurableSet.univ, Set.preimage_univ]
    exact hm
  obtain ⟨v, hvL, hvR, hvC⟩ := exists_union_disjoint_marginal_replacement T U hd m ν hmass
  let ρ := v.map (restrict₂ (π := A) hsu)
  have hL : ρ.map (restrict₂ hT) = ν := by
    rw [map_restrict_twice]
    exact hvL
  have hR : ρ.map (restrict₂ (π := A) (s := S \ T) sdiff_subset) =
      μ.map (restrict₂ sdiff_subset) := by
    rw [map_restrict_twice]
    change v.map (restrict₂ (π := A) subset_union_right) = _
    rw [hvR]
    exact map_restrict_twice μ subset_union_right hus
  refine ⟨ρ, hL, hR, le_antisymm ?_ ?_⟩
  · have hback : m.map (restrict₂ (π := A) hsu) = μ := by
      rw [map_restrict_twice]
      apply toMeasure_injective
      exact Measure.map_id
    have hle := sum_abs_measureReal_singleton_map_le v.toMeasure m.toMeasure
      (restrict₂ (π := A) hsu) (measurable_restrict₂ _)
    change (∑ z, |ρ.toMeasure.real {z} -
      (m.map (restrict₂ (π := A) hsu)).toMeasure.real {z}|) ≤ _ at hle
    rw [hback, hvC, map_restrict_twice] at hle
    exact hle
  · have hle := sum_abs_measureReal_singleton_map_le ρ.toMeasure μ.toMeasure
      (restrict₂ (π := A) hT) (measurable_restrict₂ _)
    change (∑ x, |(ρ.map (restrict₂ hT)).toMeasure.real {x} -
      (μ.map (restrict₂ hT)).toMeasure.real {x}|) ≤ _ at hle
    rwa [hL] at hle

end

end MeasureTheory.FiniteMeasure
