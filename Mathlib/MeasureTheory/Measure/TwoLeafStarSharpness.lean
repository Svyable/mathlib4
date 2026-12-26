/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.ComplementMarginalReplacement

/-!
# Sharp two-leaf separator star

The centre wants uniform mass on the two one-hot states and both leaves request
zero. The sharp simultaneous minimax error is one third.
-/

public section

open Finset Set
open scoped NNReal ENNReal

namespace MeasureTheory

noncomputable section

private theorem two_leaf_star_minimax (a b c d : ℝ) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hm : a + b + c + d = 1) :
    (1 : ℝ) / 3 ≤ max ((|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2)
      (max (b + d) (c + d)) := by
  have hcenter : a + d ≤ (|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2 := by
    rw [abs_of_nonneg ha, abs_of_nonneg hd]
    linarith only [neg_le_abs (b - 1 / 2), neg_le_abs (c - 1 / 2), hm]
  let M := max ((|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2)
    (max (b + d) (c + d))
  have h₁ : a + d ≤ M := hcenter.trans (le_max_left _ _)
  have h₂ : b + d ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : c + d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  change (1 : ℝ) / 3 ≤ M
  linarith only [h₁, h₂, h₃, hd, hm]

/-- The centre's target law: mass one half on each of the two one-hot states. -/
def twoLeafStarCentre : Measure (Bool × Bool) :=
  (1 / 2 : ℝ≥0) • Measure.dirac (false, true) + (1 / 2 : ℝ≥0) • Measure.dirac (true, false)

/-- Uniform mass on all-zero and the two one-hot states. -/
def twoLeafStarJoint : Measure (Bool × Bool) :=
  (1 / 3 : ℝ≥0) • Measure.dirac (false, false) + (1 / 3 : ℝ≥0) • Measure.dirac (false, true) +
    (1 / 3 : ℝ≥0) • Measure.dirac (true, false)

/-- The single-separator repair primitive reaches the first leaf's exact target while
preserving the other separator's full law, at half-L1 cost exactly one half. The
simultaneous optimum below trades off both leaf discrepancies instead. -/
theorem two_leaf_star_single_repair :
    ∃ ρ : Measure (Bool × Bool), IsFiniteMeasure ρ ∧
      ρ.map Prod.fst = Measure.dirac false ∧
      ρ.map Prod.snd = twoLeafStarCentre.map Prod.snd ∧
      (∑ z, |ρ.real {z} - twoLeafStarCentre.real {z}|) / 2 = 1 / 2 := by
  have hm : twoLeafStarCentre.real Set.univ = (Measure.dirac false).real Set.univ := by
    rw [twoLeafStarCentre, measureReal_add_apply]
    norm_num [measureReal_def, smul_apply]
  have hfinCentre : IsFiniteMeasure twoLeafStarCentre := by
    unfold twoLeafStarCentre
    infer_instance
  obtain ⟨ρ, hfin, hp, hq, hcost, _⟩ :=
    exists_measure_complement_preserving_replacement twoLeafStarCentre (Measure.dirac false) hm
  refine ⟨ρ, hfin, hp, hq, ?_⟩
  rw [hcost]
  simp only [twoLeafStarCentre, Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
  norm_num [Fintype.sum_bool, measureReal_def, smul_apply]

private theorem fst_atom (ρ : Measure (Bool × Bool)) [IsFiniteMeasure ρ] (b : Bool) :
    (ρ.map Prod.fst).real {b} = ρ.real {(b, false)} + ρ.real {(b, true)} := by
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton b)]
  have he : (Prod.fst : Bool × Bool → Bool) ⁻¹' ({b} : Set Bool) =
      ↑({(b, false), (b, true)} : Finset (Bool × Bool)) := by
    ext z
    rcases z with ⟨x, y⟩
    cases x <;> cases y <;> cases b <;> simp
  rw [he, ← sum_measureReal_singleton]
  simp

private theorem snd_atom (ρ : Measure (Bool × Bool)) [IsFiniteMeasure ρ] (b : Bool) :
    (ρ.map Prod.snd).real {b} = ρ.real {(false, b)} + ρ.real {(true, b)} := by
  rw [map_measureReal_apply measurable_snd (measurableSet_singleton b)]
  have he : (Prod.snd : Bool × Bool → Bool) ⁻¹' ({b} : Set Bool) =
      ↑({(false, b), (true, b)} : Finset (Bool × Bool)) := by
    ext z
    rcases z with ⟨x, y⟩
    cases x <;> cases y <;> cases b <;> simp
  rw [he, ← sum_measureReal_singleton]
  simp

/-- The two-leaf star has minimum maximum half-L1 discrepancy at least one third,
over every normalized native joint law. The leaf targets are both Dirac at false. -/
theorem two_leaf_star_native_lower (ρ : Measure (Bool × Bool)) [IsProbabilityMeasure ρ] :
    (1 : ℝ) / 3 ≤
      max ((∑ z, |ρ.real {z} - twoLeafStarCentre.real {z}|) / 2)
        (max ((∑ b, |(ρ.map Prod.fst).real {b} - (Measure.dirac false).real {b}|) / 2)
          ((∑ b, |(ρ.map Prod.snd).real {b} - (Measure.dirac false).real {b}|) / 2)) := by
  have hmass : (∑ z : Bool × Bool, ρ.real {z}) = 1 := by
    rw [sum_measureReal_singleton]
    simp
  rw [Fintype.sum_prod_type (fun z : Bool × Bool ↦ ρ.real {z})] at hmass
  simp only [Fintype.sum_bool] at hmass
  have h₀ : 0 ≤ ρ.real {(false, false)} := measureReal_nonneg
  have h₁ : 0 ≤ ρ.real {(false, true)} := measureReal_nonneg
  have h₂ : 0 ≤ ρ.real {(true, false)} := measureReal_nonneg
  have h₃ : 0 ≤ ρ.real {(true, true)} := measureReal_nonneg
  have hfalse : (Measure.dirac false).real {false} = 1 := by norm_num [measureReal_def]
  have htrue : (Measure.dirac false).real {true} = 0 := by norm_num [measureReal_def]
  have hleft : (∑ b, |(ρ.map Prod.fst).real {b} - (Measure.dirac false).real {b}|) / 2 =
      ρ.real {(true, false)} + ρ.real {(true, true)} := by
    rw [Fintype.sum_bool, fst_atom, fst_atom]
    rw [hfalse, htrue, sub_zero]
    rw [abs_of_nonneg (by positivity : 0 ≤ ρ.real {(true, false)} + ρ.real {(true, true)}),
      abs_of_nonpos (by linarith only [hmass, h₂, h₃] :
        ρ.real {(false, false)} + ρ.real {(false, true)} - 1 ≤ 0)]
    linarith only [hmass]
  have hright : (∑ b, |(ρ.map Prod.snd).real {b} - (Measure.dirac false).real {b}|) / 2 =
      ρ.real {(false, true)} + ρ.real {(true, true)} := by
    rw [Fintype.sum_bool, snd_atom, snd_atom]
    rw [hfalse, htrue, sub_zero]
    rw [abs_of_nonneg (by positivity : 0 ≤ ρ.real {(false, true)} + ρ.real {(true, true)}),
      abs_of_nonpos (by linarith only [hmass, h₁, h₃] :
        ρ.real {(false, false)} + ρ.real {(true, false)} - 1 ≤ 0)]
    linarith only [hmass]
  rw [hleft, hright, max_comm (ρ.real {(true, false)} + ρ.real {(true, true)})]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have h00 : twoLeafStarCentre.real {(false, false)} = 0 := by
    norm_num [twoLeafStarCentre, measureReal_def, smul_apply]
  have h01 : twoLeafStarCentre.real {(false, true)} = 1 / 2 := by
    norm_num [twoLeafStarCentre, measureReal_def, smul_apply]
  have h10 : twoLeafStarCentre.real {(true, false)} = 1 / 2 := by
    norm_num [twoLeafStarCentre, measureReal_def, smul_apply]
  have h11 : twoLeafStarCentre.real {(true, true)} = 0 := by
    norm_num [twoLeafStarCentre, measureReal_def, smul_apply]
  rw [h00, h01, h10, h11, sub_zero, sub_zero]
  simpa only [add_assoc, add_left_comm, add_comm] using two_leaf_star_minimax
    (ρ.real {(false, false)}) (ρ.real {(false, true)}) (ρ.real {(true, false)})
    (ρ.real {(true, true)}) h₀ h₃ (by linarith only [hmass])

/-- The explicit three-atom law is normalized and attains all three one-third errors. -/
theorem two_leaf_star_native_attains :
    IsProbabilityMeasure twoLeafStarJoint ∧
      (∑ z, |twoLeafStarJoint.real {z} - twoLeafStarCentre.real {z}|) / 2 = 1 / 3 ∧
      (∑ b, |(twoLeafStarJoint.map Prod.fst).real {b} - (Measure.dirac false).real {b}|) / 2 =
        1 / 3 ∧
      (∑ b, |(twoLeafStarJoint.map Prod.snd).real {b} - (Measure.dirac false).real {b}|) / 2 =
        1 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    norm_num [twoLeafStarJoint, smul_apply]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · rw [Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, twoLeafStarCentre, twoLeafStarJoint, measureReal_def, smul_apply]
  · simp only [twoLeafStarJoint, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac' measurable_fst]
    norm_num [Fintype.sum_bool, measureReal_def, smul_apply]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  · simp only [twoLeafStarJoint, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac' measurable_snd]
    norm_num [Fintype.sum_bool, measureReal_def, smul_apply]
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

end

end MeasureTheory
