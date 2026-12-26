/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Complement-preserving marginal replacement

For finite product measures, replacing one coordinate's marginal while preserving
the entire other marginal has exactly the same minimum cost as replacing the
first marginal alone. Excess mass is removed proportionally within each surplus
row and redistributed into deficit rows without changing the column totals.
-/

public section

open Finset Set
open scoped ENNReal

namespace MeasureTheory

noncomputable section

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem exists_balanced_table_replacement (p : X → Y → ℝ) (q : X → ℝ)
    (hp : ∀ x y, 0 ≤ p x y) (hq : ∀ x, 0 ≤ q x)
    (hmass : ∑ x, ∑ y, p x y = ∑ x, q x) :
    ∃ w : X → Y → ℝ, (∀ x y, 0 ≤ w x y) ∧
      (∀ x, ∑ y, w x y = q x) ∧ (∀ y, ∑ x, w x y = ∑ x, p x y) ∧
      (∑ x, ∑ y, |w x y - p x y|) = ∑ x, |q x - ∑ y, p x y| := by
  classical
  let R (x : X) := ∑ y, p x y
  let S (x : X) := R x - min (R x) (q x)
  let D (x : X) := q x - min (R x) (q x)
  let rem (x : X) (y : Y) := (S x / R x) * p x y
  let C (y : Y) := ∑ x, rem x y
  let T := ∑ x, D x
  have hR (x : X) : 0 ≤ R x := sum_nonneg fun y _ ↦ hp x y
  have hS (x : X) : 0 ≤ S x := sub_nonneg.mpr (min_le_left _ _)
  have hD (x : X) : 0 ≤ D x := sub_nonneg.mpr (min_le_right _ _)
  have hSR (x : X) : S x ≤ R x := by
    dsimp [S]
    linarith only [le_min (hR x) (hq x)]
  have hrem (x : X) (y : Y) : 0 ≤ rem x y :=
    mul_nonneg (div_nonneg (hS x) (hR x)) (hp x y)
  have hremle (x : X) (y : Y) : rem x y ≤ p x y := by
    by_cases h : R x = 0
    · simp [rem, h, hp x y]
    · have hpos : 0 < R x := lt_of_le_of_ne (hR x) (Ne.symm h)
      exact mul_le_of_le_one_left (hp x y) ((div_le_one hpos).2 (hSR x))
  have hremSum (x : X) : ∑ y, rem x y = S x := by
    change (∑ y, (S x / R x) * p x y) = S x
    rw [← mul_sum]
    change S x / R x * R x = S x
    by_cases h : R x = 0
    · simp [S, h, min_eq_left (hq x)]
    · field_simp
  have hT : 0 ≤ T := sum_nonneg fun x _ ↦ hD x
  have hC (y : Y) : 0 ≤ C y := sum_nonneg fun x _ ↦ hrem x y
  have hCsum : ∑ y, C y = T := by
    change (∑ y, ∑ x, rem x y) = ∑ x, D x
    rw [sum_comm]
    simp_rw [hremSum]
    dsimp [S, D]
    rw [sum_sub_distrib, sum_sub_distrib]
    exact congrArg (fun a ↦ a - ∑ x, min (R x) (q x)) hmass
  let add (x : X) (y : Y) := (D x / T) * C y
  have hadd (x : X) (y : Y) : 0 ≤ add x y :=
    mul_nonneg (div_nonneg (hD x) hT) (hC y)
  have haddRow (x : X) : ∑ y, add x y = D x := by
    change (∑ y, (D x / T) * C y) = D x
    rw [← mul_sum, hCsum]
    by_cases h : T = 0
    · have hz : D x = 0 := le_antisymm
        ((single_le_sum (fun i _ ↦ hD i) (mem_univ x) : D x ≤ T).trans h.le) (hD x)
      simp [h, hz]
    · field_simp
  have haddCol (y : Y) : ∑ x, add x y = C y := by
    change (∑ x, (D x / T) * C y) = C y
    rw [← sum_mul, ← sum_div]
    change T / T * C y = C y
    by_cases h : T = 0
    · have hz : C y = 0 := le_antisymm
        ((single_le_sum (fun i _ ↦ hC i) (mem_univ y)).trans (hCsum.trans h).le) (hC y)
      simp [h, hz]
    · rw [div_self h, one_mul]
  let w (x : X) (y : Y) := p x y - rem x y + add x y
  refine ⟨w, fun x y ↦ add_nonneg (sub_nonneg.mpr (hremle x y)) (hadd x y), ?_, ?_, ?_⟩
  · intro x
    dsimp [w]
    rw [sum_add_distrib, sum_sub_distrib, hremSum, haddRow]
    change R x - S x + D x = q x
    dsimp [S, D]
    ring
  · intro y
    dsimp [w]
    rw [sum_add_distrib, sum_sub_distrib, haddCol]
    change (∑ x, p x y) - C y + C y = ∑ x, p x y
    ring
  · apply sum_congr rfl
    intro x _
    by_cases h : R x ≤ q x
    · have hz : S x = 0 := by simp [S, min_eq_left h]
      have hz' (y : Y) : rem x y = 0 := by simp [rem, hz]
      calc
        _ = ∑ y, add x y := by
          apply sum_congr rfl
          intro y _
          simp [w, hz', abs_of_nonneg (hadd x y)]
        _ = D x := haddRow x
        _ = _ := by
          change D x = |q x - R x|
          simp [D, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · have h' : q x ≤ R x := le_of_lt (lt_of_not_ge h)
      have hz : D x = 0 := by simp [D, min_eq_right h']
      have hz' (y : Y) : add x y = 0 := by simp [add, hz]
      calc
        _ = ∑ y, rem x y := by
          apply sum_congr rfl
          intro y _
          rw [show w x y - p x y = -rem x y by simp [w, hz']]
          rw [abs_neg, abs_of_nonneg (hrem x y)]
        _ = S x := hremSum x
        _ = _ := by
          change S x = |q x - R x|
          simp [S, min_eq_right h', abs_of_nonpos (sub_nonpos.mpr h')]

variable [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

omit [Fintype X] in
private theorem row_mass (μ : Measure (X × Y)) [IsFiniteMeasure μ] (x : X) :
    (μ.map Prod.fst).real {x} = ∑ y, μ.real {(x, y)} := by
  classical
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton x)]
  have he : (Prod.fst : X × Y → X) ⁻¹' ({x} : Set X) =
      ↑(Finset.univ.image fun y : Y ↦ (x, y)) := by
    ext z
    simp [Prod.ext_iff, eq_comm]
  -- Direct summation over the injective row enumeration.
  rw [he, ← sum_measureReal_singleton, sum_image]
  intro a _ b _ h
  exact congrArg Prod.snd h

omit [Fintype Y] in
private theorem col_mass (μ : Measure (X × Y)) [IsFiniteMeasure μ] (y : Y) :
    (μ.map Prod.snd).real {y} = ∑ x, μ.real {(x, y)} := by
  classical
  rw [map_measureReal_apply measurable_snd (measurableSet_singleton y)]
  have he : (Prod.snd : X × Y → Y) ⁻¹' ({y} : Set Y) =
      ↑(Finset.univ.image fun x : X ↦ (x, y)) := by
    ext z
    simp [Prod.ext_iff, eq_comm]
  rw [he, ← sum_measureReal_singleton, sum_image]
  intro a _ b _ h
  exact congrArg Prod.fst h

private theorem exists_measure_complement_preserving_replacement_aux
    (μ : Measure (X × Y)) (ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ.real Set.univ = ν.real Set.univ) :
    ∃ ρ : Measure (X × Y), IsFiniteMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      ρ.map Prod.snd = μ.map Prod.snd ∧
      (∑ z, |ρ.real {z} - μ.real {z}|) = (∑ x, |ν.real {x} - (μ.map Prod.fst).real {x}|) ∧
      ∀ (η : Measure (X × Y)) [IsFiniteMeasure η], η.map Prod.fst = ν →
        (∑ x, |ν.real {x} - (μ.map Prod.fst).real {x}|) ≤ ∑ z, |η.real {z} - μ.real {z}| := by
  classical
  let p (x : X) (y : Y) := μ.real {(x, y)}
  let q (x : X) := ν.real {x}
  have hmass' : ∑ x, ∑ y, p x y = ∑ x, q x := by
    simp only [p, q]
    rw [← Fintype.sum_prod_type (fun z : X × Y ↦ μ.real {z})]
    rw [sum_measureReal_singleton, sum_measureReal_singleton]
    simpa using hmass
  obtain ⟨w, hw, hr, hc, he⟩ :=
    exists_balanced_table_replacement p q (fun _ _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_nonneg) hmass'
  let ρ : Measure (X × Y) := Measure.sum fun z : X × Y ↦
    ENNReal.ofReal (w z.1 z.2) • Measure.dirac z
  have hfin : IsFiniteMeasure ρ := ⟨by
    change Measure.sum (fun z : X × Y ↦ ENNReal.ofReal (w z.1 z.2) • Measure.dirac z)
      Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hatom (z : X × Y) : ρ.real {z} = w z.1 z.2 := by
    change (Measure.sum (fun v : X × Y ↦
      ENNReal.ofReal (w v.1 v.2) • Measure.dirac v) {z}).toReal = _
    rw [Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw _ _)]
  refine ⟨ρ, hfin, ?_, ?_, ?_, ?_⟩
  · apply ext_iff_measureReal_singleton.2
    intro x
    rw [row_mass]
    simpa only [hatom, q] using hr x
  · apply ext_iff_measureReal_singleton.2
    intro y
    rw [col_mass, col_mass]
    simpa only [hatom, p] using hc y
  · rw [Fintype.sum_prod_type]
    simp_rw [hatom, row_mass]
    exact he
  · intro η _ hη
    rw [← hη]
    simp_rw [row_mass]
    rw [Fintype.sum_prod_type]
    apply sum_le_sum
    intro x _
    rw [← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _

omit [Fintype X] [Fintype Y] in
/-- Replacing a marginal of a finite product measure can preserve the entire complementary
marginal at exactly the total variation cost of replacing the first marginal alone.
This cost is minimal among all replacements of the first marginal, even those that do
not preserve the complementary marginal. -/
theorem exists_measure_complement_preserving_replacement [Finite X] [Finite Y]
    (μ : Measure (X × Y)) (ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ.real Set.univ = ν.real Set.univ) :
    ∃ ρ : Measure (X × Y), IsFiniteMeasure ρ ∧ ρ.map Prod.fst = ν ∧
      ρ.map Prod.snd = μ.map Prod.snd ∧ tvDist ρ μ = tvDist ν (μ.map Prod.fst) ∧
      ∀ (η : Measure (X × Y)) [IsFiniteMeasure η], η.map Prod.fst = ν →
        tvDist ν (μ.map Prod.fst) ≤ tvDist η μ := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨ρ, hfin, h₁, h₂, hc, hmin⟩ :=
    exists_measure_complement_preserving_replacement_aux μ ν hmass
  refine ⟨ρ, hfin, h₁, h₂, ?_, ?_⟩
  · simpa only [tvDist_eq_sum_abs_measureReal_singleton] using hc
  · intro η _ hη
    simpa only [tvDist_eq_sum_abs_measureReal_singleton] using hmin η hη

end

end MeasureTheory
