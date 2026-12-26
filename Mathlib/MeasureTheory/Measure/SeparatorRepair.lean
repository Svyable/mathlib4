/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.FiniteVariation
public import Mathlib.MeasureTheory.Measure.MarginalGluing

/-!
# Exact finite separator repair

Changing a prescribed pushforward of a finite atomic measure costs exactly the sum of
absolute changes in the separator masses, measured in the same singleton-mass norm.
Rescaling each old positive fiber preserves its conditional proportions. Newly occupied
zero-mass fibers use a point in that fiber; the hypothesis only requires such a point for
nonzero target masses. No total variation distance definition is introduced.
-/

public section

open Set Finset
open scoped ENNReal

namespace MeasureTheory

noncomputable section

variable {α β : Type*} [Fintype α]

open Classical in
private def fiber (f : α → β) (b : β) : Finset α :=
  Finset.univ.filter fun a ↦ f a = b

@[simp] private theorem mem_fiber (f : α → β) (b : β) (a : α) :
    a ∈ fiber f b ↔ f a = b := by
  classical
  simp [fiber]

private def fiberMass (p : α → ℝ) (f : α → β) (b : β) : ℝ :=
  ∑ a ∈ fiber f b, p a

open Classical in
private def repairWeight (p : α → ℝ) (q : β → ℝ) (f : α → β)
    (d : ∀ b, q b ≠ 0 → α) (a : α) : ℝ :=
  if fiberMass p f (f a) = 0 then
    if h : q (f a) = 0 then 0
    else if a = d (f a) h then q (f a) else 0
  else q (f a) * (p a / fiberMass p f (f a))

private theorem fiberMass_nonneg {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (f : α → β) (b : β) :
    0 ≤ fiberMass p f b := sum_nonneg fun a _ ↦ hp a

private theorem repairWeight_nonneg {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b)
    (f : α → β) (d : ∀ b, q b ≠ 0 → α) (a : α) :
    0 ≤ repairWeight p q f d a := by
  classical
  unfold repairWeight
  split_ifs <;> first | exact le_rfl | exact hq _ |
    exact mul_nonneg (hq _) (div_nonneg (hp _) (fiberMass_nonneg hp f _))

private theorem repairWeight_sum_fiber {p : α → ℝ} {q : β → ℝ} (f : α → β)
    (d : ∀ b, q b ≠ 0 → α) (hd : ∀ b h, f (d b h) = b) (b : β) :
    ∑ a ∈ fiber f b, repairWeight p q f d a = q b := by
  classical
  by_cases hm : fiberMass p f b = 0
  · by_cases hq : q b = 0
    · calc
        _ = ∑ _a ∈ fiber f b, 0 := by
          apply sum_congr rfl
          intro a ha
          simp [repairWeight, (mem_fiber f b a).1 ha, hm, hq]
        _ = q b := by simp [hq]
    · calc
        _ = ∑ a ∈ fiber f b, if a = d b hq then q b else 0 := by
          apply sum_congr rfl
          intro a ha
          simp [repairWeight, (mem_fiber f b a).1 ha, hm, hq]
        _ = q b := by
          rw [sum_eq_single (d b hq)]
          · simp
          · intro a _ ha
            simp [ha]
          · intro h
            exact (h ((mem_fiber f b _).2 (hd b hq))).elim
  · calc
      _ = ∑ a ∈ fiber f b, q b * (p a / fiberMass p f b) := by
        apply sum_congr rfl
        intro a ha
        simp [repairWeight, (mem_fiber f b a).1 ha, hm]
      _ = q b * (fiberMass p f b / fiberMass p f b) := by
        rw [← mul_sum, ← sum_div]
        rfl
      _ = q b := by rw [div_self hm, mul_one]

private theorem repairWeight_abs_sum_fiber {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (f : α → β)
    (d : ∀ b, q b ≠ 0 → α) (hd : ∀ b h, f (d b h) = b) (b : β) :
    ∑ a ∈ fiber f b, |repairWeight p q f d a - p a| = |q b - fiberMass p f b| := by
  classical
  by_cases hm : fiberMass p f b = 0
  · have hz (a : α) (ha : a ∈ fiber f b) : p a = 0 := by
      have hle : p a ≤ fiberMass p f b := single_le_sum (fun x _ ↦ hp x) ha
      exact le_antisymm (hle.trans hm.le) (hp a)
    calc
      _ = ∑ a ∈ fiber f b, repairWeight p q f d a := by
        apply sum_congr rfl
        intro a ha
        rw [hz a ha, sub_zero, abs_of_nonneg (repairWeight_nonneg hp hq f d a)]
      _ = q b := repairWeight_sum_fiber f d hd b
      _ = _ := by rw [hm, sub_zero, abs_of_nonneg (hq b)]
  · calc
      _ = ∑ a ∈ fiber f b, |q b - fiberMass p f b| * (p a / fiberMass p f b) := by
        apply sum_congr rfl
        intro a ha
        have hre : repairWeight p q f d a = q b * (p a / fiberMass p f b) := by
          simp [repairWeight, (mem_fiber f b a).1 ha, hm]
        rw [hre]
        calc
          _ = |(q b - fiberMass p f b) * (p a / fiberMass p f b)| := by
            congr 1
            field_simp
          _ = _ := by rw [abs_mul, abs_of_nonneg (div_nonneg (hp a) (fiberMass_nonneg hp f b))]
      _ = |q b - fiberMass p f b| * (fiberMass p f b / fiberMass p f b) := by
        rw [← mul_sum, ← sum_div]
        rfl
      _ = _ := by rw [div_self hm, mul_one]

private theorem repairWeight_abs_sum [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ b, 0 ≤ q b) (f : α → β)
    (d : ∀ b, q b ≠ 0 → α) (hd : ∀ b h, f (d b h) = b) :
    ∑ a, |repairWeight p q f d a - p a| = ∑ b, |q b - fiberMass p f b| := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ |repairWeight p q f d a - p a|)]
  exact sum_congr rfl fun b _ ↦ repairWeight_abs_sum_fiber hp hq f d hd b

variable [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]

private theorem fiberMass_measureReal_map (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → β) (hf : Measurable f) (b : β) :
    fiberMass (fun a ↦ μ.real {a}) f b = (μ.map f).real {b} := by
  classical
  rw [fiberMass, sum_measureReal_singleton, map_measureReal_apply hf (measurableSet_singleton b)]
  congr 1
  ext a
  simp

variable [Fintype β]

/-- Prescribing a new separator pushforward has an unavoidable cost: projecting cannot
increase the sum of absolute singleton-mass changes. -/
theorem sum_abs_measureReal_singleton_map_le (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β) (hf : Measurable f) :
    (∑ b, |(μ.map f).real {b} - (ν.map f).real {b}|) ≤
      ∑ a, |μ.real {a} - ν.real {a}| := by
  classical
  simp_rw [← fiberMass_measureReal_map μ f hf, ← fiberMass_measureReal_map ν f hf]
  rw [← Finset.sum_fiberwise Finset.univ f (fun a ↦ |μ.real {a} - ν.real {a}|)]
  apply sum_le_sum
  intro b _
  rw [fiberMass, fiberMass, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- A separator law can be imposed by an exact minimal-cost finite measure repair.
Every positive old fiber keeps its conditional singleton proportions. The target may
occupy a previously empty fiber provided that fiber contains a point. -/
theorem exists_measure_repair (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β) (hf : Measurable f)
    (hcover : ∀ b, ν.real {b} ≠ 0 → ∃ a, f a = b) :
    ∃ ρ : Measure α, IsFiniteMeasure ρ ∧ ρ.map f = ν ∧
      (∑ a, |ρ.real {a} - μ.real {a}|) = ∑ b, |ν.real {b} - (μ.map f).real {b}| ∧
      ∀ a, (μ.map f).real {f a} ≠ 0 →
        ρ.real {a} = ν.real {f a} * (μ.real {a} / (μ.map f).real {f a}) := by
  classical
  let p : α → ℝ := fun a ↦ μ.real {a}
  let q : β → ℝ := fun b ↦ ν.real {b}
  choose d hd using hcover
  let w := repairWeight p q f d
  have hw := repairWeight_nonneg (p := p) (q := q)
    (fun a ↦ measureReal_nonneg) (fun b ↦ measureReal_nonneg) f d
  let ρ : Measure α := Measure.sum fun a : α ↦ ENNReal.ofReal (w a) • Measure.dirac a
  have hfinite : IsFiniteMeasure ρ := ⟨by
    change Measure.sum (fun a : α ↦ ENNReal.ofReal (w a) • Measure.dirac a) Set.univ < ⊤
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hatom (a : α) : ρ.real {a} = w a := by
    change (Measure.sum (fun a : α ↦ ENNReal.ofReal (w a) • Measure.dirac a) {a}).toReal = w a
    rw [Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (hw a)]
  have hmap : ρ.map f = ν := by
    apply ext_iff_measureReal_singleton.2
    intro b
    rw [← fiberMass_measureReal_map ρ f hf b, fiberMass]
    simp_rw [hatom]
    exact repairWeight_sum_fiber f d hd b
  refine ⟨ρ, hfinite, hmap, ?_, ?_⟩
  · simp_rw [hatom, ← fiberMass_measureReal_map μ f hf]
    exact repairWeight_abs_sum (p := p) (q := q)
      (fun a ↦ measureReal_nonneg) (fun b ↦ measureReal_nonneg) f d hd
  · intro a ha
    have hm : fiberMass p f (f a) ≠ 0 := by
      simpa only [p, fiberMass_measureReal_map μ f hf] using ha
    rw [hatom, ← fiberMass_measureReal_map μ f hf]
    simp [w, repairWeight, p, q, hm]

/-- For equal total masses, the exact repair cost is also a bound on every payoff difference
with the prescribed range, using the existing finite-measure payoff theorem. -/
theorem exists_measure_repair_payoff (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → β) (hf : Measurable f)
    (hcover : ∀ b, ν.real {b} ≠ 0 → ∃ a, f a = b)
    (hmass : μ.real Set.univ = ν.real Set.univ) :
    ∃ ρ : Measure α, IsFiniteMeasure ρ ∧ ρ.map f = ν ∧
      (∑ a, |ρ.real {a} - μ.real {a}|) = ∑ b, |ν.real {b} - (μ.map f).real {b}| ∧
      ∀ (u : α → ℝ) (l h : ℝ), (∀ a, l ≤ u a) → (∀ a, u a ≤ h) →
        |(∫ a, u a ∂ρ) - ∫ a, u a ∂μ| ≤
          (∑ b, |ν.real {b} - (μ.map f).real {b}|) / 2 * (h - l) := by
  obtain ⟨ρ, hfin, hmap, hcost, _⟩ := exists_measure_repair μ ν f hf hcover
  have hρ : ρ.real Set.univ = μ.real Set.univ := by
    rw [hmass, ← hmap, map_measureReal_apply hf MeasurableSet.univ, preimage_univ]
  refine ⟨ρ, hfin, hmap, hcost, ?_⟩
  intro u l h hl hu
  rw [← hcost]
  exact abs_integral_sub_integral_le_half_sum_abs_measureReal_singleton_mul ρ μ hρ u l h hl hu

end

namespace FiniteMeasure

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]

/-- Two overlapping scopes can be joined while leaving the left law exact and changing
the right law by precisely their initial separator discrepancy. Only occupied target fibers
need an extension to the right scope. -/
theorem exists_map_restrict₂_union_repair (S T : Finset V)
    [Fintype ((i : T) → A i)] [Fintype ((i : ↥(S ∩ T)) → A i)]
    [MeasurableSingletonClass ((i : T) → A i)]
    [MeasurableSingletonClass ((i : ↥(S ∩ T)) → A i)]
    (p : FiniteMeasure ((i : S) → A i)) (q : FiniteMeasure ((i : T) → A i))
    (hcover : ∀ b,
      (p.map (Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_left)).toMeasure.real {b} ≠ 0 →
      ∃ a : (i : T) → A i, Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_right a = b) :
    ∃ r : FiniteMeasure ((i : ↥(S ∪ T)) → A i),
      r.map (Finset.restrict₂ subset_union_left) = p ∧
      (∑ a, |(r.map (Finset.restrict₂ (π := A) (s := T) subset_union_right)).toMeasure.real {a} -
        q.toMeasure.real {a}|) =
        ∑ b, |(p.map (Finset.restrict₂ (π := A)
            (s := S ∩ T) inter_subset_left)).toMeasure.real {b} -
          (q.map (Finset.restrict₂ (π := A)
            (s := S ∩ T) inter_subset_right)).toMeasure.real {b}| := by
  let f := Finset.restrict₂ (π := A) (s := S ∩ T) (t := T) inter_subset_right
  let target := p.map (Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_left)
  obtain ⟨ρ, hfinite, hmap, hcost, _⟩ :=
    exists_measure_repair q.toMeasure target.toMeasure f (Finset.measurable_restrict₂ _) hcover
  let q' : FiniteMeasure ((i : T) → A i) := ⟨ρ, hfinite⟩
  have hsep : p.map (Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_left) =
      q'.map f := by
    apply toMeasure_injective
    exact hmap.symm
  obtain ⟨r, hp, hq⟩ := (exists_map_restrict₂_union_iff S T p q').2 hsep
  refine ⟨r, hp, ?_⟩
  rw [hq]
  exact hcost

end FiniteMeasure

end MeasureTheory
