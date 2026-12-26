/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.SeparatorRepair

/-!
# Balanced separator repair

When both original measures may change, choosing the arithmetic midpoint of their
separator laws realizes half the original separator discrepancy on each side. No smaller
maximum is possible, even for a coupling with an arbitrary separator law.
-/

public section

open Set Finset
open scoped NNReal ENNReal

namespace MeasureTheory

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]

omit [Fintype γ] [MeasurableSingletonClass γ] in
private theorem half_add_measureReal (μ ν : Measure γ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set γ) :
    (((1 / 2 : ℝ≥0) • (μ + ν)) : Measure γ).real s = (μ.real s + ν.real s) / 2 := by
  rw [measureReal_def, smul_apply, ENNReal.toReal_smul,
    ← measureReal_def, measureReal_add_apply]
  norm_num [NNReal.smul_def, smul_eq_mul, div_eq_mul_inv, mul_comm]
  ring

private theorem abs_midpoint_left (x y : ℝ) : |(x + y) / 2 - x| = |x - y| / 2 := by
  rw [show (x + y) / 2 - x = (y - x) / 2 by ring, abs_div, abs_sub_comm y x,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem abs_midpoint_right (x y : ℝ) : |(x + y) / 2 - y| = |x - y| / 2 := by
  rw [show (x + y) / 2 - y = (x - y) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Two finite atomic measures can be repaired symmetrically and coupled over a common
separator. Each local singleton-mass error is exactly one half of their original
separator singleton-mass discrepancy. A target-positive separator fiber must be inhabited
on both sides. -/
theorem exists_balanced_separator_coupling (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → γ) (g : β → γ)
    (hf : Measurable f) (hg : Measurable g)
    (hcover : ∀ c, (μ.map f).real {c} ≠ 0 ∨ (ν.map g).real {c} ≠ 0 →
      (∃ a, f a = c) ∧ (∃ b, g b = c)) :
    ∃ ρ : Measure (α × β), IsFiniteMeasure ρ ∧
      (fun z : α × β ↦ f z.1) =ᵐ[ρ] (fun z ↦ g z.2) ∧
      (∑ a, |(ρ.map Prod.fst).real {a} - μ.real {a}|) =
        (∑ c, |(μ.map f).real {c} - (ν.map g).real {c}|) / 2 ∧
      (∑ b, |(ρ.map Prod.snd).real {b} - ν.real {b}|) =
        (∑ c, |(μ.map f).real {c} - (ν.map g).real {c}|) / 2 := by
  let τ : Measure γ := (1 / 2 : ℝ≥0) • (μ.map f + ν.map g)
  have hfin : IsFiniteMeasure τ := by unfold τ; infer_instance
  have hτ (c : γ) : τ.real {c} = ((μ.map f).real {c} + (ν.map g).real {c}) / 2 :=
    half_add_measureReal _ _ _
  have htarget (c : γ) (h : τ.real {c} ≠ 0) :
      (μ.map f).real {c} ≠ 0 ∨ (ν.map g).real {c} ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (by rw [hτ, hc.1, hc.2, add_zero, zero_div])
  obtain ⟨p, hpfin, hp, hpcost, _⟩ :=
    exists_measure_repair μ τ f hf (fun c hc ↦ (hcover c (htarget c hc)).1)
  obtain ⟨q, hqfin, hq, hqcost, _⟩ :=
    exists_measure_repair ν τ g hg (fun c hc ↦ (hcover c (htarget c hc)).2)
  obtain ⟨ρ, hρp, hρq, hρ⟩ :=
    (Measure.exists_coupling_iff_map_eq_of_countable p q hf hg).2 (hp.trans hq.symm)
  have hρmapfin : IsFiniteMeasure (ρ.map Prod.fst) := by rw [hρp]; infer_instance
  have hρfin := Measure.isFiniteMeasure_of_map (μ := ρ) measurable_fst.aemeasurable
  refine ⟨ρ, hρfin, hρ, ?_, ?_⟩
  · rw [hρp, hpcost, sum_div]
    exact sum_congr rfl fun c _ ↦ by rw [hτ, abs_midpoint_left]
  · rw [hρq, hqcost, sum_div]
    exact sum_congr rfl fun c _ ↦ by rw [hτ, abs_midpoint_right]

/-- The original separator discrepancy is a lower bound on the sum of the two local
repair errors for any agreement-supported coupling, so the symmetric repair is minimax
optimal. -/
theorem separator_discrepancy_le_sum_repair (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (f : α → γ) (g : β → γ)
    (hf : Measurable f) (hg : Measurable g) (ρ : Measure (α × β)) [IsFiniteMeasure ρ]
    (hρ : (fun z : α × β ↦ f z.1) =ᵐ[ρ] (fun z ↦ g z.2)) :
    (∑ c, |(μ.map f).real {c} - (ν.map g).real {c}|) ≤
      (∑ a, |(ρ.map Prod.fst).real {a} - μ.real {a}|) +
        ∑ b, |(ρ.map Prod.snd).real {b} - ν.real {b}| := by
  have hsep : (ρ.map Prod.fst).map f = (ρ.map Prod.snd).map g := by
    rw [Measure.map_map hf measurable_fst, Measure.map_map hg measurable_snd]
    exact Measure.map_congr hρ
  have hl := sum_abs_measureReal_singleton_map_le (ρ.map Prod.fst) μ f hf
  have hr := sum_abs_measureReal_singleton_map_le (ρ.map Prod.snd) ν g hg
  calc
    _ ≤ ∑ c, (|((ρ.map Prod.fst).map f).real {c} - (μ.map f).real {c}| +
      |((ρ.map Prod.snd).map g).real {c} - (ν.map g).real {c}|) := by
      apply sum_le_sum
      intro c _
      rw [hsep, abs_sub_comm (((ρ.map Prod.snd).map g).real {c}) ((μ.map f).real {c})]
      exact abs_sub_le _ _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hl hr

end

namespace FiniteMeasure

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]

/-- The error of an inserted scope is at most its parent's existing error plus the
unrepaired separator discrepancy. The entire old joint measure is preserved.
The common separator must be contained in the parent (running intersection). -/
theorem exists_union_repair_le_parent (S T P : Finset V) (hP : P ⊆ S)
    (hrun : S ∩ T ⊆ P)
    [Fintype ((i : T) → A i)] [Fintype ((i : P) → A i)]
    [Fintype ((i : ↥(S ∩ T)) → A i)]
    [MeasurableSingletonClass ((i : T) → A i)]
    [MeasurableSingletonClass ((i : P) → A i)]
    [MeasurableSingletonClass ((i : ↥(S ∩ T)) → A i)]
    (w : FiniteMeasure ((i : S) → A i)) (p : FiniteMeasure ((i : P) → A i))
    (q : FiniteMeasure ((i : T) → A i))
    (hcover : ∀ b,
      (w.map (Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_left)).toMeasure.real {b} ≠ 0 →
      ∃ a : (i : T) → A i, Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_right a = b) :
    ∃ r : FiniteMeasure ((i : ↥(S ∪ T)) → A i),
      r.map (Finset.restrict₂ subset_union_left) = w ∧
      (∑ a, |(r.map (Finset.restrict₂ (π := A) (s := T) subset_union_right)).toMeasure.real {a} -
        q.toMeasure.real {a}|) ≤
        (∑ a, |(w.map (Finset.restrict₂ (π := A) hP)).toMeasure.real {a} -
          p.toMeasure.real {a}|) +
        ∑ b, |(p.map (Finset.restrict₂ (π := A) hrun)).toMeasure.real {b} -
          (q.map (Finset.restrict₂ (π := A)
            (s := S ∩ T) inter_subset_right)).toMeasure.real {b}| := by
  let u := w.map (Finset.restrict₂ (π := A) hP)
  let f := Finset.restrict₂ (π := A) hrun
  let g := Finset.restrict₂ (π := A) (s := S ∩ T) (t := T) inter_subset_right
  have hsep : w.map (Finset.restrict₂ (π := A) (s := S ∩ T) inter_subset_left) =
      u.map f := by
    apply toMeasure_injective
    change (w : Measure ((i : S) → A i)).map (Finset.restrict₂ inter_subset_left) =
      ((w : Measure ((i : S) → A i)).map (Finset.restrict₂ hP)).map f
    rw [Measure.map_map (Finset.measurable_restrict₂ _) (Finset.measurable_restrict₂ _),
      Finset.restrict₂_comp_restrict₂]
  obtain ⟨r, hr, hcost⟩ := exists_map_restrict₂_union_repair S T w q hcover
  refine ⟨r, hr, ?_⟩
  rw [hcost, hsep]
  have hcontract := sum_abs_measureReal_singleton_map_le u.toMeasure p.toMeasure f
    (Finset.measurable_restrict₂ hrun)
  calc
    _ ≤ ∑ b, (|(u.map f).toMeasure.real {b} - (p.map f).toMeasure.real {b}| +
        |(p.map f).toMeasure.real {b} - (q.map g).toMeasure.real {b}|) :=
      sum_le_sum fun b _ ↦ abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add hcontract le_rfl

end FiniteMeasure

end MeasureTheory
