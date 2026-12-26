/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.RootedRepair

/-!
# Midpoint mixing for rooted repair witnesses

Convex combinations preserve normalization and mix the marginal-error bounds convexly.
The midpoint of a diameter edge yields a radius of half the diameter when the two
rooted error bounds obey the edge-side path identities. Those geometric identities
are explicit hypotheses here; the construction does not assert that a given tree
has already been rerooted or that its diameter path has been found.
-/

public section

open Set Finset
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

private theorem mixture_real (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (c d : ℝ≥0) (s : Set Ω) :
    (c • μ + d • ν : Measure Ω).real s = (c : ℝ) * μ.real s + (d : ℝ) * ν.real s := by
  rw [measureReal_add_apply]
  simp only [measureReal_def, smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]

/-- Normalized measures stay normalized under a two-term convex mixture. -/
theorem isProbabilityMeasure_convex_mix (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c d : ℝ≥0) (h : c + d = 1) :
    IsProbabilityMeasure (c • μ + d • ν : Measure Ω) := by
  constructor
  simp only [Measure.add_apply, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  rw [← ENNReal.coe_add, h, ENNReal.coe_one]

/-- The singleton-mass error of a convex mixture is bounded by the corresponding
convex combination of singleton-mass errors. -/
theorem sum_abs_measureReal_singleton_convex_mix_le [Fintype α]
    (μ ν τ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (c d : ℝ≥0) (h : c + d = 1) :
    (∑ a, |(c • μ + d • ν : Measure α).real {a} - τ.real {a}|) ≤
      (c : ℝ) * (∑ a, |μ.real {a} - τ.real {a}|) +
        (d : ℝ) * ∑ a, |ν.real {a} - τ.real {a}| := by
  have hreal : (c : ℝ) + (d : ℝ) = 1 := by exact_mod_cast h
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [mixture_real]
  have he : (c : ℝ) * μ.real {a} + (d : ℝ) * ν.real {a} - τ.real {a} =
      (c : ℝ) * (μ.real {a} - τ.real {a}) + (d : ℝ) * (ν.real {a} - τ.real {a}) := by
    linear_combination (-τ.real {a}) * hreal
  rw [he]
  calc
    _ ≤ |(c : ℝ) * (μ.real {a} - τ.real {a})| +
        |(d : ℝ) * (ν.real {a} - τ.real {a})| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg c.coe_nonneg, abs_of_nonneg d.coe_nonneg]

/-- A mixture of two joint probability witnesses has marginal errors bounded by
the convex combination of the two original local errors. -/
theorem exists_mixed_marginal_budget {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (X i)]
    (w₀ w₁ : Measure Ω) [IsProbabilityMeasure w₀] [IsProbabilityMeasure w₁]
    (f : ∀ i, Ω → X i) (hf : ∀ i, Measurable (f i))
    (q : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (q i)]
    (b₀ b₁ : I → ℝ)
    (h₀ : ∀ i, (∑ a, |(w₀.map (f i)).real {a} - (q i).real {a}|) / 2 ≤ b₀ i)
    (h₁ : ∀ i, (∑ a, |(w₁.map (f i)).real {a} - (q i).real {a}|) / 2 ≤ b₁ i)
    (c d : ℝ≥0) (h : c + d = 1) :
    ∃ w : Measure Ω, IsProbabilityMeasure w ∧
      ∀ i, (∑ a, |(w.map (f i)).real {a} - (q i).real {a}|) / 2 ≤
        (c : ℝ) * b₀ i + (d : ℝ) * b₁ i := by
  refine ⟨c • w₀ + d • w₁, isProbabilityMeasure_convex_mix w₀ w₁ c d h, ?_⟩
  intro i
  rw [Measure.map_add _ _ (hf i), Measure.map_smul _ (hf i).aemeasurable,
    Measure.map_smul _ (hf i).aemeasurable]
  have hm := sum_abs_measureReal_singleton_convex_mix_le
    (w₀.map (f i)) (w₁.map (f i)) (q i) c d h
  have h₀' := mul_le_mul_of_nonneg_left (h₀ i) c.coe_nonneg
  have h₁' := mul_le_mul_of_nonneg_left (h₁ i) d.coe_nonneg
  linarith only [hm, h₀', h₁']

/-- The scalar midpoint edge geometry: if the root distances satisfy one of
the two edge-side identities, their midpoint-weighted average is at most half
the diameter. -/
theorem diameter_midpoint_budget_le (D L A B x y : ℝ) (c d : ℝ≥0)
    (hw : c + d = 1) (hD : A + L + B = D) (hm : (d : ℝ) * L = D / 2 - A)
    (hside : (y = x + L ∧ x + L + B ≤ D) ∨ (x = y + L ∧ y + L + A ≤ D)) :
    (c : ℝ) * x + (d : ℝ) * y ≤ D / 2 := by
  have hw' : (c : ℝ) + (d : ℝ) = 1 := by exact_mod_cast hw
  rcases hside with ⟨rfl, hx⟩ | ⟨rfl, hy⟩
  · nlinarith only [hw', hD, hm, hx, congrArg (fun z : ℝ ↦ z * x) hw']
  · nlinarith only [hw', hD, hm, hy, congrArg (fun z : ℝ ↦ z * y) hw',
      congrArg (fun z : ℝ ↦ z * L) hw']

/-- Given two rooted probability witnesses at the ends of a diameter midpoint
edge, with their certified path budgets and the explicit edge-side identities,
one normalized joint measure has every local marginal error at most half the
diameter. -/
theorem exists_joint_diameter_midpoint_budget {I : Type*} {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, Fintype (X i)]
    (w₀ w₁ : Measure Ω) [IsProbabilityMeasure w₀] [IsProbabilityMeasure w₁]
    (f : ∀ i, Ω → X i) (hf : ∀ i, Measurable (f i))
    (q : ∀ i, Measure (X i)) [∀ i, IsFiniteMeasure (q i)]
    (b₀ b₁ : I → ℝ)
    (h₀ : ∀ i, (∑ a, |(w₀.map (f i)).real {a} - (q i).real {a}|) / 2 ≤ b₀ i)
    (h₁ : ∀ i, (∑ a, |(w₁.map (f i)).real {a} - (q i).real {a}|) / 2 ≤ b₁ i)
    (D L A B : ℝ) (c d : ℝ≥0) (hw : c + d = 1)
    (hD : A + L + B = D) (hm : (d : ℝ) * L = D / 2 - A)
    (hside : ∀ i, (b₁ i = b₀ i + L ∧ b₀ i + L + B ≤ D) ∨
      (b₀ i = b₁ i + L ∧ b₁ i + L + A ≤ D)) :
    ∃ w : Measure Ω, IsProbabilityMeasure w ∧
      ∀ i, (∑ a, |(w.map (f i)).real {a} - (q i).real {a}|) / 2 ≤ D / 2 := by
  obtain ⟨w, hprob, hb⟩ := exists_mixed_marginal_budget w₀ w₁ f hf q b₀ b₁ h₀ h₁ c d hw
  exact ⟨w, hprob, fun i ↦ (hb i).trans
    (diameter_midpoint_budget_le D L A B (b₀ i) (b₁ i) c d hw hD hm (hside i))⟩

end MeasureTheory
