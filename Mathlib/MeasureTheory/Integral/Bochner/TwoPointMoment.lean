/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-point maximization under a scalar moment constraint

A bound on all centered mixtures of at most two points is a bound on the
expectation under every probability measure with the same zero moment.
On a compact label space, continuous moment and objective functions have
an attaining centered two-point mixture whenever such a mixture is feasible.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace MeasureTheory

variable {ι : Type*}

/-- Every two-point convex mixture with zero moment has objective at most c. -/
def CenteredPairBound (x y : ι → ℝ) (c : ℝ) : Prop :=
  ∀ i j : ι, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    t * x i + (1 - t) * x j = 0 → t * y i + (1 - t) * y j ≤ c

/-- In the two-sided case, a bound on centered pairs extends to a pointwise
affine majorant. The slope is selected from the lower-moment side. -/
lemma CenteredPairBound.exists_affine_majorant {x y : ι → ℝ} {c : ℝ}
    (h : CenteredPairBound x y c) (hn : ∃ i, x i < 0) (hp : ∃ i, 0 < x i) :
    ∃ a : ℝ, ∀ i, y i ≤ c + a * x i := by
  let S : Set ℝ := {a | ∃ i, x i < 0 ∧ a = (y i - c) / x i}
  have hzero (i : ι) (hi : x i = 0) : y i ≤ c := by
    simpa using h i i 1 (by norm_num) le_rfl (by simp [hi])
  have hcross (i j : ι) (hi : x i < 0) (hj : 0 < x j) :
      (y j - c) / x j ≤ (y i - c) / x i := by
    let t := x j / (x j - x i)
    have hd : 0 < x j - x i := sub_pos.mpr (hi.trans hj)
    have ht : 0 ≤ t := div_nonneg hj.le hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hm : t * x i + (1 - t) * x j = 0 := by
      dsimp [t]
      field_simp [hd.ne']
      ring
    have hb := h i j t ht ht1 hm
    have hf : 1 - t = -x i / (x j - x i) := by
      dsimp [t]
      field_simp [hd.ne']
      ring
    rw [hf] at hb
    dsimp [t] at hb
    have he := mul_le_mul_of_nonneg_right hb hd.le
    rw [add_mul] at he
    have h1 : x j / (x j - x i) * y i * (x j - x i) = x j * y i := by
      field_simp [hd.ne']
    have h2 : -x i / (x j - x i) * y j * (x j - x i) = -x i * y j := by
      field_simp [hd.ne']
    rw [h1, h2] at he
    rw [show (y i - c) / x i = -(y i - c) / -x i by rw [neg_div_neg_eq]]
    apply (div_le_div_iff₀ hj (neg_pos.mpr hi)).mpr
    nlinarith only [he]
  obtain ⟨i, hi⟩ := hn
  obtain ⟨j, hj⟩ := hp
  have hS : S.Nonempty := ⟨_, i, hi, rfl⟩
  have hlow (k : ι) (hk : 0 < x k) : ∀ a ∈ S, (y k - c) / x k ≤ a := by
    rintro a ⟨l, hl, rfl⟩
    exact hcross l k hl hk
  have hbd : BddBelow S := ⟨_, hlow j hj⟩
  refine ⟨sInf S, fun k => ?_⟩
  rcases lt_trichotomy (x k) 0 with hk | hk | hk
  · have hh := (le_div_iff_of_neg hk).mp (csInf_le hbd ⟨k, hk, rfl⟩)
    linarith only [hh]
  · simpa [hk] using hzero k hk
  · have hh := (div_le_iff₀ hk).mp (le_csInf hS (hlow k hk))
    linarith only [hh]

variable [MeasurableSpace ι]

/-- A bound on all centered pairs bounds every integrable centered probability law,
including the endpoint cases in which the moment is one-sided. -/
lemma CenteredPairBound.integral_le {x y : ι → ℝ} {c : ℝ}
    (h : CenteredPairBound x y c) (μ : Measure ι) [IsProbabilityMeasure μ]
    (hx : Integrable x μ) (hy : Integrable y μ) (hm : ∫ i, x i ∂μ = 0) :
    ∫ i, y i ∂μ ≤ c := by
  have hzero (i : ι) (hi : x i = 0) : y i ≤ c := by
    simpa using h i i 1 (by norm_num) le_rfl (by simp [hi])
  by_cases hn : ∃ i, x i < 0
  · by_cases hp : ∃ i, 0 < x i
    · obtain ⟨a, ha⟩ := h.exists_affine_majorant hn hp
      have hi := (integrable_const c).add (hx.const_mul a)
      have hab := integral_mono hy hi ha
      change (∫ i, y i ∂μ) ≤ ∫ i, c + a * x i ∂μ at hab
      rw [integral_add (integrable_const c) (hx.const_mul a), integral_const_mul,
        hm, mul_zero, add_zero] at hab
      simpa using hab
    · have hn' (i : ι) : 0 ≤ -x i := neg_nonneg.mpr (le_of_not_gt (fun hi => hp ⟨i, hi⟩))
      have hz : (fun i => -x i) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hn' hx.neg).mp (by rw [integral_neg, hm, neg_zero])
      have ha : ∀ᵐ i ∂μ, y i ≤ c := hz.mono (fun i hi => hzero i (neg_eq_zero.mp hi))
      have hh := integral_mono_ae hy (integrable_const c) ha
      simpa using hh
  · have hp' (i : ι) : 0 ≤ x i := le_of_not_gt (fun hi => hn ⟨i, hi⟩)
    have hz : x =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hp' hx).mp hm
    have hh := integral_mono_ae hy (integrable_const c) (hz.mono (fun i hi => hzero i hi))
    simpa using hh

/-- Equality in an affine supporting bound holds exactly when the law is
concentrated, up to null sets, on the contact set. -/
lemma integral_eq_affine_bound_iff {x y : ι → ℝ} {c a : ℝ}
    (μ : Measure ι) [IsProbabilityMeasure μ]
    (hx : Integrable x μ) (hy : Integrable y μ) (hm : ∫ i, x i ∂μ = 0)
    (h : ∀ i, y i ≤ c + a * x i) :
    (∫ i, y i ∂μ) = c ↔ ∀ᵐ i ∂μ, y i = c + a * x i := by
  let g : ι → ℝ := fun i => c + a * x i - y i
  have hg : Integrable g μ := ((integrable_const c).add (hx.const_mul a)).sub hy
  have hn : 0 ≤ᵐ[μ] g := Eventually.of_forall (fun i => sub_nonneg.mpr (h i))
  have hi : ∫ i, g i ∂μ = c - ∫ i, y i ∂μ := by
    unfold g
    change (∫ i, ((fun _ : ι => c) + fun j => a * x j) i - y i ∂μ) = _
    rw [integral_sub ((integrable_const c).add (hx.const_mul a)) hy]
    change (∫ i, c + a * x i ∂μ) - _ = _
    rw [integral_add (integrable_const c) (hx.const_mul a), integral_const_mul, hm]
    simp
  have he := integral_eq_zero_iff_of_nonneg_ae hn hg
  rw [hi, sub_eq_zero, eq_comm] at he
  exact he.trans ⟨fun hh => hh.mono (fun i hi => (sub_eq_zero.mp hi).symm),
    fun hh => hh.mono (fun i hi => sub_eq_zero.mpr hi.symm)⟩

/-- When the moment is one-sided, every centered law is concentrated on the
zero-moment set. Equality in a bound on that set is exactly concentration
on its maximizing points. -/
lemma integral_eq_one_sided_bound_iff {x y : ι → ℝ} {c : ℝ}
    (μ : Measure ι) [IsProbabilityMeasure μ]
    (hx : Integrable x μ) (hy : Integrable y μ) (hm : ∫ i, x i ∂μ = 0)
    (hside : (∀ i, 0 ≤ x i) ∨ (∀ i, x i ≤ 0))
    (h : ∀ i, x i = 0 → y i ≤ c) :
    (∫ i, y i ∂μ) = c ↔ ∀ᵐ i ∂μ, x i = 0 ∧ y i = c := by
  have hz : x =ᵐ[μ] 0 := by
    rcases hside with hp | hn
    · exact (integral_eq_zero_iff_of_nonneg hp hx).mp hm
    · have hn' (i : ι) : 0 ≤ -x i := neg_nonneg.mpr (hn i)
      have hz' : (fun i => -x i) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg hn' hx.neg).mp (by rw [integral_neg, hm, neg_zero])
      exact hz'.mono (fun i hi => neg_eq_zero.mp hi)
  have hg : Integrable (fun i => c - y i) μ := (integrable_const c).sub hy
  have hgn : 0 ≤ᵐ[μ] (fun i => c - y i) := hz.mono (fun i hi => sub_nonneg.mpr (h i hi))
  have he := integral_eq_zero_iff_of_nonneg_ae hgn hg
  have hi : ∫ i, c - y i ∂μ = c - ∫ i, y i ∂μ := by
    rw [integral_sub (integrable_const c) hy]
    simp
  rw [hi, sub_eq_zero, eq_comm] at he
  constructor
  · intro hh
    exact (hz.and (he.mp hh)).mono (fun i hi => ⟨hi.1, (sub_eq_zero.mp hi.2).symm⟩)
  · intro hh
    exact he.mpr (hh.mono (fun i hi => sub_eq_zero.mpr hi.2.symm))

section Compact

variable [TopologicalSpace ι] [CompactSpace ι]

omit [MeasurableSpace ι] in
/-- A compact label space and continuous moment and objective functions
have a maximizing centered pair, provided a centered pair exists. -/
lemma exists_max_centered_pair (x y : ι → ℝ) (hx : Continuous x) (hy : Continuous y)
    (feasible : ∃ i j : ι, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x i + (1 - t) * x j = 0) :
    ∃ i j : ι, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * x i + (1 - t) * x j = 0 ∧
      CenteredPairBound x y (t * y i + (1 - t) * y j) := by
  let mix (f : ι → ℝ) (p : ℝ × ι × ι) : ℝ :=
    p.1 * f p.2.1 + (1 - p.1) * f p.2.2
  have hc (f : ι → ℝ) (hf : Continuous f) : Continuous (mix f) :=
    (continuous_fst.mul (hf.comp continuous_snd.fst)).add
      ((continuous_const.sub continuous_fst).mul (hf.comp continuous_snd.snd))
  let K : Set (ℝ × ι × ι) := (Icc 0 1 ×ˢ univ) ∩ {p | mix x p = 0}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_univ).inter_right (isClosed_eq (hc x hx) continuous_const)
  obtain ⟨i, j, t, ht, ht1, hmean⟩ := feasible
  have hne : K.Nonempty := ⟨(t, i, j), ⟨⟨⟨ht, ht1⟩, mem_univ _⟩, hmean⟩⟩
  obtain ⟨p, hp, hmax⟩ := hK.exists_isMaxOn hne (hc y hy).continuousOn
  refine ⟨p.2.1, p.2.2, p.1, hp.1.1.1, hp.1.1.2, hp.2, ?_⟩
  intro u v s hs hs1 hmean'
  exact hmax (show (s, u, v) ∈ K from ⟨⟨⟨hs, hs1⟩, mem_univ _⟩, hmean'⟩)

end Compact

section Witness

variable [MeasurableSingletonClass ι]

/-- A two-point convex mixture as a measure. -/
noncomputable def centeredPairMeasure (i j : ι) (t : ℝ) : Measure ι :=
  ENNReal.ofReal t • Measure.dirac i + ENNReal.ofReal (1 - t) • Measure.dirac j

omit [MeasurableSingletonClass ι] in
/-- A mixture of weight one degenerates to a single atom. -/
@[simp] lemma centeredPairMeasure_one (i j : ι) :
    centeredPairMeasure i j 1 = Measure.dirac i := by
  simp [centeredPairMeasure]

omit [MeasurableSingletonClass ι] in
lemma centeredPairMeasure_univ (i j : ι) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    centeredPairMeasure i j t univ = 1 := by
  simp only [centeredPairMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht (sub_nonneg.mpr ht1)]
  norm_num

lemma integrable_centeredPairMeasure (f : ι → ℝ) (i j : ι) (t : ℝ) :
    Integrable f (centeredPairMeasure i j t) := by
  apply Integrable.add_measure
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_centeredPairMeasure (f : ι → ℝ) (i j : ι) (t : ℝ) (ht : 0 ≤ t)
    (ht1 : t ≤ 1) :
    ∫ k, f k ∂centeredPairMeasure i j t = t * f i + (1 - t) * f j := by
  unfold centeredPairMeasure
  rw [integral_add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), smul_eq_mul]

/-- The compact two-point upper envelope is attained by an actual probability
measure and is an upper bound for all centered probability measures. -/
lemma exists_optimal_centeredPairMeasure [TopologicalSpace ι] [CompactSpace ι]
    (x y : ι → ℝ) (hx : Continuous x) (hy : Continuous y)
    (feasible : ∃ i j : ι, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x i + (1 - t) * x j = 0) :
    ∃ i j : ι, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      centeredPairMeasure i j t univ = 1 ∧
      Integrable x (centeredPairMeasure i j t) ∧
      Integrable y (centeredPairMeasure i j t) ∧
      (∫ k, x k ∂centeredPairMeasure i j t) = 0 ∧
      ∀ (μ : Measure ι) [IsProbabilityMeasure μ], Integrable x μ → Integrable y μ →
        (∫ k, x k ∂μ) = 0 →
        (∫ k, y k ∂μ) ≤ ∫ k, y k ∂centeredPairMeasure i j t := by
  obtain ⟨i, j, t, ht, ht1, hm, hmax⟩ := exists_max_centered_pair x y hx hy feasible
  refine ⟨i, j, t, ht, ht1, centeredPairMeasure_univ i j t ht ht1,
    integrable_centeredPairMeasure x i j t, integrable_centeredPairMeasure y i j t,
    (integral_centeredPairMeasure x i j t ht ht1).trans hm, ?_⟩
  intro μ _ hxi hyi hxm
  rw [integral_centeredPairMeasure y i j t ht ht1]
  exact hmax.integral_le μ hxi hyi hxm

end Witness

end MeasureTheory
