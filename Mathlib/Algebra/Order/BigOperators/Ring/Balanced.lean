/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Balanced finite weighted sums

For signed weights summing to zero, the absolute weighted sum of coefficients
is bounded by half the sum of absolute weights times the coefficient interval length.
The indicator of nonnegative weights attains this bound for the unit interval.
-/

public section

namespace Finset

variable {ι R : Type*}

section OrderedCommRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A balanced signed sum against coefficients in an interval is bounded by half the
sum of absolute weights times the interval length. -/
lemma two_mul_abs_sum_mul_le_of_sum_eq_zero (s : Finset ι) (w f : ι → R)
    (l u : R) (hw : ∑ i ∈ s, w i = 0)
    (hl : ∀ i ∈ s, l ≤ f i) (hu : ∀ i ∈ s, f i ≤ u) :
    2 * |∑ i ∈ s, w i * f i| ≤ (u - l) * ∑ i ∈ s, |w i| := by
  have hcenter :
      (∑ i ∈ s, w i * (2 * f i - (l + u))) = 2 * ∑ i ∈ s, w i * f i := by
    calc
      _ = ∑ i ∈ s, (2 * (w i * f i) - w i * (l + u)) :=
        sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hw, zero_mul, sub_zero]
  calc
    _ = |∑ i ∈ s, w i * (2 * f i - (l + u))| := by
      rw [hcenter, abs_mul, show |(2 : R)| = 2 from abs_of_nonneg zero_le_two]
    _ ≤ ∑ i ∈ s, |w i * (2 * f i - (l + u))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (u - l) * |w i| := by
      apply sum_le_sum
      intro i hi
      have hmid : |2 * f i - (l + u)| ≤ u - l := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · calc
            -(u - l) = 2 * l - (l + u) := by ring
            _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left (hl i hi) zero_le_two) _
        · calc
            _ ≤ 2 * u - (l + u) :=
              sub_le_sub_right (mul_le_mul_of_nonneg_left (hu i hi) zero_le_two) _
            _ = _ := by ring
      rw [abs_mul, mul_comm (u - l)]
      exact mul_le_mul_of_nonneg_left hmid (abs_nonneg _)
    _ = _ := (mul_sum _ _ _).symm

/-- For a balanced signed sum, the indicator of nonnegative weights attains half the
sum of absolute weights. -/
lemma two_mul_sum_mul_ite_nonneg_eq_sum_abs_of_sum_eq_zero
    (s : Finset ι) (w : ι → R) (hw : ∑ i ∈ s, w i = 0) :
    2 * (∑ i ∈ s, w i * (if 0 ≤ w i then 1 else 0)) = ∑ i ∈ s, |w i| := by
  classical
  rw [mul_sum]
  calc
    _ = ∑ i ∈ s, (|w i| + w i) := by
      apply sum_congr rfl
      intro i _
      split_ifs with h
      · rw [abs_of_nonneg h]
        ring
      · rw [abs_of_neg (lt_of_not_ge h)]
        ring
    _ = _ := by rw [sum_add_distrib, hw, add_zero]

end OrderedCommRing

end Finset
