/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Balanced
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Payoff differences for finite measures

On a finite measurable space with measurable singletons, the difference of two finite
measures' real integrals is controlled by the payoff range and half the sum of absolute
differences between singleton masses, whenever the two measures have equal mass.
The indicator of the larger singleton mass attains the bound for unit-range payoffs.

No separate total variation distance definition is introduced here.

The centering proof follows the finite-distribution payoff-span argument of Sven Benson
and Bo Cowgill in MathEconLib PR #804.
-/

public section

namespace MeasureTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private lemma sum_sub_measureReal_singleton_eq_zero
    (h : μ.real Set.univ = ν.real Set.univ) :
    ∑ x, (μ.real {x} - ν.real {x}) = 0 := by
  rw [Finset.sum_sub_distrib, sum_measureReal_singleton, sum_measureReal_singleton,
    Finset.coe_univ, h, sub_self]

/-- The difference of real integrals against equal-mass finite measures is bounded by the
payoff interval length times half the sum of absolute singleton mass differences. -/
lemma abs_integral_sub_integral_le_half_sum_abs_measureReal_singleton_mul
    (h : μ.real Set.univ = ν.real Set.univ) (f : α → ℝ) (l u : ℝ)
    (hl : ∀ x, l ≤ f x) (hu : ∀ x, f x ≤ u) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      (∑ x, |μ.real {x} - ν.real {x}|) / 2 * (u - l) := by
  rw [integral_fintype (μ := μ) (f := f) .of_finite,
    integral_fintype (μ := ν) (f := f) .of_finite]
  simp only [smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  have hb := Finset.two_mul_abs_sum_mul_le_of_sum_eq_zero Finset.univ
    (fun x ↦ μ.real {x} - ν.real {x}) f l u
    (sum_sub_measureReal_singleton_eq_zero μ ν h) (fun x _ ↦ hl x) (fun x _ ↦ hu x)
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ zero_lt_two).mpr (by simpa only [mul_comm] using hb)

/-- A payoff-span bound gives the same half-L1 integral estimate without choosing an interval. -/
lemma abs_integral_sub_integral_le_half_sum_abs_measureReal_singleton_mul_of_span_le
    (h : μ.real Set.univ = ν.real Set.univ) (f : α → ℝ) (d : ℝ)
    (hf : ∀ x y, f x - f y ≤ d) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤
      (∑ x, |μ.real {x} - ν.real {x}|) / 2 * d := by
  classical
  cases isEmpty_or_nonempty α with
  | inl hi =>
    let _ : IsEmpty α := hi
    rw [integral_fintype (μ := μ) (f := f) .of_finite,
      integral_fintype (μ := ν) (f := f) .of_finite]
    simp
  | inr hn =>
    let _ : Nonempty α := hn
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    have hupper (x : α) : f x ≤ f i + d := by
      linarith only [hf x i]
    simpa only [add_sub_cancel_left] using
      abs_integral_sub_integral_le_half_sum_abs_measureReal_singleton_mul μ ν h f
        (f i) (f i + d) (fun x ↦ hmin x (Finset.mem_univ x)) hupper

/-- The indicator of the region where the first measure has at least as much singleton mass
as the second attains the half-L1 bound. -/
lemma integral_ite_measureReal_singleton_sub_integral_eq_half_sum_abs
    (h : μ.real Set.univ = ν.real Set.univ) :
    (∫ x, if ν.real {x} ≤ μ.real {x} then (1 : ℝ) else 0 ∂μ) -
      (∫ x, if ν.real {x} ≤ μ.real {x} then (1 : ℝ) else 0 ∂ν) =
      (∑ x, |μ.real {x} - ν.real {x}|) / 2 := by
  rw [integral_fintype (μ := μ) .of_finite, integral_fintype (μ := ν) .of_finite]
  simp only [smul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul]
  apply (eq_div_iff (two_ne_zero : (2 : ℝ) ≠ 0)).mpr
  simpa only [sub_nonneg, mul_comm (2 : ℝ)] using
    Finset.two_mul_sum_mul_ite_nonneg_eq_sum_abs_of_sum_eq_zero Finset.univ
      (fun x ↦ μ.real {x} - ν.real {x}) (sum_sub_measureReal_singleton_eq_zero μ ν h)

end MeasureTheory
