/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Mathlib.MeasureTheory.Integral.Bochner.FiniteVariation
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! The finite payoff estimate applies to the existing PMF API without a new TV distance. -/

open MeasureTheory

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

example (p q : PMF α) (f : α → ℝ) (d : ℝ) (hf : ∀ x y, f x - f y ≤ d) :
    |(∑ x, (p x).toReal * f x) - ∑ x, (q x).toReal * f x| ≤
      (∑ x, |(p x).toReal - (q x).toReal|) / 2 * d := by
  have h := abs_integral_sub_integral_le_half_sum_abs_measureReal_singleton_mul_of_span_le
    p.toMeasure q.toMeasure (by simp) f d hf
  simpa [PMF.integral_eq_sum, measureReal_def, PMF.toMeasure_apply_singleton] using h

example (p q : PMF α) :
    (∑ x, (p x).toReal * (if (q x).toReal ≤ (p x).toReal then 1 else 0)) -
      (∑ x, (q x).toReal * (if (q x).toReal ≤ (p x).toReal then 1 else 0)) =
      (∑ x, |(p x).toReal - (q x).toReal|) / 2 := by
  have h := integral_ite_measureReal_singleton_sub_integral_eq_half_sum_abs
    p.toMeasure q.toMeasure (by simp)
  simpa [PMF.integral_eq_sum, measureReal_def, PMF.toMeasure_apply_singleton] using h
