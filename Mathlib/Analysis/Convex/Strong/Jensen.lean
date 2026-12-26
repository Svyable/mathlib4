/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import Mathlib.Tactic.Linarith

/-!
# Finite Jensen inequalities for strongly convex functions

The ordinary finite Jensen gap on a real inner product space is bounded below by the
strong convexity modulus divided by two, times the weighted second moment minus the squared
norm of the weighted mean. The dual inequality holds for strongly concave functions.
-/

public section

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Set E} {f : E → ℝ} {m : ℝ} {t : Finset ι} {w : ι → ℝ} {p : ι → E}

/-- Finite Jensen's inequality with the quadratic correction supplied by strong convexity. -/
lemma StrongConvexOn.map_sum_le (hf : StrongConvexOn s m f)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) :
    m / 2 * ((∑ i ∈ t, w i * ‖p i‖ ^ 2) - ‖∑ i ∈ t, w i • p i‖ ^ 2) ≤
      (∑ i ∈ t, w i * f (p i)) - f (∑ i ∈ t, w i • p i) := by
  have h := (strongConvexOn_iff_convex.mp hf).map_sum_le hw hw₁ hp
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib] at h
  have he : (∑ i ∈ t, w i * (m / 2 * ‖p i‖ ^ 2)) =
      m / 2 * ∑ i ∈ t, w i * ‖p i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [he] at h
  linarith only [h]

/-- Finite Jensen's inequality with the quadratic correction supplied by strong concavity. -/
lemma StrongConcaveOn.le_map_sum (hf : StrongConcaveOn s m f)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hw₁ : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ s) :
    m / 2 * ((∑ i ∈ t, w i * ‖p i‖ ^ 2) - ‖∑ i ∈ t, w i • p i‖ ^ 2) ≤
      f (∑ i ∈ t, w i • p i) - ∑ i ∈ t, w i * f (p i) := by
  have h := (strongConcaveOn_iff_convex.mp hf).le_map_sum hw hw₁ hp
  simp only [smul_eq_mul, mul_add, sum_add_distrib] at h
  have he : (∑ i ∈ t, w i * (m / 2 * ‖p i‖ ^ 2)) =
      m / 2 * ∑ i ∈ t, w i * ‖p i‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [he] at h
  linarith only [h]
