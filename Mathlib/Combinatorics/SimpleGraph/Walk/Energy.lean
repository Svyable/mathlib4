/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Energy along a graph walk

The potential difference between the endpoints of a walk is the sum of the potential
differences along its darts. Weighted Cauchy–Schwarz bounds its square in terms of the
reciprocal weights and the weighted sum of squared differences.
Darts are counted with multiplicity, and no finiteness assumption on the graph is required.
-/

public section

open scoped BigOperators

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V} {u v : V}

/-- Successive differences of a vertex function telescope along a walk. -/
theorem sum_darts_sub_eq {A : Type*} [AddGroup A] (p : G.Walk u v) (x : V → A) :
    (p.darts.map fun d ↦ x d.fst - x d.snd).sum = x u - x v := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [darts_cons, List.map_cons, List.sum_cons, ih]
    exact sub_add_sub_cancel _ _ _

/-- Weighted Cauchy–Schwarz for potential differences along a walk.
The weights need only be positive on the darts which occur in the walk. -/
theorem sq_sub_le_sum_inv_mul_sum_mul_sq {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : G.Walk u v) (x : V → R) (w : G.Dart → R)
    (hw : ∀ d ∈ p.darts, 0 < w d) :
    (x u - x v) ^ 2 ≤ (p.darts.map fun d ↦ (w d)⁻¹).sum *
      (p.darts.map fun d ↦ w d * (x d.fst - x d.snd) ^ 2).sum := by
  let d (i : Fin p.darts.length) := p.darts[(i : ℕ)]
  have hs (f : G.Dart → R) : (p.darts.map f).sum = ∑ i, f (d i) := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  have hwd (i : Fin p.darts.length) : 0 < w (d i) :=
    hw _ (List.getElem_mem i.isLt)
  rw [← p.sum_darts_sub_eq x]
  simp_rw [hs]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ inv_nonneg.mpr (hwd i).le)
    (fun i _ ↦ mul_nonneg (hwd i).le (sq_nonneg _)) ?_
  intro i _
  rw [← mul_assoc, inv_mul_cancel₀ (hwd i).ne', one_mul]

end SimpleGraph.Walk
