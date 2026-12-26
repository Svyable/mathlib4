/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.DisjointBlockRepair

/-!
# Allocated separator charges on running-intersection families

Each scope has a list of pairwise-disjoint block targets. Joining becomes exact
after repairing these blocks; any common separator target may allocate its charge
between the incident scopes. This construction requires a running-intersection
insertion order, not any graph traversal theorem.
-/

public section

open Finset


open scoped NNReal ENNReal

namespace MeasureTheory

variable {X : Type*} [Fintype X] [MeasurableSpace X]

/-- Exact charge of either endpoint when a shared separator target is a convex mixture
of the original separator laws. -/
theorem mixture_separator_exact_charges (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (c d : ℝ≥0) (h : c + d = 1) :
    (∑ x, |(c • μ + d • ν : Measure X).real {x} - μ.real {x}|) / 2 =
        (d : ℝ) * (∑ x, |ν.real {x} - μ.real {x}|) / 2 ∧
    (∑ x, |(c • μ + d • ν : Measure X).real {x} - ν.real {x}|) / 2 =
        (c : ℝ) * (∑ x, |ν.real {x} - μ.real {x}|) / 2 := by
  have hreal : (c : ℝ) + (d : ℝ) = 1 := by exact_mod_cast h
  have ha (x : X) : (c • μ + d • ν : Measure X).real {x} =
      (c : ℝ) * μ.real {x} + (d : ℝ) * ν.real {x} := by
    rw [measureReal_add_apply]
    simp only [measureReal_def, smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul]
  constructor
  · congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [ha, show (c : ℝ) * μ.real {x} + (d : ℝ) * ν.real {x} - μ.real {x} =
        (d : ℝ) * (ν.real {x} - μ.real {x}) by
      linear_combination μ.real {x} * hreal]
    rw [abs_mul, abs_of_nonneg d.coe_nonneg]
  · congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [ha, show (c : ℝ) * μ.real {x} + (d : ℝ) * ν.real {x} - ν.real {x} =
        (c : ℝ) * (μ.real {x} - ν.real {x}) by
      linear_combination ν.real {x} * hreal]
    rw [abs_mul, abs_of_nonneg c.coe_nonneg, abs_sub_comm]

end MeasureTheory

namespace MeasureTheory.FiniteMeasure.ScopeLaw

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- A running-intersection order in which the two endpoints of each parent edge
have an identical prescribed separator law among their respective block targets. -/
inductive ChargedOrder
    (B : ∀ r : ScopeLaw V A, List (BlockLaw (A := A) r.scope)) :
    List (ScopeLaw V A) → Prop
  | nil : ChargedOrder B []
  | singleton (r : ScopeLaw V A) : ChargedOrder B [r]
  | insert {r p : ScopeLaw V A} {L : List (ScopeLaw V A)}
      (old : ChargedOrder B L) (parent : p ∈ L)
      (σ : FiniteMeasure ((i : ↥(r.scope ∩ p.scope)) → A i))
      (left : (⟨r.scope ∩ p.scope, inter_subset_left, σ⟩ :
        BlockLaw (A := A) r.scope) ∈ B r)
      (right : (⟨r.scope ∩ p.scope, inter_subset_right, σ⟩ :
        BlockLaw (A := A) p.scope) ∈ B p)
      (running : r.scope ∩ unionScopes L ⊆ p.scope) :
      ChargedOrder B (r :: L)

/-- If each node's incident separator blocks are disjoint, a compatible allocation of
separator target laws gives a joint probability whose errors are bounded by the per-node
sum of the actual allocated half-L1 charges. -/
theorem exists_joint_allocated_charge
    (B : ∀ r : ScopeLaw V A, List (BlockLaw (A := A) r.scope))
    (hd : ∀ r, (B r).Pairwise fun b c ↦ Disjoint b.scope c.scope)
    (hm : ∀ r b, b ∈ B r → b.law.toMeasure.real Set.univ = r.law.toMeasure.real Set.univ)
    (L : List (ScopeLaw V A)) (horder : ChargedOrder B L)
    (hprob : ∀ r ∈ L, IsProbabilityMeasure r.law.toMeasure) :
    ∃ S : Finset V, S = unionScopes L ∧
      ∃ w : FiniteMeasure ((i : S) → A i),
        (L ≠ [] → IsProbabilityMeasure w.toMeasure) ∧
        ∀ r ∈ L, ∃ hS : r.scope ⊆ S,
          (∑ a, |(w.map (restrict₂ (π := A) hS)).toMeasure.real {a} -
            r.law.toMeasure.real {a}|) / 2 ≤
              ((B r).map fun b ↦ b.discrepancy r.law).sum := by
  classical
  choose ρ hρmass hρtargets _ hρcost using fun (r : ScopeLaw V A) ↦
    exists_disjoint_block_replacement r.law (B r) (hd r) (hm r)
  let φ (r : ScopeLaw V A) : ScopeLaw V A := ⟨r.scope, ρ r⟩
  have hs (K : List (ScopeLaw V A)) : unionScopes (K.map φ) = unionScopes K := by
    ext x
    rw [mem_unionScopes, mem_unionScopes]
    constructor
    · rintro ⟨s, hs, hx⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hs
      exact ⟨r, hr, hx⟩
    · rintro ⟨r, hr, hx⟩
      exact ⟨φ r, List.mem_map_of_mem hr, hx⟩
  have hrun : RunningIntersection (L.map φ) := by
    clear hprob
    induction horder with
    | nil => exact RunningIntersection.nil
    | singleton r => exact RunningIntersection.singleton (φ r)
    | @insert r p K old parent σ left right running ih =>
      apply RunningIntersection.insert ih (List.mem_map_of_mem parent)
      · change (ρ r).map (restrict₂ (π := A) (s := r.scope ∩ p.scope)
          inter_subset_left) = (ρ p).map (restrict₂ (π := A) inter_subset_right)
        exact (hρtargets r _ left).trans (hρtargets p _ right).symm
      · change r.scope ∩ unionScopes (K.map φ) ⊆ p.scope
        rw [hs]
        exact running
  obtain ⟨w, hw⟩ := exists_exactMarginals (L.map φ) hrun
  refine ⟨unionScopes (L.map φ), hs L, w, ?_, ?_⟩
  · intro hnon
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil L hnon
    have hφprob : IsProbabilityMeasure (φ r).law.toMeasure :=
      isProbabilityMeasure_iff_real.2 ((hρmass r).trans
        (isProbabilityMeasure_iff_real.1 (hprob r hr)))
    have hmap := hw.map_eq (φ r) (List.mem_map_of_mem hr)
    have hmapProb : IsProbabilityMeasure
        (w.toMeasure.map (restrict₂ (π := A)
          (scope_subset_union (List.mem_map_of_mem hr)))) := by
      change IsProbabilityMeasure
        (w.map (restrict₂ (π := A) (scope_subset_union (List.mem_map_of_mem hr)))).toMeasure
      rw [hmap]
      exact hφprob
    exact Measure.isProbabilityMeasure_of_map
      (f := restrict₂ (π := A) (scope_subset_union (List.mem_map_of_mem hr)))
      (measurable_restrict₂ _).aemeasurable
  · intro r hr
    have hf : φ r ∈ L.map φ := List.mem_map_of_mem hr
    refine ⟨scope_subset_union (r := φ r) hf, ?_⟩
    have he := hw.map_eq (φ r) hf
    change w.map (restrict₂ (π := A) (scope_subset_union hf)) = ρ r at he
    rw [he]
    exact hρcost r

/-- Sharp two-leaf star obstruction, expressed on its four actual joint atom masses:
the centre was uniform on the two one-hot states, and each leaf requested the
zero state. No joint law has all three half-L1 repairs below one third. -/
theorem two_leaf_star_minimax (a b c d : ℝ) (ha : 0 ≤ a)
    (hd : 0 ≤ d) (hm : a + b + c + d = 1) :
    (1 : ℝ) / 3 ≤ max ((|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2)
      (max (b + d) (c + d)) := by
  have hcenter : a + d ≤ (|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2 := by
    rw [abs_of_nonneg ha, abs_of_nonneg hd]
    linarith only [neg_le_abs (b - 1 / 2), neg_le_abs (c - 1 / 2), hm]
  let M := max ((|a| + |b - 1 / 2| + |c - 1 / 2| + |d|) / 2)
    (max (b + d) (c + d))
  have h₁ : a + d ≤ M := hcenter.trans (le_max_left _ _)
  have h₂ : b + d ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : c + d ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  change (1 : ℝ) / 3 ≤ M
  linarith only [h₁, h₂, h₃, hd, hm]

/-- The uniform joint law on zero and the two one-hot states attains the star bound. -/
theorem two_leaf_star_attains :
    max ((|(1 : ℝ) / 3| + |1 / 3 - 1 / 2| + |1 / 3 - 1 / 2| + |0|) / 2)
      (max (1 / 3 + 0) (1 / 3 + 0)) = 1 / 3 := by norm_num

end

end MeasureTheory.FiniteMeasure.ScopeLaw
