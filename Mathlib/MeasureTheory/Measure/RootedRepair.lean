/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.BalancedSeparatorRepair

/-!
# Rooted running-intersection repair budgets

Along a rooted running-intersection insertion order, each scope can charge its
original separator mismatch to the edge connecting it to its parent. The rooted
joint probability law preserves the root exactly and its error at any scope is
bounded by the sum of these charges along the order's parent path.
-/

public section

open Finset

namespace MeasureTheory.FiniteMeasure.ScopeLaw

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]

/-- The budget of the root is zero. Every inserted scope shares its previous
variables through a named parent and pays its separator half-L1 discrepancy in
addition to the parent's budget. All individual laws are probability measures. -/
inductive BudgetedRunningIntersection : List (ScopeLaw V A × ℝ) → Finset V → Prop
  | root (r : ScopeLaw V A) (hr : IsProbabilityMeasure r.law.toMeasure) :
      BudgetedRunningIntersection [(r, 0)] r.scope
  | insert {L : List (ScopeLaw V A × ℝ)} {S : Finset V} {r p : ScopeLaw V A}
      {b c : ℝ} (old : BudgetedRunningIntersection L S)
      (hp : (p, b) ∈ L) (hP : p.scope ⊆ S) (hrun : S ∩ r.scope ⊆ p.scope)
      (hr : IsProbabilityMeasure r.law.toMeasure)
      (hc : c = b +
        (∑ z, |(p.law.map (restrict₂ (π := A) hrun)).toMeasure.real {z} -
          (r.law.map (restrict₂ (π := A)
            (s := S ∩ r.scope) inter_subset_right)).toMeasure.real {z}|) / 2) :
      BudgetedRunningIntersection ((r, c) :: L) (S ∪ r.scope)

variable [∀ i, Nonempty (A i)]

omit [DecidableEq V] [∀ i, MeasurableSpace (A i)] [∀ i, Fintype (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
private theorem restrict₂_surjective {S T : Finset V} (h : S ⊆ T) :
    Function.Surjective (restrict₂ (π := A) h) := by
  classical
  intro u
  refine ⟨fun x ↦ if hx : x.val ∈ S then u ⟨x.val, hx⟩
    else Classical.choice (inferInstance : Nonempty (A x.val)), ?_⟩
  funext x
  simp [restrict₂, x.property]

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
  [∀ i, Nonempty (A i)] in
private theorem map_restrict₂_restrict₂ {S T U : Finset V} (μ : FiniteMeasure ((i : U) → A i))
    (hST : S ⊆ T) (hTU : T ⊆ U) :
    (μ.map (restrict₂ hTU)).map (restrict₂ hST) = μ.map (restrict₂ (hST.trans hTU)) := by
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_restrict₂ _) (measurable_restrict₂ _),
    restrict₂_comp_restrict₂]

/-- A rooted running-intersection family has an actual normalized joint law whose each
local marginal has half-L1 error bounded by its recursively charged budget.
The budgets come from the original edge discrepancies, not from a supplied repaired law. -/
theorem exists_joint_le_budget {L : List (ScopeLaw V A × ℝ)} {S : Finset V}
    (h : BudgetedRunningIntersection L S) :
    ∃ w : FiniteMeasure ((i : S) → A i), IsProbabilityMeasure w.toMeasure ∧
      ∀ r b, (r, b) ∈ L →
        ∃ hS : r.scope ⊆ S,
          (∑ a, |(w.map (restrict₂ (π := A) hS)).toMeasure.real {a} -
            r.law.toMeasure.real {a}|) / 2 ≤ b := by
  classical
  induction h with
  | root r hr =>
    refine ⟨r.law, hr, ?_⟩
    intro s b hs
    have he : (s, b) = (r, 0) := by simpa using hs
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    change s = r at h₁
    change b = 0 at h₂
    subst s
    subst b
    refine ⟨Subset.rfl, ?_⟩
    have hmap : r.law.map (restrict₂ (π := A) (Subset.rfl : r.scope ⊆ r.scope)) = r.law := by
      apply FiniteMeasure.toMeasure_injective
      exact Measure.map_id
    rw [hmap]
    simp
  | @insert L S r p b c old hp hP hrun hr hc ih =>
    obtain ⟨w, hwprob, hlocal⟩ := ih
    obtain ⟨hP', hperr⟩ := hlocal p b hp
    obtain ⟨j, hj, hnew⟩ := exists_union_repair_le_parent S r.scope p.scope hP hrun
      w p.law r.law (fun z _ ↦ restrict₂_surjective inter_subset_right z)
    have hmapProb : IsProbabilityMeasure
        (j.toMeasure.map (restrict₂ (π := A) (s := S) subset_union_left)) := by
      change IsProbabilityMeasure (j.map (restrict₂ (π := A) subset_union_left)).toMeasure
      rw [hj]
      exact hwprob
    have hjprob : IsProbabilityMeasure j.toMeasure :=
      Measure.isProbabilityMeasure_of_map
        (measurable_restrict₂ (X := A) (s := S) subset_union_left).aemeasurable
    refine ⟨j, hjprob, ?_⟩
    intro s d hs
    rcases List.mem_cons.1 hs with he | hs
    · have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change s = r at h₁
      change d = c at h₂
      subst s
      subst d
      refine ⟨subset_union_right, ?_⟩
      rw [hc]
      linarith only [hnew, hperr]
    · obtain ⟨hs', herr⟩ := hlocal s d hs
      refine ⟨hs'.trans subset_union_left, ?_⟩
      rw [← map_restrict₂_restrict₂ j hs' subset_union_left, hj]
      exact herr

end

end MeasureTheory.FiniteMeasure.ScopeLaw
