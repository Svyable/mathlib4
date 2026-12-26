/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.DiameterMidpointRepair

/-!
# Repair on finite paths of scopes

For a path of local laws, a variable's occurrences must form an interval. This
implies the running-intersection condition from either endpoint. Mixing the two
endpoint-rooted witnesses bounds every local error by half the sum of the actual
separator discrepancies along the path.
-/

public section

open Finset
open scoped NNReal

namespace MeasureTheory.FiniteMeasure.ScopeLaw

noncomputable section

variable {V : Type*} {A : V → Type*} [DecidableEq V] [∀ i, MeasurableSpace (A i)]
  [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] [∀ i, Nonempty (A i)]

/-- The cumulative scope through a given path vertex, inclusive. -/
def pathScope (r : ℕ → ScopeLaw V A) : ℕ → Finset V
  | 0 => (r 0).scope
  | n + 1 => pathScope r n ∪ (r (n + 1)).scope

omit [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)] [∀ i, Nonempty (A i)] in
theorem mem_pathScope (r : ℕ → ScopeLaw V A) (n : ℕ) (x : V) :
    x ∈ pathScope r n ↔ ∃ i ≤ n, x ∈ (r i).scope := by
  induction n with
  | zero => simp [pathScope]
  | succ n ih =>
    rw [pathScope, mem_union, ih]
    constructor
    · rintro (⟨i, hi, hx⟩ | hx)
      · exact ⟨i, Nat.le_succ_of_le hi, hx⟩
      · exact ⟨n+1, le_rfl, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, h, hx⟩
      · have : i = n+1 := by omega
        subst i
        exact Or.inr hx

private def separatorCost (r p : ScopeLaw V A) (S : Finset V)
    (hr : S ⊆ r.scope) (hp : S ⊆ p.scope) : ℝ :=
  (∑ z, |(r.law.map (restrict₂ (π := A) hr)).toMeasure.real {z} -
    (p.law.map (restrict₂ (π := A) hp)).toMeasure.real {z}|) / 2

/-- Half the sum of absolute atomic separator discrepancies. -/
def pathEdgeCost (r p : ScopeLaw V A) : ℝ :=
  separatorCost r p (r.scope ∩ p.scope) inter_subset_left inter_subset_right

omit [∀ i, Nonempty (A i)] in
private theorem separatorCost_eq (r p : ScopeLaw V A) (S T : Finset V)
    (h : S = T) (hr : S ⊆ r.scope) (hp : S ⊆ p.scope)
    (hr' : T ⊆ r.scope) (hp' : T ⊆ p.scope) :
    separatorCost r p S hr hp = separatorCost r p T hr' hp' := by subst T; rfl

/-- Accumulated actual separator charges from the first vertex. -/
def pathBudget (r : ℕ → ScopeLaw V A) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pathBudget r n + pathEdgeCost (r n) (r (n + 1))

omit [∀ i, Nonempty (A i)] in
private theorem cost_comm (r p : ScopeLaw V A) :
    pathEdgeCost r p = pathEdgeCost p r := by
  unfold pathEdgeCost
  rw [separatorCost_eq p r (p.scope ∩ r.scope) (r.scope ∩ p.scope)
    (inter_comm _ _) inter_subset_left inter_subset_right inter_subset_right inter_subset_left]
  unfold separatorCost
  congr 1
  apply sum_congr rfl
  intro z _
  exact abs_sub_comm _ _

private def pathRoster (r : ℕ → ScopeLaw V A) (b : ℕ → ℝ) :
    ℕ → List (ScopeLaw V A × ℝ)
  | 0 => [(r 0, b 0)]
  | n + 1 => (r (n+1), b (n+1)) :: pathRoster r b n

omit [DecidableEq V] [∀ i, Fintype (A i)] [∀ i, MeasurableSingletonClass (A i)]
    [∀ i, Nonempty (A i)] in
private theorem mem_pathRoster (r : ℕ → ScopeLaw V A) (b : ℕ → ℝ)
    {n i : ℕ} (hi : i ≤ n) : (r i, b i) ∈ pathRoster r b n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    simp [pathRoster]
  | succ n ih =>
    rw [pathRoster, List.mem_cons]
    by_cases h : i ≤ n
    · exact Or.inr (ih h)
    · have : i = n+1 := by omega
      subst i
      exact Or.inl rfl

omit [∀ i, Nonempty (A i)] in
private theorem pathCertificate (r : ℕ → ScopeLaw V A) (N : ℕ) (b : ℕ → ℝ)
    (hprob : ∀ i ≤ N, IsProbabilityMeasure (r i).law.toMeasure)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
      (r i).scope ∩ (r k).scope ⊆ (r j).scope)
    (h0 : b 0 = 0)
    (hstep : ∀ i < N, b (i+1) = b i + pathEdgeCost (r i) (r (i+1))) :
    BudgetedRunningIntersection (pathRoster r b N) (pathScope r N) := by
  induction N with
  | zero =>
    simpa only [pathRoster, pathScope, h0] using BudgetedRunningIntersection.root (r 0) (hprob 0 le_rfl)
  | succ n ih =>
    have hparent : (r n).scope ⊆ pathScope r n := fun x hx ↦
      (mem_pathScope r n x).2 ⟨n, le_rfl, hx⟩
    have hrun : pathScope r n ∩ (r (n+1)).scope ⊆ (r n).scope := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := (mem_pathScope r n x).1 (mem_inter.1 hx).1
      exact hinterval i n (n+1) hi (by omega) le_rfl (mem_inter.2 ⟨hxi, (mem_inter.1 hx).2⟩)
    have hsep : pathScope r n ∩ (r (n+1)).scope = (r n).scope ∩ (r (n+1)).scope :=
      Subset.antisymm (fun x hx ↦ mem_inter.2 ⟨hrun hx, (mem_inter.1 hx).2⟩)
        (fun x hx ↦ mem_inter.2 ⟨hparent (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩)
    have hc : b (n+1) = b n +
        (∑ z, |((r n).law.map (restrict₂ (π := A) hrun)).toMeasure.real {z} -
          ((r (n+1)).law.map (restrict₂ (π := A)
            (s := pathScope r n ∩ (r (n+1)).scope) inter_subset_right)).toMeasure.real {z}|) / 2 := by
      rw [hstep n (by omega)]
      change b n + pathEdgeCost (r n) (r (n+1)) =
        b n + separatorCost (r n) (r (n+1)) (pathScope r n ∩ (r (n+1)).scope)
          hrun inter_subset_right
      unfold pathEdgeCost
      rw [separatorCost_eq (r n) (r (n+1)) _ _ hsep.symm
        inter_subset_left inter_subset_right hrun inter_subset_right]
    exact BudgetedRunningIntersection.insert
      (ih (fun i hi ↦ hprob i (by omega))
        (fun i j k hij hjk hk ↦ hinterval i j k hij hjk (by omega))
        (fun i hi ↦ hstep i (by omega)))
      (mem_pathRoster r b le_rfl) hparent hrun (hprob _ le_rfl) hc

/-- A finite interval-scope path automatically has an endpoint-rooted joint with the
actual accumulated adjacent-separator errors. -/
theorem exists_path_endpoint_repair (r : ℕ → ScopeLaw V A) (N : ℕ)
    (hprob : ∀ i ≤ N, IsProbabilityMeasure (r i).law.toMeasure)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
      (r i).scope ∩ (r k).scope ⊆ (r j).scope) :
    ∃ w : FiniteMeasure ((i : pathScope r N) → A i), IsProbabilityMeasure w.toMeasure ∧
      ∀ i ≤ N, ∃ hS : (r i).scope ⊆ pathScope r N,
        (∑ a, |(w.map (restrict₂ (π := A) hS)).toMeasure.real {a} -
          (r i).law.toMeasure.real {a}|) / 2 ≤ pathBudget r i := by
  obtain ⟨w, hp, hw⟩ := exists_joint_le_budget
    (pathCertificate r N (pathBudget r) hprob hinterval rfl (fun _ _ ↦ rfl))
  exact ⟨w, hp, fun i hi ↦ hw (r i) (pathBudget r i) (mem_pathRoster r _ hi)⟩

end

end MeasureTheory.FiniteMeasure.ScopeLaw
