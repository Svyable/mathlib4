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
      · exact ⟨n + 1, le_rfl, hx⟩
    · rintro ⟨i, hi, hx⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨i, h, hx⟩
      · have : i = n + 1 := by omega
        subst i
        exact Or.inr hx

private def separatorCost (r p : ScopeLaw V A) (S : Finset V)
    (hr : S ⊆ r.scope) (hp : S ⊆ p.scope) : ℝ :=
  (∑ z, |(r.law.map (restrict₂ (π := A) hr)).toMeasure.real {z} -
    (p.law.map (restrict₂ (π := A) hp)).toMeasure.real {z}|) / 2

/-- Half the sum of absolute atomic separator discrepancies. -/
def pathEdgeCost (r p : ScopeLaw V A) : ℝ :=
  separatorCost r p (r.scope ∩ p.scope) inter_subset_left inter_subset_right

omit [∀ i, Nonempty (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem separatorCost_eq (r p : ScopeLaw V A) (S T : Finset V)
    (h : S = T) (hr : S ⊆ r.scope) (hp : S ⊆ p.scope)
    (hr' : T ⊆ r.scope) (hp' : T ⊆ p.scope) :
    separatorCost r p S hr hp = separatorCost r p T hr' hp' := by subst T; rfl

/-- Accumulated actual separator charges from the first vertex. -/
def pathBudget (r : ℕ → ScopeLaw V A) : ℕ → ℝ
  | 0 => 0
  | n + 1 => pathBudget r n + pathEdgeCost (r n) (r (n + 1))

omit [∀ i, Nonempty (A i)] [∀ i, MeasurableSingletonClass (A i)] in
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
  | n + 1 => (r (n + 1), b (n + 1)) :: pathRoster r b n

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
    · have : i = n + 1 := by omega
      subst i
      exact Or.inl rfl

omit [∀ i, Nonempty (A i)] [∀ i, MeasurableSingletonClass (A i)] in
private theorem pathCertificate (r : ℕ → ScopeLaw V A) (N : ℕ) (b : ℕ → ℝ)
    (hprob : ∀ i ≤ N, IsProbabilityMeasure (r i).law.toMeasure)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
      (r i).scope ∩ (r k).scope ⊆ (r j).scope)
    (h0 : b 0 = 0)
    (hstep : ∀ i < N, b (i + 1) = b i + pathEdgeCost (r i) (r (i + 1))) :
    BudgetedRunningIntersection (pathRoster r b N) (pathScope r N) := by
  induction N with
  | zero =>
    simpa only [pathRoster, pathScope, h0] using
      BudgetedRunningIntersection.root (r 0) (hprob 0 le_rfl)
  | succ n ih =>
    have hparent : (r n).scope ⊆ pathScope r n := fun x hx ↦
      (mem_pathScope r n x).2 ⟨n, le_rfl, hx⟩
    have hrun : pathScope r n ∩ (r (n + 1)).scope ⊆ (r n).scope := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := (mem_pathScope r n x).1 (mem_inter.1 hx).1
      exact hinterval i n (n + 1) hi (by omega) le_rfl (mem_inter.2 ⟨hxi, (mem_inter.1 hx).2⟩)
    have hsep : pathScope r n ∩ (r (n + 1)).scope = (r n).scope ∩ (r (n + 1)).scope :=
      Subset.antisymm (fun x hx ↦ mem_inter.2 ⟨hrun hx, (mem_inter.1 hx).2⟩)
        (fun x hx ↦ mem_inter.2 ⟨hparent (mem_inter.1 hx).1, (mem_inter.1 hx).2⟩)
    have hc : b (n + 1) = b n +
        (∑ z, |((r n).law.map (restrict₂ (π := A) hrun)).toMeasure.real {z} -
          ((r (n + 1)).law.map (restrict₂ (π := A)
            (s := pathScope r n ∩ (r (n + 1)).scope)
            inter_subset_right)).toMeasure.real {z}|) / 2 := by
      rw [hstep n (by omega)]
      change b n + pathEdgeCost (r n) (r (n + 1)) =
        b n + separatorCost (r n) (r (n + 1)) (pathScope r n ∩ (r (n + 1)).scope)
          hrun inter_subset_right
      unfold pathEdgeCost
      rw [separatorCost_eq (r n) (r (n + 1)) _ _ hsep.symm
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

/-- A path has a common probability law whose each marginal error is at most half
the total adjacent separator discrepancy. Both endpoint-root constructions and
their complementary charges follow from the interval property. -/
theorem exists_path_half_total_repair (r : ℕ → ScopeLaw V A) (N : ℕ)
    (hprob : ∀ i ≤ N, IsProbabilityMeasure (r i).law.toMeasure)
    (hinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
      (r i).scope ∩ (r k).scope ⊆ (r j).scope) :
    ∃ w : Measure ((i : pathScope r N) → A i), IsProbabilityMeasure w ∧
      ∀ i ≤ N, ∃ hS : (r i).scope ⊆ pathScope r N,
        (∑ a, |(w.map (restrict₂ (π := A) hS)).real {a} -
          (r i).law.toMeasure.real {a}|) / 2 ≤ pathBudget r N / 2 := by
  classical
  let q : ℕ → ScopeLaw V A := fun i ↦ r (N - i)
  let b : ℕ → ℝ := fun i ↦ pathBudget r N - pathBudget r (N - i)
  have hqprob : ∀ i ≤ N, IsProbabilityMeasure (q i).law.toMeasure :=
    fun i _ ↦ hprob (N - i) (Nat.sub_le _ _)
  have hqinterval : ∀ i j k, i ≤ j → j ≤ k → k ≤ N →
      (q i).scope ∩ (q k).scope ⊆ (q j).scope := by
    intro i j k hij hjk hk x hx
    exact hinterval (N-k) (N-j) (N - i) (by omega) (by omega) (by omega)
      (mem_inter.2 ⟨(mem_inter.1 hx).2, (mem_inter.1 hx).1⟩)
  have hb0 : b 0 = 0 := by simp [b]
  have hbstep : ∀ i < N, b (i + 1) = b i + pathEdgeCost (q i) (q (i + 1)) := by
    intro i hi
    have he : N - i = (N - (i + 1)) + 1 := by omega
    dsimp [b, q]
    rw [cost_comm (r (N - i)) (r (N - (i + 1))), he]
    rw [pathBudget]
    ring
  obtain ⟨w₀, hp₀, hw₀⟩ := exists_path_endpoint_repair r N hprob hinterval
  obtain ⟨v, hpv, hv⟩ := exists_joint_le_budget
    (pathCertificate q N b hqprob hqinterval hb0 hbstep)
  have hs : pathScope r N = pathScope q N := by
    ext x
    rw [mem_pathScope, mem_pathScope]
    constructor
    · rintro ⟨i, hi, hx⟩
      refine ⟨N - i, by omega, ?_⟩
      change x ∈ (r (N - (N - i))).scope
      rwa [show N - (N - i) = i by omega]
    · rintro ⟨i, hi, hx⟩
      exact ⟨N - i, by omega, hx⟩
  let w₁ := v.map (restrict₂ (π := A) (le_of_eq hs))
  have hp₁ : IsProbabilityMeasure w₁.toMeasure := by
    dsimp [w₁]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_restrict₂ _).aemeasurable).2 hpv
  let I := {i : ℕ // i ≤ N}
  let hS (i : I) : (r i.val).scope ⊆ pathScope r N := fun x hx ↦
    (mem_pathScope r N x).2 ⟨i.val, i.property, hx⟩
  let f (i : I) : ((j : pathScope r N) → A j) → ((j : (r i.val).scope) → A j) :=
    restrict₂ (π := A) (hS i)
  have hf : ∀ i, Measurable (f i) := fun _ ↦ measurable_restrict₂ _
  have hleft (i : I) :
      (∑ a, |(w₀.toMeasure.map (f i)).real {a} -
        (r i.val).law.toMeasure.real {a}|) / 2 ≤ pathBudget r i.val := by
    obtain ⟨h, hh⟩ := hw₀ i.val i.property
    simpa only [f, FiniteMeasure.toMeasure_map] using hh
  have hright (i : I) :
      (∑ a, |(w₁.toMeasure.map (f i)).real {a} -
        (r i.val).law.toMeasure.real {a}|) / 2 ≤ pathBudget r N - pathBudget r i.val := by
    have he : q (N - i.val) = r i.val := by
      dsimp [q]
      rw [show N - (N - i.val) = i.val by omega]
    have hb : b (N - i.val) = pathBudget r N - pathBudget r i.val := by
      dsimp [b]
      rw [show N - (N - i.val) = i.val by omega]
    have hm : (r i.val, pathBudget r N - pathBudget r i.val) ∈ pathRoster q b N := by
      rw [← he, ← hb]
      exact mem_pathRoster q b (by omega)
    obtain ⟨h, hh⟩ := hv _ _ hm
    simpa only [w₁, f, FiniteMeasure.toMeasure_map, Measure.map_map (measurable_restrict₂ _)
      (measurable_restrict₂ _), restrict₂_comp_restrict₂] using hh
  let (i : I) : IsFiniteMeasure (r i.val).law.toMeasure := inferInstance
  obtain ⟨w, hwp, hw⟩ := exists_mixed_marginal_budget w₀.toMeasure w₁.toMeasure f hf
    (fun i ↦ (r i.val).law.toMeasure) (fun i ↦ pathBudget r i.val)
    (fun i ↦ pathBudget r N - pathBudget r i.val) hleft hright
    (1 / 2) (1 / 2) (by norm_num)
  refine ⟨w, hwp, fun i hi ↦ ⟨hS ⟨i, hi⟩, ?_⟩⟩
  have h := hw ⟨i, hi⟩
  simp only [f, NNReal.coe_div, NNReal.coe_one, NNReal.coe_two] at h
  linarith only [h]

end

end MeasureTheory.FiniteMeasure.ScopeLaw
