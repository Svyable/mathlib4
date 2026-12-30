import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.GroupTheory.Perm.Cycle.Return
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace Equiv.Perm
variable {α : Type*} [Fintype α] (S : Finset α)

private theorem attain (d : S → ℕ) (h : ∑ x, (d x + 1) ≤ Fintype.card α) :
    ∃ p : Perm α, ∀ x : S, p.firstReturnTime S x = d x + 1 ∧
      (p ^ (d x + 1)) x.val = x.val := by
  classical
  let B := Σ x : S, Fin (d x + 1)
  have hc : Fintype.card B ≤ Fintype.card α := by
    simpa [B, Fintype.card_sigma] using h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  let z : S → B := fun x => ⟨x, 0⟩
  have hz : Function.Injective z := fun _ _ e => congrArg Sigma.fst e
  obtain ⟨σ, hσ⟩ := exists_extending_pair (fun x => i (z x)) (fun x : S => x.val)
    (i.injective.comp hz) Subtype.val_injective
  let j : B → α := fun b => σ (i b)
  have hj : Function.Injective j := σ.injective.comp i.injective
  let r : B ≃ B := Equiv.sigmaCongrRight fun x : S => finRotate (d x + 1)
  obtain ⟨p, hp⟩ := exists_extending_pair j (fun b => j (r b)) hj (hj.comp r.injective)
  refine ⟨p, fun x => ?_⟩
  have step (k : ℕ) (hk : k ≤ d x) :
      (p ^ k) x.val = j ⟨x, ⟨k, Nat.lt_succ_of_le hk⟩⟩ := by
    induction k with
    | zero => rw [pow_zero, one_apply]; exact (hσ x).symm
    | succ k ih =>
      rw [pow_succ', mul_apply, ih (by omega), hp]
      change j ⟨x, finRotate (d x + 1) ⟨k, by omega⟩⟩ = _
      rw [finRotate_of_lt (show k < d x from hk)]
  have back : (p ^ (d x + 1)) x.val = x.val := by
    rw [pow_succ', mul_apply, step _ le_rfl, hp]
    change j ⟨x, finRotate (d x + 1) (Fin.last _)⟩ = _
    rw [finRotate_last]
    exact hσ x
  refine ⟨le_antisymm (p.firstReturnTime_le S x (Nat.succ_pos _) (by rw [back]; exact x.property)) ?_, back⟩
  by_contra! ht
  have hm := p.firstReturnTime_mem S x
  rw [step _ (Nat.le_of_lt_succ ht)] at hm
  let y : S := ⟨_, hm⟩
  have he : (⟨x, ⟨p.firstReturnTime S x, ht⟩⟩ : B) = z y := hj (hσ y).symm
  have he' : p.firstReturnTime S x = 0 := congrArg (fun b : B => b.2.val) he
  exact (p.firstReturnTime_pos S x).ne' he'

private theorem realize (t : S → ℕ) (ht : ∀ x, 0 < t x)
    (h : ∑ x, t x ≤ Fintype.card α) :
    ∃ p : Perm α, ∀ x : S, p.firstReturnTime S x = t x ∧ (p ^ t x) x.val = x.val := by
  have he : (fun x => t x - 1 + 1) = t := funext fun x => Nat.sub_add_cancel (ht x)
  have hh : ∑ x, (t x - 1 + 1) ≤ Fintype.card α := by
    simpa only [show ∀ x, t x - 1 + 1 = t x from fun x => congrFun he x] using h
  obtain ⟨p, hp⟩ := attain S (fun x => t x - 1) hh
  exact ⟨p, fun x => by simpa only [Nat.sub_add_cancel (ht x)] using hp x⟩

theorem realizable_iff (t : S → ℕ) :
    (∃ p : Perm α, p.firstReturnTime S = t) ↔
      (∀ x, 0 < t x) ∧ ∑ x, t x ≤ Fintype.card α := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.firstReturnTime_pos S, p.sum_firstReturnTime_le_card S⟩
  · rintro ⟨ht, h⟩
    obtain ⟨p, hp⟩ := realize S t ht h
    exact ⟨p, funext fun x => (hp x).1⟩

theorem period_client (t : S → ℕ) (ht : ∀ x, 0 < t x)
    (h : ∑ x, t x ≤ Fintype.card α) :
    ∃ p : Perm α, ∀ x : S, p.firstReturnTime S x = t x ∧
      Function.minimalPeriod (⇑p) x.val = t x := by
  obtain ⟨p, hp⟩ := realize S t ht h
  refine ⟨p, fun x => ⟨(hp x).1, ?_⟩⟩
  have ha : Function.IsPeriodicPt (⇑p) (t x) x.val := by
    change (⇑p)^[t x] x.val = x.val
    simpa only [coe_pow] using (hp x).2
  refine le_antisymm (ha.minimalPeriod_le (ht x)) ?_
  rw [← (hp x).1]
  apply p.firstReturnTime_le S x (ha.minimalPeriod_pos (ht x))
  rw [coe_pow, Function.iterate_minimalPeriod]
  exact x.property

/-- A prescribed return profile can simultaneously prescribe all periodic point
sets on the marked labels, even when some periods repeat. -/
theorem period_sets (t : S → ℕ) (ht : ∀ x, 0 < t x)
    (h : ∑ x, t x ≤ Fintype.card α) :
    ∃ p : Perm α, p.firstReturnTime S = t ∧
      ∀ (x : S) (n : ℕ), x.val ∈ Function.ptsOfPeriod (⇑p) n ↔ t x ∣ n := by
  obtain ⟨p, hp⟩ := period_client S t ht h
  refine ⟨p, funext fun x => (hp x).1, fun x n => ?_⟩
  rw [Function.mem_ptsOfPeriod, Function.isPeriodicPt_iff_minimalPeriod_dvd, (hp x).2]

omit [Fintype α] in
private theorem mass (t : S → ℕ) (ht : ∀ x, 0 < t x) :
    (∑ x, (t x - 1)) + S.card = ∑ x, t x := by
  calc
    _ = ∑ x, (t x - 1 + 1) := by simp [sum_add_distrib]
    _ = _ := sum_congr rfl fun x _ => Nat.sub_add_cancel (ht x)

theorem spectrum_card :
    Nat.card {t : S → ℕ // ∃ p : Perm α, p.firstReturnTime S = t} =
      (Fintype.card α).choose S.card := by
  classical
  let N := Fintype.card α
  have hs : S.card ≤ N := Finset.card_le_univ S
  let A := {t : S → ℕ // ∃ p : Perm α, p.firstReturnTime S = t}
  let C := {f : Option S → ℕ // ∑ i, f i = N - S.card}
  let e : A ≃ C := {
    toFun := fun t => ⟨fun o => match o with
      | none => N - ∑ x, t.val x
      | some x => t.val x - 1, by
        obtain ⟨ht, h⟩ := (realizable_iff S t.val).mp t.property
        change ∑ x, t.val x ≤ N at h
        rw [Fintype.sum_option]
        change N - (∑ x, t.val x) + (∑ x, (t.val x - 1)) = N - S.card
        have := mass S t.val ht
        omega⟩
    invFun := fun f => ⟨fun x => f.val (some x) + 1, by
      apply (realizable_iff S _).mpr
      refine ⟨fun x => Nat.succ_pos _, ?_⟩
      have hf := f.property
      rw [Fintype.sum_option] at hf
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
      change (∑ x, f.val (some x)) + S.card ≤ N
      omega⟩
    left_inv := by
      intro t
      apply Subtype.ext
      funext x
      exact Nat.sub_add_cancel (((realizable_iff S t.val).mp t.property).1 x)
    right_inv := by
      intro f
      apply Subtype.ext
      funext o
      cases o with
      | some x => exact Nat.add_sub_cancel _ _
      | none =>
        change N - (∑ x, (f.val (some x) + 1)) = f.val none
        have hf := f.property
        rw [Fintype.sum_option] at hf
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
        omega }
  have ec : A ≃ Sym (Option S) (N - S.card) :=
    e.trans (Sym.equivNatSumOfFintype (Option S) (N - S.card)).symm
  change Nat.card A = N.choose S.card
  rw [Nat.card_congr ec, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose,
    Fintype.card_option, Fintype.card_coe,
    show S.card + 1 + (N - S.card) - 1 = N by omega, Nat.choose_symm hs]

#print axioms realizable_iff
#print axioms spectrum_card
#print axioms period_client
#print axioms period_sets
end Equiv.Perm

namespace Equiv.Perm
variable {α : Type*} [Fintype α] (S : Finset α)

private abbrev Slots (d : S → ℕ) := Σ x : S, Fin (d x + 1)

private def nextSlot (σ : Perm S) (d : S → ℕ) (b : Slots S d) : Slots S d :=
  if h : b.2.val < d b.1 then ⟨b.1, ⟨b.2.val + 1, Nat.succ_lt_succ h⟩⟩
  else ⟨σ b.1, 0⟩

omit [Fintype α] in
private theorem next_surj (σ : Perm S) (d : S → ℕ) :
    Function.Surjective (nextSlot S σ d) := by
  rintro ⟨x, ⟨_ | k, hk⟩⟩
  · refine ⟨⟨σ.symm x, Fin.last _⟩, ?_⟩
    have e := congrArg (fun y : S => (⟨y, 0⟩ : Slots S d)) (σ.apply_symm_apply x)
    change nextSlot S σ d ⟨σ.symm x, Fin.last _⟩ = ⟨x, 0⟩
    unfold nextSlot
    split
    · rename_i h
      exact (lt_irrefl _ h).elim
    · exact e
  · refine ⟨⟨x, ⟨k, by omega⟩⟩, ?_⟩
    simp [nextSlot, show k < d x by omega]

private def pathAt (d : S → ℕ) (p : Perm α) (b : Slots S d) : α :=
  (p ^ b.2.val) b.1.val

private theorem path_inj (p : Perm α) (t : S → ℕ) (ht : p.firstReturnTime S = t) :
    Function.Injective (fun b : Σ x : S, Fin (t x) => (p ^ b.2.val) b.1.val) := by
  subst t
  exact Subtype.val_injective.comp (p.returnSegmentEquiv S).injective

private theorem path_step (σ : Perm S) (d : S → ℕ) (p : Perm α)
    (ht : p.firstReturnTime S = fun x => d x + 1) (hp : p.firstReturnPerm S = σ)
    (b : Slots S d) : p (pathAt S d p b) = pathAt S d p (nextSlot S σ d b) := by
  rcases b with ⟨x, i⟩
  have he : (p ^ p.firstReturnTime S x) x.val = (σ x).val :=
    by
      change (p.firstReturnPerm S x).val = (σ x).val
      rw [hp]
  rw [ht] at he
  unfold nextSlot
  split
  · change p ((p ^ i.val) x.val) = (p ^ (i.val + 1)) x.val
    rw [pow_succ', mul_apply]
  · rename_i hi
    change ¬ i.val < d x at hi
    have hlast : i.val = d x := by omega
    change p ((p ^ i.val) x.val) = (p ^ (0 : ℕ)) (σ x).val
    rw [pow_zero, one_apply, hlast, ← mul_apply, ← pow_succ']
    exact he

private theorem path_read (σ : Perm S) (d : S → ℕ) (p : Perm α)
    (f : Slots S d → α) (hf : Function.Injective f)
    (hz : ∀ x : S, f ⟨x, 0⟩ = x.val)
    (hs : ∀ b, p (f b) = f (nextSlot S σ d b)) :
    (p.firstReturnTime S = fun x => d x + 1) ∧ p.firstReturnPerm S = σ ∧
      pathAt S d p = f := by
  have walk (x : S) (k : ℕ) (hk : k ≤ d x) :
      (p ^ k) x.val = f ⟨x, ⟨k, Nat.lt_succ_of_le hk⟩⟩ := by
    induction k with
    | zero => rw [pow_zero, one_apply]; exact (hz x).symm
    | succ k ih =>
      rw [pow_succ', mul_apply, ih (by omega), hs]
      simp [nextSlot, show k < d x from hk]
  have back (x : S) : (p ^ (d x + 1)) x.val = (σ x).val := by
    rw [pow_succ', mul_apply, walk x _ le_rfl, hs]
    simp [nextSlot, hz]
  have ht (x : S) : p.firstReturnTime S x = d x + 1 := by
    refine le_antisymm (p.firstReturnTime_le S x (Nat.succ_pos _) ?_) ?_
    · rw [back]; exact (σ x).property
    by_contra! h
    have hm := p.firstReturnTime_mem S x
    rw [walk x _ (Nat.le_of_lt_succ h)] at hm
    let y : S := ⟨_, hm⟩
    have he : (⟨x, ⟨p.firstReturnTime S x, h⟩⟩ : Slots S d) = ⟨y, 0⟩ := hf (hz y).symm
    exact (p.firstReturnTime_pos S x).ne' (congrArg (fun b : Slots S d => b.2.val) he)
  refine ⟨funext ht, ?_, ?_⟩
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    change (p ^ p.firstReturnTime S x) x.val = (σ x).val
    rw [ht, back]
  · funext b
    exact walk b.1 b.2.val (Nat.le_of_lt_succ b.2.isLt)

/-- Replacing the arrows on the occupied slots turns a realization into a
permutation fixing every label. The same choice of extension undoes this operation. -/
private theorem count_paths (σ : Perm S) (d : S → ℕ)
    (h : ∑ x, (d x + 1) ≤ Fintype.card α) :
    Nat.card {p : Perm α // (p.firstReturnTime S = fun x => d x + 1) ∧
      p.firstReturnPerm S = σ} = Nat.factorial (Fintype.card α - S.card) := by
  classical
  let B := Slots S d
  have hc : Fintype.card B ≤ Fintype.card α := by
    simpa [B, Slots, Fintype.card_sigma] using h
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le hc
  let z : S → B := fun x => ⟨x, 0⟩
  have hz : Function.Injective z := fun _ _ e => congrArg Sigma.fst e
  obtain ⟨u, hu⟩ := exists_extending_pair (fun x => i (z x)) (fun x : S => x.val)
    (i.injective.comp hz) Subtype.val_injective
  let j : B → α := fun b => u (i b)
  have hj : Function.Injective j := u.injective.comp i.injective
  let r := nextSlot S σ d
  have hr : Function.Surjective r := next_surj S σ d
  have hi : Function.Injective r := Finite.injective_iff_surjective.mpr hr
  have extend (f : B → α) : ∃ e : Perm α, Function.Injective f → ∀ b, e (j (r b)) = f b := by
    by_cases hf : Function.Injective f
    · obtain ⟨e, he⟩ := exists_extending_pair (fun b => j (r b)) f (hj.comp hi) hf
      exact ⟨e, fun _ => he⟩
    · exact ⟨1, fun h' => (hf h').elim⟩
  choose e he using extend
  let A := {p : Perm α // (p.firstReturnTime S = fun x => d x + 1) ∧
    p.firstReturnPerm S = σ}
  let F := permsOfFinset (Sᶜ)
  let g : A → Perm α := fun p => p.val * e (pathAt S d p.val)
  have read (p : A) (b : B) : g p (j b) = pathAt S d p.val b := by
    obtain ⟨a, rfl⟩ := hr b
    have hf : Function.Injective (pathAt S d p.val) :=
      path_inj S p.val _ p.property.1
    change p.val (e (pathAt S d p.val) (j (r a))) = _
    rw [he _ hf, path_step S σ d p.val p.property.1 p.property.2]
  have lands (p : A) : g p ∈ F := by
    apply mem_perms_of_finset_iff.mpr
    intro x hx
    apply Finset.mem_compl.mpr
    intro hxs
    let y : S := ⟨x, hxs⟩
    apply hx
    calc
      g p x = g p (j (z y)) := congrArg (g p) (hu y).symm
      _ = _ := by rw [read]; simp [pathAt, z, y]
  let G : A → F := fun p => ⟨g p, lands p⟩
  have inj : Function.Injective G := by
    intro p q hpq
    have hg : g p = g q := congrArg Subtype.val hpq
    have heq : pathAt S d p.val = pathAt S d q.val := by
      funext b
      rw [← read, ← read, hg]
    unfold g at hg
    rw [heq] at hg
    exact Subtype.ext (mul_right_cancel hg)
  have surj : Function.Surjective G := by
    rintro ⟨q, hq⟩
    let f : B → α := fun b => q (j b)
    have hf : Function.Injective f := q.injective.comp hj
    have hzero (x : S) : f ⟨x, 0⟩ = x.val := by
      change q (j (z x)) = _
      have hx : j (z x) = x.val := hu x
      rw [hx]
      by_contra hn
      exact (Finset.mem_compl.mp (mem_perms_of_finset_iff.mp hq hn)) x.property
    let p := q * (e f)⁻¹
    have step (b : B) : p (f b) = f (r b) := by
      change q ((e f)⁻¹ (f b)) = q (j (r b))
      rw [← he f hf b]
      exact congrArg q ((e f).symm_apply_apply _)
    obtain ⟨ht, hp, hpath⟩ := path_read S σ d p f hf hzero step
    refine ⟨⟨p, ht, hp⟩, Subtype.ext ?_⟩
    change p * e (pathAt S d p) = q
    rw [hpath]
    simp [p]
  change Nat.card A = _
  rw [Nat.card_congr (Equiv.ofBijective G ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe, show F = permsOfFinset Sᶜ from rfl, card_perms_of_finset,
    Finset.card_compl]

/-- Each feasible labelled profile and each prescribed return permutation
have exactly as many lifts as there are permutations of the unmarked points. -/
theorem joint_card (σ : Perm S) (t : S → ℕ) :
    Nat.card {p : Perm α // p.firstReturnTime S = t ∧ p.firstReturnPerm S = σ} =
      if (∀ x, 0 < t x) ∧ ∑ x, t x ≤ Fintype.card α then
        Nat.factorial (Fintype.card α - S.card) else 0 := by
  classical
  split
  · rename_i h
    let d := fun x => t x - 1
    have hd : (fun x => d x + 1) = t := funext fun x => Nat.sub_add_cancel (h.1 x)
    have hh : ∑ x, (d x + 1) ≤ Fintype.card α := by
      simpa only [show ∀ x, d x + 1 = t x from fun x => congrFun hd x] using h.2
    have hc := count_paths S σ d hh
    rw [hd] at hc
    exact hc
  · rename_i h
    let _ : IsEmpty {p : Perm α // p.firstReturnTime S = t ∧ p.firstReturnPerm S = σ} :=
      ⟨fun p => h ((realizable_iff S t).mp ⟨p.val, p.property.1⟩)⟩
    exact Nat.card_of_isEmpty

theorem joint_realizable_iff (σ : Perm S) (t : S → ℕ) :
    (∃ p : Perm α, p.firstReturnTime S = t ∧ p.firstReturnPerm S = σ) ↔
      (∀ x, 0 < t x) ∧ ∑ x, t x ≤ Fintype.card α := by
  classical
  constructor
  · rintro ⟨p, ht, _⟩
    exact (realizable_iff S t).mp ⟨p, ht⟩
  · intro h
    have hc := joint_card S σ t
    rw [ite_eq_left h] at hc
    have hn := Nat.card_pos_iff.mp (hc.symm ▸ Nat.factorial_pos (Fintype.card α - S.card) :
      0 < Nat.card {p : Perm α // p.firstReturnTime S = t ∧ p.firstReturnPerm S = σ})
    obtain ⟨p⟩ := hn.1
    exact ⟨p.val, p.property⟩

#print axioms joint_card
#print axioms joint_realizable_iff
end Equiv.Perm

namespace Equiv.Perm
open scoped BigOperators
variable {α : Type*} [Fintype α] (S : Finset α)

private abbrev Above (a : S → ℕ) (N : ℕ) :=
  {t : S → ℕ // (∀ x, a x < t x) ∧ ∑ x, t x ≤ N}

omit [Fintype α] in
private theorem min_mass (a t : S → ℕ) (h : ∀ x, a x < t x) :
    (∑ x, a x) + S.card ≤ ∑ x, t x := by
  calc
    _ = ∑ x, (a x + 1) := by simp [sum_add_distrib]
    _ ≤ _ := sum_le_sum fun x _ => h x

omit [Fintype α] in
private noncomputable def aboveEquiv (a : S → ℕ) (N : ℕ)
    (h : (∑ x, a x) + S.card ≤ N) :
    Above S a N ≃ Sym (Option S) (N - (∑ x, a x) - S.card) := by
  classical
  let L := N - (∑ x, a x) - S.card
  refine Equiv.trans ?_ (Sym.equivNatSumOfFintype (Option S) L).symm
  exact {
    toFun := fun t => ⟨fun o => match o with
      | none => N - ∑ x, t.val x
      | some x => t.val x - (a x + 1), by
        rw [Fintype.sum_option]
        have he : (∑ x, (t.val x - (a x + 1))) + ((∑ x, a x) + S.card) = ∑ x, t.val x := by
          rw [show (∑ x, a x) + S.card = ∑ x, (a x + 1) by simp [sum_add_distrib],
            ← sum_add_distrib]
          exact sum_congr rfl fun x _ => Nat.sub_add_cancel (t.property.1 x)
        change N - (∑ x, t.val x) + (∑ x, (t.val x - (a x + 1))) = L
        have := t.property.2
        unfold L
        omega⟩
    invFun := fun f => ⟨fun x => f.val (some x) + (a x + 1), by
      refine ⟨fun x => by dsimp; omega, ?_⟩
      have hf := f.property
      rw [Fintype.sum_option] at hf
      unfold L at hf
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
      omega⟩
    left_inv := by
      intro t
      apply Subtype.ext
      funext x
      exact Nat.sub_add_cancel (t.property.1 x)
    right_inv := by
      intro f
      apply Subtype.ext
      funext o
      cases o with
      | some x => exact Nat.add_sub_cancel _ _
      | none =>
        change N - (∑ x, (f.val (some x) + (a x + 1))) = f.val none
        have hf := f.property
        rw [Fintype.sum_option] at hf
        unfold L at hf
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
        omega }

theorem tail_card (B : Finset (Perm S)) (a : S → ℕ) :
    Nat.card {p : Perm α // p.firstReturnPerm S ∈ B ∧ ∀ x, a x < p.firstReturnTime S x} =
      B.card * (Fintype.card α - ∑ x, a x).choose S.card *
        Nat.factorial (Fintype.card α - S.card) := by
  classical
  let N := Fintype.card α
  let E := {p : Perm α // p.firstReturnPerm S ∈ B ∧ ∀ x, a x < p.firstReturnTime S x}
  by_cases h : (∑ x, a x) + S.card ≤ N
  · let T := Above S a N
    let e := aboveEquiv S a N h
    let _ : Fintype T := Fintype.ofEquiv _ e.symm
    have ct : Fintype.card T = (N - ∑ x, a x).choose S.card := by
      rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_option,
        Fintype.card_coe, show S.card + 1 + (N - (∑ x, a x) - S.card) - 1 =
          N - ∑ x, a x by omega, Nat.choose_symm (show S.card ≤ N - ∑ x, a x by omega)]
    let F := fun u : B × T => {p : Perm α //
      p.firstReturnTime S = u.2.val ∧ p.firstReturnPerm S = u.1.val}
    let g : (Σ u, F u) → E := fun ⟨u, p⟩ => ⟨p.val, by
      rw [p.property.1, p.property.2]
      exact ⟨u.1.property, u.2.property.1⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · rintro ⟨u, p⟩ ⟨v, q⟩ he
        have he' : p.val = q.val := congrArg Subtype.val he
        have huv : u = v := by
          apply Prod.ext
          · exact Subtype.ext (p.property.2.symm.trans (he'.symm ▸ q.property.2))
          · exact Subtype.ext (p.property.1.symm.trans (he'.symm ▸ q.property.1))
        subst v
        exact congrArg (Sigma.mk u) (Subtype.ext he' : p = q)
      · rintro ⟨p, hp⟩
        exact ⟨⟨(⟨p.firstReturnPerm S, hp.1⟩,
          ⟨p.firstReturnTime S, hp.2, p.sum_firstReturnTime_le_card S⟩), ⟨p, rfl, rfl⟩⟩, rfl⟩
    have cf (u : B × T) : Nat.card (F u) = Nat.factorial (N - S.card) := by
      unfold F
      rw [joint_card, ite_eq_left ⟨fun x => Nat.zero_lt_of_lt (u.2.property.1 x), u.2.property.2⟩]
    change Nat.card E = _
    rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma]
    simp only [cf, sum_const, card_univ, Fintype.card_prod, Fintype.card_coe, ct, smul_eq_mul]
    rfl
  · have hm : S.card ≠ 0 := by
      intro hz
      have he : S = ∅ := card_eq_zero.mp hz
      subst S
      simp at h
    let _ : IsEmpty E := ⟨fun p => h ((min_mass S a _ p.property.2).trans
      (p.val.sum_firstReturnTime_le_card S))⟩
    change Nat.card E = B.card * (N - ∑ x, a x).choose S.card * _
    rw [Nat.card_of_isEmpty, Nat.choose_eq_zero_of_lt (by omega), mul_zero, zero_mul]


open scoped Classical

/-- Binomial score for the excess beyond a strict lower threshold. -/
def excessScore (n a k : ℕ) : ℕ := if a < n then (n - (a + 1)).choose k else 0

private theorem score_step (n a k : ℕ) (hk : 0 < k) :
    excessScore n a k =
      excessScore n (a + 1) (k - 1) + excessScore n (a + 1) k := by
  unfold excessScore
  by_cases h : a + 1 < n
  · rw [ite_eq_left (show a < n by omega), ite_eq_left h, ite_eq_left h]
    conv => lhs; rw [show n - (a + 1) = n - (a + 1 + 1) + 1 by omega,
      show k = k - 1 + 1 by omega, Nat.choose_succ_succ']
    rw [Nat.sub_add_cancel hk]
  · rw [ite_eq_right h, ite_eq_right h]
    split
    · exact Nat.choose_eq_zero_of_lt (by omega)
    · rfl

private theorem score_zero (p : Perm α) (a : S → ℕ) :
    (∏ x, excessScore (p.firstReturnTime S x) (a x) 0) =
      if ∀ x, a x < p.firstReturnTime S x then 1 else 0 := by
  split
  · rename_i h
    exact prod_eq_one fun x _ => by simp [excessScore, h x]
  · rename_i h
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact prod_eq_zero (mem_univ x) (by simp [excessScore, hx])

omit [Fintype α] in
private theorem score_prod_step (n a k : S → ℕ) (i : S) (hi : 0 < k i) :
    (∏ x, excessScore (n x) (a x) (k x)) =
      (∏ x, excessScore (n x) (Function.update a i (a i + 1) x)
        (Function.update k i (k i - 1) x)) +
      (∏ x, excessScore (n x) (Function.update a i (a i + 1) x) (k x)) := by
  let P := ∏ x ∈ univ.erase i, excessScore (n x) (a x) (k x)
  have aux (b c : S → ℕ) (hb : ∀ x, x ≠ i → b x = a x) (hc : ∀ x, x ≠ i → c x = k x) :
      (∏ x, excessScore (n x) (b x) (c x)) = P * excessScore (n i) (b i) (c i) := by
    rw [← prod_erase_mul _ _ (mem_univ i)]
    congr 1
    exact prod_congr rfl fun x hx => by rw [hb x (mem_erase.mp hx).1, hc x (mem_erase.mp hx).1]
  rw [aux a k (by simp) (by simp),
    aux (Function.update a i (a i + 1)) (Function.update k i (k i - 1))
      (fun x hx => Function.update_of_ne hx _ _) (fun x hx => Function.update_of_ne hx _ _),
    aux (Function.update a i (a i + 1)) k (fun x hx => Function.update_of_ne hx _ _) (by simp),
    Function.update_self, Function.update_self, score_step _ _ _ hi, mul_add]


omit [Fintype α] in
private theorem update_sum (k : S → ℕ) (i : S) (v : ℕ) :
    (∑ x, Function.update k i v x) + k i = (∑ x, k x) + v := by
  have he : (∑ x ∈ univ.erase i, Function.update k i v x) = ∑ x ∈ univ.erase i, k x :=
    sum_congr rfl fun x hx => Function.update_of_ne (mem_erase.mp hx).1 _ _
  rw [← sum_erase_add _ (Function.update k i v) (mem_univ i),
    ← sum_erase_add _ k (mem_univ i), he, Function.update_self]
  omega

/-- Mixed binomial moments, simultaneously restricted by a return-permutation
event and an arbitrary vector of strict lower thresholds. -/
theorem mixed_sum (B : Finset (Perm S)) (a k : S → ℕ) :
    (∑ p : Perm α, if p.firstReturnPerm S ∈ B then
      ∏ x, excessScore (p.firstReturnTime S x) (a x) (k x) else 0) =
      B.card * (Fintype.card α - ∑ x, a x).choose (S.card + ∑ x, k x) *
        Nat.factorial (Fintype.card α - S.card) := by
  induction hn : Fintype.card α - ∑ x, a x using Nat.strong_induction_on generalizing a k with
  | ind n ih =>
    by_cases hz : ∀ x, k x = 0
    · have he := tail_card S B a
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at he
      have both (P Q : Prop) [Decidable P] [Decidable Q] :
          (if P then if Q then (1 : ℕ) else 0 else 0) = (if P ∧ Q then 1 else 0) := by
        by_cases h : P <;> simp [h]
      simp only [hz, score_zero, sum_const_zero, add_zero, both]
      rw [← hn, ← he, ← sum_filter, sum_const, smul_eq_mul, mul_one]
    push Not at hz
    obtain ⟨i, hi⟩ := hz
    have hpos : 0 < k i := Nat.pos_of_ne_zero hi
    by_cases h0 : n = 0
    · rw [h0] at hn ⊢
      have hs : 0 < S.card := card_pos.mpr ⟨i.val, i.property⟩
      rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, zero_mul]
      apply sum_eq_zero
      intro p _
      split
      · have hx : ¬ ∀ x, a x < p.firstReturnTime S x := by
          intro h
          have := (min_mass S a _ h).trans (p.sum_firstReturnTime_le_card S)
          omega
        push Not at hx
        obtain ⟨x, hx⟩ := hx
        exact prod_eq_zero (mem_univ x) (by simp [excessScore, hx])
      · rfl
    let b := Function.update a i (a i + 1)
    let l := Function.update k i (k i - 1)
    have hb : (∑ x, b x) = (∑ x, a x) + 1 := by
      have := update_sum S a i (a i + 1)
      unfold b
      omega
    have hl : (∑ x, k x) = (∑ x, l x) + 1 := by
      have := update_sum S k i (k i - 1)
      unfold l
      omega
    have hbn : Fintype.card α - ∑ x, b x = n - 1 := by omega
    have ih1 := ih (n - 1) (by omega) b l hbn
    have ih2 := ih (n - 1) (by omega) b k hbn
    have step (p : Perm α) := score_prod_step S (p.firstReturnTime S) a k i hpos
    have split_if (P : Prop) [Decidable P] (u v : ℕ) :
        (if P then u + v else 0) = (if P then u else 0) + (if P then v else 0) := by
      split <;> simp
    simp_rw [step, split_if]
    rw [sum_add_distrib, ih1, ih2, ← add_mul, ← mul_add]
    rw [hl, ← Nat.add_assoc]
    have hp := Nat.choose_succ_succ' (n - 1) (S.card + ∑ x, l x)
    rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hp
    rw [hp]


/-- Uniform expectation of every thresholded mixed binomial moment. -/
theorem mixed_expect (B : Finset (Perm S)) (a k : S → ℕ) :
    (𝔼 p : Perm α, (if p.firstReturnPerm S ∈ B then
      ((∏ x, excessScore (p.firstReturnTime S x) (a x) (k x) : ℕ) : ℚ) else 0)) =
    ((B.card * (Fintype.card α - ∑ x, a x).choose (S.card + ∑ x, k x) *
        Nat.factorial (Fintype.card α - S.card) : ℕ) : ℚ) /
      Nat.factorial (Fintype.card α) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, ← mixed_sum S B a k]
  rw [Nat.cast_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  split <;> simp

theorem joint_tail (B : Finset (Perm S)) (a : S → ℕ) :
    (𝔼 p : Perm α, if p.firstReturnPerm S ∈ B ∧ (∀ x, a x < p.firstReturnTime S x)
      then (1 : ℚ) else 0) =
    ((B.card * (Fintype.card α - ∑ x, a x).choose S.card *
        Nat.factorial (Fintype.card α - S.card) : ℕ) : ℚ) /
      Nat.factorial (Fintype.card α) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_perm, ← tail_card S B a,
    Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_filter]
  simp

omit [Fintype α] in
private theorem box_identity (t u : S → ℕ) (ht : ∀ x, 0 < t x) :
    (if ∀ x, t x ≤ u x then (1 : ℚ) else 0) =
      ∑ T ∈ (univ : Finset S).powerset, (-1 : ℚ) ^ T.card *
        (if ∀ x, (if x ∈ T then u x else 0) < t x then 1 else 0) := by
  let f : S → ℚ := fun x => if u x < t x then 1 else 0
  have hprod (T : Finset S) : (∏ x ∈ T, f x) =
      if ∀ x, (if x ∈ T then u x else 0) < t x then 1 else 0 := by
    split
    · rename_i h
      apply prod_eq_one
      intro x hx
      have hx' := h x
      rw [ite_eq_left hx] at hx'
      exact ite_eq_left hx'
    · rename_i h
      push Not at h
      obtain ⟨x, hx⟩ := h
      by_cases hm : x ∈ T
      · rw [ite_eq_left hm] at hx
        exact prod_eq_zero hm (ite_eq_right (not_lt.mpr hx))
      · rw [ite_eq_right hm] at hx
        exact (not_lt.mpr hx (ht x)).elim
  have hleft : (if ∀ x, t x ≤ u x then (1 : ℚ) else 0) =
      ∏ x, ((1 : ℚ) - f x) := by
    split
    · rename_i h
      exact (prod_eq_one fun x _ => by simp [f, h x]).symm
    · rename_i h
      push Not at h
      obtain ⟨x, hx⟩ := h
      exact (prod_eq_zero (mem_univ x) (by simp [f, hx])).symm
  rw [hleft, Finset.prod_sub (fun _ => (1 : ℚ)) f]
  simp only [prod_const_one, mul_one, hprod]

/-- Full multivariate CDF, including simultaneous restrictions on the induced permutation. -/
theorem joint_cdf (B : Finset (Perm S)) (u : S → ℕ) :
    (𝔼 p : Perm α, if p.firstReturnPerm S ∈ B ∧ (∀ x, p.firstReturnTime S x ≤ u x)
      then (1 : ℚ) else 0) =
    ∑ T ∈ (univ : Finset S).powerset, (-1 : ℚ) ^ T.card *
      (((B.card * (Fintype.card α - ∑ x ∈ T, u x).choose S.card *
        Nat.factorial (Fintype.card α - S.card) : ℕ) : ℚ) /
        Nat.factorial (Fintype.card α)) := by
  have point (p : Perm α) :
      (if p.firstReturnPerm S ∈ B ∧ (∀ x, p.firstReturnTime S x ≤ u x)
        then (1 : ℚ) else 0) =
      ∑ T ∈ (univ : Finset S).powerset, (-1 : ℚ) ^ T.card *
        (if p.firstReturnPerm S ∈ B ∧
          (∀ x, (if x ∈ T then u x else 0) < p.firstReturnTime S x) then 1 else 0) := by
    by_cases h : p.firstReturnPerm S ∈ B
    · simp only [h, true_and]
      exact box_identity S _ _ (p.firstReturnTime_pos S)
    · simp [h]
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [point]
  rw [sum_comm, sum_div]
  apply sum_congr rfl
  intro T _
  rw [← mul_sum, mul_div_assoc]
  have h := joint_tail S B (fun x => if x ∈ T then u x else 0)
  have he : (∑ x, if x ∈ T then u x else 0) = ∑ x ∈ T, u x := by
    have hf : (univ : Finset S).filter (fun x => x ∈ T) = T := by
      ext x
      rw [mem_filter, and_iff_right (mem_univ x)]
    rw [← sum_filter, hf]
  rw [Fintype.expect_eq_sum_div_card, he] at h
  rw [h]

theorem longest_return_cdf (k : ℕ) :
    (𝔼 p : Perm α, if univ.sup (p.firstReturnTime S) ≤ k then (1 : ℚ) else 0) =
    ∑ T ∈ (univ : Finset S).powerset, (-1 : ℚ) ^ T.card *
      (((Nat.factorial S.card * (Fintype.card α - T.card * k).choose S.card *
        Nat.factorial (Fintype.card α - S.card) : ℕ) : ℚ) /
        Nat.factorial (Fintype.card α)) := by
  simpa only [Finset.sup_le_iff, mem_univ, forall_true_left, true_and, card_univ,
    Fintype.card_perm, Fintype.card_coe, sum_const, smul_eq_mul] using
    joint_cdf S univ (fun _ => k)


private theorem normalize_lifts (b c m N : ℕ) (h : m ≤ N) :
    ((b * c * Nat.factorial (N - m) : ℕ) : ℚ) / Nat.factorial N =
      (b : ℚ) / Nat.factorial m * ((c : ℚ) / N.choose m) := by
  have hr : (Nat.factorial (N - m) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hm : (Nat.factorial m : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hc : (N.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [← Nat.choose_mul_factorial_mul_factorial h]
  simp only [Nat.cast_mul]
  field_simp

/-- The induced permutation event contributes its uniform mass independently
of every thresholded binomial statistic of the labelled times. -/
theorem mixed_factorization (B : Finset (Perm S)) (a k : S → ℕ) :
    (𝔼 p : Perm α, (if p.firstReturnPerm S ∈ B then
      ((∏ x, excessScore (p.firstReturnTime S x) (a x) (k x) : ℕ) : ℚ) else 0)) =
    (B.card : ℚ) / Nat.factorial S.card *
      (((Fintype.card α - ∑ x, a x).choose (S.card + ∑ x, k x) : ℚ) /
        (Fintype.card α).choose S.card) := by
  rw [mixed_expect, normalize_lifts _ _ _ _ (card_le_univ S)]

/-- The longest-return CDF requires only one term per subset size. -/
theorem longest_return_short (k : ℕ) :
    (𝔼 p : Perm α, if univ.sup (p.firstReturnTime S) ≤ k then (1 : ℚ) else 0) =
      ∑ j ∈ range (S.card + 1), (S.card.choose j : ℚ) * ((-1 : ℚ) ^ j *
        (((Fintype.card α - j * k).choose S.card : ℚ) / (Fintype.card α).choose S.card)) := by
  have hm : (Nat.factorial S.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [longest_return_cdf, sum_powerset, card_univ, Fintype.card_coe]
  apply sum_congr rfl
  intro j _
  rw [show S.card.choose j = ((univ : Finset S).powersetCard j).card by simp only [card_powersetCard, card_univ, Fintype.card_coe]]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro T hT
  rw [(mem_powersetCard.mp hT).2, normalize_lifts _ _ _ _ (card_le_univ S), div_self hm, one_mul]

/-- Square-free mixed moments for the numbers of skipped points. -/
theorem skipped_product (T : Finset S) :
    (𝔼 p : Perm α, ∏ x ∈ T, ((p.firstReturnTime S x - 1 : ℕ) : ℚ)) =
      ((Fintype.card α).choose (S.card + T.card) : ℚ) / (Fintype.card α).choose S.card := by
  have hm : (Nat.factorial S.card : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h := mixed_factorization S univ (fun _ => 0) (fun x => if x ∈ T then 1 else 0)
  have ht : (∑ x : S, if x ∈ T then 1 else 0 : ℕ) = T.card := by
    have hf : (univ : Finset S).filter (fun x => x ∈ T) = T := by
      ext x
      rw [mem_filter, and_iff_right (mem_univ x)]
    rw [← sum_filter, hf]
    simp only [sum_const, smul_eq_mul, mul_one]
  simp only [mem_univ, ite_true, card_univ, Fintype.card_perm, Fintype.card_coe,
    div_self hm, one_mul, sum_const_zero, Nat.sub_zero, ht] at h
  rw [← h]
  apply Finset.expect_congr rfl
  intro p _
  rw [Nat.cast_prod]
  refine (prod_congr rfl ?_).trans (prod_subset (subset_univ T) ?_)
  · intro x hx
    simp [excessScore, hx, p.firstReturnTime_pos S x]
  · intro x _ hx
    simp [excessScore, hx, p.firstReturnTime_pos S x]

private theorem adjacent_ratio (N m : ℕ) (h : m ≤ N) :
    (N.choose (m + 1) : ℚ) / N.choose m = ((N : ℚ) - m) / (m + 1 : ℚ) := by
  have hc : (N.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  have he := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq N m)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] at he
  apply (div_eq_div_iff hc (by positivity : (m : ℚ) + 1 ≠ 0)).mpr
  rw [he, mul_comm]

theorem skipped_mean (x : S) :
    (𝔼 p : Perm α, ((p.firstReturnTime S x - 1 : ℕ) : ℚ)) =
      ((Fintype.card α : ℚ) - S.card) / (S.card + 1 : ℚ) := by
  simpa only [prod_singleton, card_singleton, adjacent_ratio _ _ (card_le_univ S)] using
    skipped_product S {x}

/-- Distinct labelled delays have strictly negative covariance unless all
points are retained. Subtracting one from each time preserves covariance. -/
theorem skipped_covariance (x y : S) (hne : x ≠ y) :
    (𝔼 p : Perm α, ((p.firstReturnTime S x - 1 : ℕ) : ℚ) *
      ((p.firstReturnTime S y - 1 : ℕ) : ℚ)) -
    (𝔼 p : Perm α, ((p.firstReturnTime S x - 1 : ℕ) : ℚ)) *
      (𝔼 p : Perm α, ((p.firstReturnTime S y - 1 : ℕ) : ℚ)) =
    -(((Fintype.card α : ℚ) - S.card) * (Fintype.card α + 1 : ℚ)) /
      ((S.card + 1 : ℚ)^2 * (S.card + 2 : ℚ)) := by
  have hh := skipped_product S {x,y}
  simp only [prod_insert (show x ∉ ({y} : Finset S) by simp [hne]), prod_singleton,
    card_insert_of_notMem (show x ∉ ({y} : Finset S) by simp [hne]), card_singleton] at hh
  rw [hh, skipped_mean, skipped_mean]
  have h := card_le_univ S
  rcases h.eq_or_lt with h | h
  · rw [h, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hc : ((Fintype.card α).choose (S.card + 1) : ℚ) ≠ 0 :=
    by exact_mod_cast (Nat.choose_pos h).ne'
  have he := adjacent_ratio (Fintype.card α) (S.card + 1) h
  have hm := adjacent_ratio (Fintype.card α) S.card h.le
  have hp := congrArg (fun z : ℚ => z * (((Fintype.card α).choose (S.card + 1) : ℚ) /
    (Fintype.card α).choose S.card)) he
  rw [div_mul_div_cancel₀ hc, hm, Nat.cast_add, Nat.cast_one] at hp
  rw [← Nat.add_assoc, hp]
  field_simp
  ring

#print axioms tail_card
#print axioms mixed_sum
#print axioms mixed_expect
#print axioms joint_tail
#print axioms joint_cdf
#print axioms longest_return_cdf
#print axioms mixed_factorization
#print axioms longest_return_short
#print axioms skipped_product
#print axioms skipped_mean
#print axioms skipped_covariance
end Equiv.Perm

namespace Equiv.Perm
noncomputable section
open scoped Classical
variable {X : Type*} [Fintype X]

def Transport (p q : X → ℝ) (w : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ w x y) ∧ (∀ x, ∑ y, w x y = p x) ∧ (∀ y, ∑ x, w x y = q y)

private def inside (D : Finset X) (w : X → X → ℝ) := ∑ x ∈ D, ∑ y ∈ D, w x y

private theorem opt_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X)) :
    ∃ w, Transport p q w ∧ ∀ z, Transport p q z →
      (∑ D ∈ H, inside D z) ≤ ∑ D ∈ H, inside D w := by
  let K := {w | Transport p q w}
  have cl : IsClosed K := by
    unfold K Transport
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)) ?_
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const)
  have cp : IsCompact K := by
    apply (isCompact_Icc (a := (0 : X → X → ℝ)) (b := fun x _ => p x)).of_isClosed_subset cl
    intro w hw
    refine ⟨hw.1, fun x y => ?_⟩
    change w x y ≤ p x
    rw [← hw.2.1 x]
    exact single_le_sum (fun y _ => hw.1 x y) (mem_univ y)
  have ne : K.Nonempty := by
    refine ⟨fun x y => p x * q y, fun x y => mul_nonneg (hp x) (hq y), ?_, ?_⟩
    · intro x; rw [← mul_sum, hQ, mul_one]
    · intro y; rw [← sum_mul, hP, one_mul]
  have co : Continuous (fun w => ∑ D ∈ H, inside D w) := by unfold inside; fun_prop
  obtain ⟨w, hw, hm⟩ := cp.exists_isMaxOn ne co.continuousOn
  exact ⟨w, hw, fun _ hz => hm hz⟩

private def atom (x y : X) (r : ℝ) (i j : X) :=
  if i = x then if j = y then r else 0 else 0

omit [Fintype X] in
private theorem atom_sum (x y : X) (r : ℝ) (D : Finset X) :
    inside D (atom x y r) = if x ∈ D ∧ y ∈ D then r else 0 := by
  unfold inside atom
  by_cases h : x ∈ D
  · rw [sum_eq_single_of_mem x h]
    · simp [h]
    · intro i _ hi; simp [hi]
  · rw [sum_eq_zero (fun i hi => by
      have e : i ≠ x := fun e => h (e ▸ hi)
      simp [e])]
    simp [h]

private theorem no_exchange (p q : X → ℝ) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D)
    (w : X → X → ℝ) (hw : Transport p q w)
    (opt : ∀ z, Transport p q z → (∑ D ∈ H, inside D z) ≤ ∑ D ∈ H, inside D w)
    (C : Finset X) (hC : C ∈ H) (x y u v : X)
    (hx : x ∈ C) (hy : y ∉ C) (hu : u ∉ C) (hv : v ∈ C)
    (hxy : 0 < w x y) (huv : 0 < w u v) : False := by
  let r := min (w x y) (w u v)
  have hr : 0 < r := lt_min hxy huv
  have hxu : x ≠ u := fun e => hu (e ▸ hx)
  let z := fun i j => w i j - atom x y r i j - atom u v r i j +
    atom x v r i j + atom u y r i j
  have hz : Transport p q z := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have ha (a b : X) : 0 ≤ atom a b r i j := by
        unfold atom; split_ifs <;> first | exact hr.le | exact le_rfl
      apply add_nonneg _ (ha _ _)
      apply add_nonneg _ (ha _ _)
      by_cases h : i = x
      · subst i
        by_cases e : j = y
        · subst j; simp [atom, hxu, r]
        · simpa [atom, hxu, e] using hw.1 x j
      · by_cases a : i = u
        · subst i
          by_cases e : j = v
          · subst j; simp [atom, h, r]
          · simpa [atom, h, e] using hw.1 u j
        · simpa [atom, h, a] using hw.1 i j
    · intro i
      simp only [z, sum_add_distrib, sum_sub_distrib, hw.2.1]
      have ha (a b : X) : ∑ j, atom a b r i j = if i = a then r else 0 := by
        by_cases h : i = a <;> simp [atom, h]
      simp only [ha]
      ring
    · intro j
      simp only [z, sum_add_distrib, sum_sub_distrib, hw.2.2]
      have ha (a b : X) : ∑ i, atom a b r i j = if j = b then r else 0 := by simp [atom]
      simp only [ha]
      ring
  have gain (D : Finset X) : inside D z = inside D w -
      (if x ∈ D ∧ y ∈ D then r else 0) - (if u ∈ D ∧ v ∈ D then r else 0) +
      (if x ∈ D ∧ v ∈ D then r else 0) + (if u ∈ D ∧ y ∈ D then r else 0) := by
    simp only [← atom_sum, inside, z, sum_add_distrib, sum_sub_distrib]
  apply (not_lt_of_ge (opt z hz))
  refine sum_lt_sum ?_ ⟨C, hC, ?_⟩
  · intro D hD
    rw [gain]
    rcases lam C hC D hD with h | h | h
    · simp only [h hx, h hv, true_and, and_true]
      by_cases a : u ∈ D <;> by_cases b : y ∈ D <;> simp [a, b]
      linarith
    · have hy' : y ∉ D := fun e => hy (h e)
      have hu' : u ∉ D := fun e => hu (h e)
      simp [hy', hu']
      split <;> linarith
    · have hx' := Finset.disjoint_left.mp h hx
      have hv' := Finset.disjoint_left.mp h hv
      simp [hx', hv']
      split <;> linarith
  · rw [gain]
    simp [hx, hy, hu, hv, hr]


/-- A common coupling saturates the sharp overlap bound on every laminar cell. -/
theorem laminar_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D) :
    ∃ w, Transport p q w ∧ ∀ C ∈ H, (∑ x ∈ C, ∑ y ∈ C, w x y) =
      min (∑ x ∈ C, p x) (∑ y ∈ C, q y) := by
  obtain ⟨w, hw, opt⟩ := opt_transport p q hp hq hP hQ H
  refine ⟨w, hw, fun C hC => ?_⟩
  have leP : inside C w ≤ ∑ x ∈ C, p x := by
    apply sum_le_sum
    intro x _
    rw [← hw.2.1 x]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hw.1 x y)
  have leQ : inside C w ≤ ∑ y ∈ C, q y := by
    unfold inside
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    rw [← hw.2.2 y]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hw.1 x y)
  change inside C w = _
  apply le_antisymm (le_min leP leQ)
  by_contra! hl
  have out : ∃ x ∈ C, ∃ y ∉ C, 0 < w x y := by
    by_contra! h
    apply (not_le_of_gt (lt_min_iff.mp hl).1)
    apply sum_le_sum
    intro x hx
    rw [← hw.2.1 x]
    exact le_of_eq (sum_subset (subset_univ C)
      (fun y _ hy => le_antisymm (h x hx y hy) (hw.1 x y))).symm
  obtain ⟨x,hx,y,hy,hxy⟩ := out
  apply (not_le_of_gt (lt_min_iff.mp hl).2)
  unfold inside
  conv => rhs; rw [sum_comm]
  apply sum_le_sum
  intro v hv
  rw [← hw.2.2 v]
  refine le_of_eq (sum_subset (subset_univ C) ?_).symm
  intro u _ hu
  exact le_antisymm (le_of_not_gt (no_exchange p q H lam w hw opt C hC x y u v hx hy hu hv hxy))
    (hw.1 u v)


variable {I Y : Type*} [Fintype Y]

def Channel (K : X → Y → ℝ) := (∀ x y, 0 ≤ K x y) ∧ ∀ x, ∑ y, K x y = 1

def reported (K : X → Y → ℝ) (d : X → ℝ) (y : Y) := ∑ x, d x * K x y

def variation {Z : Type*} [Fintype Z] (d : Z → ℝ) := (∑ x, |d x|) / 2

def cancelMass (K : X → Y → ℝ) (d : X → ℝ) (y : Y) :=
  min (∑ x, max (d x) 0 * K x y) (∑ x, max (-d x) 0 * K x y)

/-- Exact loss of half the L1 norm under a stochastic report. -/
theorem variation_report (K : X → Y → ℝ) (hK : Channel K) (d : X → ℝ) :
    variation (reported K d) = variation d - ∑ y, cancelMass K d y := by
  have hy (y : Y) : |reported K d y| =
      (∑ x, |d x| * K x y) - 2 * cancelMass K d y := by
    let a := ∑ x, max (d x) 0 * K x y
    let b := ∑ x, max (-d x) 0 * K x y
    have plus : (∑ x, |d x| * K x y) = a + b := by
      unfold a b
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      rw [← add_mul]
      rcases le_total 0 (d x) with h|h
      · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
      · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    have sub : reported K d y = a - b := by
      unfold reported a b
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [← sub_mul]
      rcases le_total 0 (d x) with h|h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    rw [plus, sub]
    change |a - b| = a + b - 2 * min a b
    rcases le_total a b with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  unfold variation
  simp_rw [hy]
  rw [sum_sub_distrib, ← mul_sum, sum_comm]
  simp_rw [← mul_sum, hK.2, mul_one]
  ring

def conflict (d : I → X → ℝ) : SimpleGraph X where
  Adj x z := ∃ i, d i x * d i z < 0
  symm := ⟨by rintro x z ⟨i, hi⟩; exact ⟨i, by rwa [mul_comm]⟩⟩
  loopless := ⟨by rintro x ⟨i, hi⟩; exact (mul_self_nonneg _).not_gt hi⟩

private theorem cancels_iff (K : X → Y → ℝ) (hK : Channel K) (d : X → ℝ) (y : Y) :
    0 < cancelMass K d y ↔ ∃ x z, 0 < K x y ∧ 0 < K z y ∧ d x * d z < 0 := by
  have pos (v : X → ℝ) : 0 < (∑ x, max (v x) 0 * K x y) ↔
      ∃ x, 0 < K x y ∧ 0 < v x := by
    constructor
    · intro h
      by_contra! hn
      apply h.not_ge
      apply sum_nonpos
      intro x _
      rcases (hK.1 x y).eq_or_lt with e|e
      · rw [← e, mul_zero]
      · rw [max_eq_right (hn x e), zero_mul]
    · rintro ⟨x, hx, hv⟩
      exact lt_of_lt_of_le (mul_pos (lt_max_of_lt_left hv) hx)
        (single_le_sum (f := fun z => max (v z) 0 * K z y)
          (fun z _ => mul_nonneg (le_max_right _ _) (hK.1 z y)) (mem_univ x))
  unfold cancelMass
  rw [lt_min_iff, pos d, pos (fun x => -d x)]
  constructor
  · rintro ⟨⟨x,hx,h⟩, z,hz,h'⟩
    exact ⟨x,z,hx,hz,mul_neg_of_pos_of_neg h (neg_pos.mp h')⟩
  · rintro ⟨x,z,hx,hz,h⟩
    rcases mul_neg_iff.mp h with h|h
    · exact ⟨⟨x,hx,h.1⟩, z,hz,neg_pos.mpr h.2⟩
    · exact ⟨⟨z,hz,h.2⟩, x,hx,neg_pos.mpr h.1⟩

/-- Every nonempty support column must be an independent set. -/
theorem lossless_iff (K : X → Y → ℝ) (hK : Channel K) (d : I → X → ℝ) :
    (∀ i, variation (reported K (d i)) = variation (d i)) ↔
      ∀ x z, (conflict d).Adj x z → ∀ y, 0 < K x y → 0 < K z y → False := by
  have hn (i : I) (y : Y) : 0 ≤ cancelMass K (d i) y :=
    le_min (sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) (hK.1 x y))
      (sum_nonneg fun x _ => mul_nonneg (le_max_right _ _) (hK.1 x y))
  constructor
  · rintro h x z ⟨i,hi⟩ y hx hz
    have hp := (cancels_iff K hK (d i) y).mpr ⟨x,z,hx,hz,hi⟩
    have hs := single_le_sum (f := cancelMass K (d i)) (fun a _ => hn i a) (mem_univ y)
    linarith [h i, variation_report K hK (d i)]
  · intro h i
    rw [variation_report K hK, sub_eq_self]
    apply sum_eq_zero
    intro y _
    apply le_antisymm _ (hn i y)
    by_contra! hp
    obtain ⟨x,z,hx,hz,hi⟩ := (cancels_iff K hK (d i) y).mp hp
    exact h x z ⟨i,hi⟩ y hx hz

/-- Minimum alphabet for any family of signed decision problems, including
all pairwise TV contrasts. Randomized channels have the same threshold. -/
theorem lossless_alphabet (d : I → X → ℝ) (n : ℕ) :
    (∃ K : X → Fin n → ℝ, Channel K ∧
      ∀ i, variation (reported K (d i)) = variation (d i)) ↔
      (conflict d).chromaticNumber ≤ n := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  constructor
  · rintro ⟨K,hK,h⟩
    have hp (x : X) : ∃ y, 0 < K x y := by
      by_contra! hn
      have hs := sum_nonpos (s := univ) (fun y _ => hn y)
      rw [hK.2 x] at hs
      exact one_pos.not_ge hs
    choose c hc using hp
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro x z hx he
    exact (lossless_iff K hK d).mp h x z hx (c z) (he ▸ hc x) (hc z)
  · rintro ⟨c⟩
    let K := fun x y => if c x = y then (1 : ℝ) else 0
    have hK : Channel K := by
      refine ⟨fun x y => by unfold K; split <;> simp, fun x => ?_⟩
      simp [K]
    refine ⟨K,hK,(lossless_iff K hK d).mpr ?_⟩
    intro x z hx y h1 h2
    have hcx : c x = y := by by_contra e; simp [K, e] at h1
    have hcz : c z = y := by by_contra e; simp [K, e] at h2
    exact c.valid hx (hcx.trans hcz.symm)


/-- With positive combined mass w and posterior r, the Bayes contrast for
threshold t is w * (r - t). Null states may be discarded first. -/
theorem posterior_alphabet (w r : X → ℝ) (hw : ∀ x, 0 < w x)
    (hr : ∀ x, r x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (∃ K : X → Fin n → ℝ, Channel K ∧
      ∀ t : Set.Icc (0 : ℝ) 1, variation (reported K (fun x => w x * (r x - t.val))) =
        variation (fun x => w x * (r x - t.val))) ↔ (univ.image r).card ≤ n := by
  let d := fun (t : Set.Icc (0 : ℝ) 1) (x : X) => w x * (r x - t.val)
  have edge (x y : X) (h : r x < r y) : (conflict d).Adj x y := by
    let t : Set.Icc (0 : ℝ) 1 :=
      ⟨(r x + r y) / 2, by constructor <;> linarith [(hr x).1, (hr y).2]⟩
    refine ⟨t, mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hw x) ?_) (mul_pos (hw y) ?_)⟩
    · change r x - (r x + r y) / 2 < 0; linarith
    · change 0 < r y - (r x + r y) / 2; linarith
  let T := univ.image r
  rw [lossless_alphabet d n, SimpleGraph.chromaticNumber_le_iff_colorable]
  constructor
  · rintro ⟨c⟩
    have rep (z : T) : ∃ x, r x = z.val := by
      obtain ⟨x,_,hx⟩ := mem_image.mp z.property
      exact ⟨x,hx⟩
    choose f hf using rep
    have inj : Function.Injective (fun z : T => c (f z)) := by
      intro a b e
      apply Subtype.ext
      rw [← hf a, ← hf b]
      rcases lt_trichotomy (r (f a)) (r (f b)) with h|h|h
      · exact (c.valid (edge _ _ h) e).elim
      · exact h
      · exact (c.valid (edge _ _ h) e.symm).elim
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ inj
  · intro hn
    have hc : Fintype.card T ≤ Fintype.card (Fin n) := by
      rw [Fintype.card_coe, Fintype.card_fin]; exact hn
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
    let c := fun x => e (⟨r x, mem_image_of_mem r (mem_univ x)⟩ : T)
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    rintro x y ⟨t,ht⟩ he
    have h : r x = r y := congrArg Subtype.val (e.injective he)
    unfold d at ht
    rw [h, mul_mul_mul_comm] at ht
    exact (mul_nonneg (mul_pos (hw x) (hw y)).le (mul_self_nonneg _)).not_gt ht

/-- A pair controls the coarsened coefficient iff its original variation
minus its own cancellation dominates every adjusted pair. -/
theorem contraction_witness {J : Type*} [Fintype J] [Nonempty J]
    (K : X → Y → ℝ) (hK : Channel K) (P : J → X → ℝ) :
    ∃ a b : J, (∀ i j, variation (reported K (P i - P j)) ≤
      variation (reported K (P a - P b))) ∧
      ∀ i j, variation (reported K (P i - P j)) = variation (reported K (P a - P b)) ↔
        variation (P i - P j) - ∑ y, cancelMass K (P i - P j) y =
          variation (P a - P b) - ∑ y, cancelMass K (P a - P b) y := by
  obtain ⟨⟨a,b⟩,_,h⟩ := exists_max_image (univ : Finset (J × J))
    (fun z => variation (reported K (P z.1 - P z.2))) univ_nonempty
  refine ⟨a,b,fun i j => h (i,j) (mem_univ _), fun i j => ?_⟩
  rw [variation_report K hK, variation_report K hK]



def iidMass (p : X → ℝ) (n : ℕ) (v : Fin n → X) := ∏ i, p (v i)

private theorem iid_sum (p : X → ℝ) (n : ℕ) :
    ∑ v, iidMass p n v = (∑ x, p x)^n := by
  simpa only [prod_const, card_univ, Fintype.card_fin, iidMass] using
    (Fintype.prod_sum (fun (_ : Fin n) (x : X) => p x)).symm

private theorem overlap_tv (p q : X → ℝ) (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) :
    variation (p - q) = 1 - ∑ x, min (p x) (q x) := by
  have h (x : X) : |(p - q) x| = p x + q x - 2 * min (p x) (q x) := by
    rw [Pi.sub_apply]
    rcases le_total (p x) (q x) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e), min_eq_left e]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e), min_eq_right e]; ring
  unfold variation
  simp_rw [h]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hP, hQ]
  ring

private theorem iid_overlap (p q : X → ℝ) (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (n : ℕ) :
    variation (iidMass p n - iidMass q n) =
      1 - ∑ v, min (iidMass p n v) (iidMass q n v) :=
  overlap_tv _ _ (by rw [iid_sum, hP, one_pow]) (by rw [iid_sum, hQ, one_pow])

omit [Fintype X] in
private theorem word_le (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (n : ℕ) (v : Fin n → X) :
    iidMass (fun x => min (p x) (q x)) n v ≤ min (iidMass p n v) (iidMass q n v) :=
  le_min (prod_le_prod₀ (fun _ _ => le_min (hp _) (hq _)) (fun _ _ => min_le_left _ _))
    (prod_le_prod₀ (fun _ _ => le_min (hp _) (hq _)) (fun _ _ => min_le_right _ _))

theorem repeated_tv (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (n : ℕ) :
    variation (iidMass p n - iidMass q n) ≤ 1 - (1 - variation (p - q))^n := by
  rw [iid_overlap p q hP hQ, overlap_tv p q hP hQ, sub_sub_cancel, ← iid_sum]
  exact sub_le_sub_left (sum_le_sum fun v _ => word_le p q hp hq n v) _

/-- Strictness is exactly a reversal of the likelihood ordering on the
common positive support. One-sided overlap still gives equality. -/
theorem repeated_strict_iff (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (n : ℕ) (hn : 2 ≤ n) :
    variation (iidMass p n - iidMass q n) < 1 - (1 - variation (p - q))^n ↔
      (∃ x, 0 < p x ∧ p x < q x) ∧ (∃ y, 0 < q y ∧ q y < p y) := by
  rw [iid_overlap p q hP hQ, overlap_tv p q hP hQ, sub_sub_cancel, ← iid_sum,
    sub_lt_sub_iff_left]
  let m := fun x => min (p x) (q x)
  constructor
  · intro h
    have hh : ∃ v, iidMass m n v < min (iidMass p n v) (iidMass q n v) := by
      by_contra! he
      exact h.not_ge (sum_le_sum fun v _ => he v)
    obtain ⟨v,hv⟩ := hh
    have hm (i : Fin n) : 0 < m (v i) := by
      by_contra! he
      have hz := le_antisymm he (le_min (hp (v i)) (hq (v i)))
      rcases le_total (p (v i)) (q (v i)) with h1|h1
      · have h0 : p (v i) = 0 := (min_eq_left h1).symm.trans hz
        have h2 := (lt_min_iff.mp hv).1
        unfold iidMass at h2
        rw [prod_eq_zero (mem_univ i) hz, prod_eq_zero (mem_univ i) h0] at h2
        exact (lt_irrefl _ h2)
      · have h0 : q (v i) = 0 := (min_eq_right h1).symm.trans hz
        have h2 := (lt_min_iff.mp hv).2
        unfold iidMass at h2
        rw [prod_eq_zero (mem_univ i) hz, prod_eq_zero (mem_univ i) h0] at h2
        exact (lt_irrefl _ h2)
    constructor
    · by_contra! he
      apply (lt_min_iff.mp hv).2.not_ge
      exact prod_le_prod₀ (fun i _ => hq _) fun i _ =>
        le_min (he _ (lt_min_iff.mp (hm i)).1) le_rfl
    · by_contra! he
      apply (lt_min_iff.mp hv).1.not_ge
      exact prod_le_prod₀ (fun i _ => hp _) fun i _ =>
        le_min le_rfl (he _ (lt_min_iff.mp (hm i)).2)
  · rintro ⟨⟨x,hx,hxy⟩, y,hy,hyx⟩
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let v := fun a : Fin n => if a = i then x else y
    have vx : v i = x := by simp [v]
    have vy : v j = y := ite_eq_right (show j ≠ i by simp [j,i])
    have hm (a : Fin n) : 0 < m (v a) := by
      unfold m v
      split
      · exact lt_min hx (hx.trans hxy)
      · exact lt_min (hy.trans hyx) hy
    refine sum_lt_sum (fun u _ => word_le p q hp hq n u) ⟨v,mem_univ _,lt_min ?_ ?_⟩
    · refine prod_lt_prod₀ (fun a _ => hm a) (fun a _ => min_le_left _ _) ⟨j,mem_univ _,?_⟩
      rw [vy]
      exact lt_of_le_of_lt (min_le_right _ _) hyx
    · refine prod_lt_prod₀ (fun a _ => hm a) (fun a _ => min_le_right _ _) ⟨i,mem_univ _,?_⟩
      rw [vx]
      exact lt_of_le_of_lt (min_le_left _ _) hxy



/-- Source points are (i,i), targets are (j,!j). Agreement of the first
bit is diagonal mass, agreement of the second is off-diagonal mass. -/
theorem crossing_tradeoff (w : Bool → Bool → ℝ)
    (hw : Transport (fun _ => 1/2) (fun _ => 1/2) w) :
    (∑ i, w i i) + (∑ i, w i (!i)) = 1 := by
  have h := hw.2.1 true
  have g := hw.2.1 false
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at h g ⊢
  linarith

/-- Every point on the tradeoff segment is realized by a coupling. -/
theorem crossing_attain (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ∃ w : Bool → Bool → ℝ, Transport (fun _ => 1/2) (fun _ => 1/2) w ∧
      (∑ i, w i i) = a ∧ (∑ i, w i (!i)) = 1 - a := by
  let w := fun i j : Bool => if i = j then a / 2 else (1-a) / 2
  have hw : Transport (fun _ => 1/2) (fun _ => 1/2) w := by
    refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · unfold w; split <;> linarith
    · cases i <;> simp [w, Fintype.sum_bool] <;> ring
    · cases j <;> simp [w, Fintype.sum_bool] <;> ring
  have h : (∑ i, w i i) = a := by simp [w, Fintype.sum_bool]; ring
  exact ⟨w,hw,h,by linarith [crossing_tradeoff w hw]⟩

/-- A three-letter experiment attains the amplification envelope at every
prescribed one-observation distance, for every number of observations. -/
theorem repeated_sharp (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    ∃ p q : Option Bool → ℝ, (∀ x, 0 ≤ p x) ∧ (∀ x, 0 ≤ q x) ∧
      (∑ x, p x) = 1 ∧ (∑ x, q x) = 1 ∧ variation (p - q) = d ∧
      ∀ n : ℕ, variation (iidMass p n - iidMass q n) = 1 - (1 - d)^n := by
  let p : Option Bool → ℝ := fun x => match x with
    | none => 1 - d
    | some true => d
    | some false => 0
  let q : Option Bool → ℝ := fun x => match x with
    | none => 1 - d
    | some true => 0
    | some false => d
  have hp (x) : 0 ≤ p x := by rcases x with _ | (_|_) <;> simp [p, hd, hd']
  have hq (x) : 0 ≤ q x := by rcases x with _ | (_|_) <;> simp [q, hd, hd']
  have hP : ∑ x, p x = 1 := by simp [Fintype.sum_option, Fintype.sum_bool, p]
  have hQ : ∑ x, q x = 1 := by simp [Fintype.sum_option, Fintype.sum_bool, q]
  have hv : variation (p - q) = d := by
    rw [overlap_tv p q hP hQ]
    simp [Fintype.sum_option, Fintype.sum_bool, p, q, min_eq_left hd, min_eq_right hd]
  refine ⟨p,q,hp,hq,hP,hQ,hv,fun n => ?_⟩
  rw [← hv]
  apply le_antisymm (repeated_tv p q hp hq hP hQ n)
  by_cases hn : 2 ≤ n
  · by_contra! he
    obtain ⟨⟨x,hx,h⟩,_⟩ := (repeated_strict_iff p q hp hq hP hQ n hn).mp he
    rcases x with _ | (_|_) <;> simp [p,q] at hx h <;> linarith
  · have hn' : n = 0 ∨ n = 1 := by omega
    rcases hn' with rfl|rfl
    · rw [iid_overlap p q hP hQ]
      simp [iidMass]
    · rw [iid_overlap p q hP hQ, overlap_tv p q hP hQ]
      have he (v : Fin 1 → Option Bool) :
          min (iidMass p 1 v) (iidMass q 1 v) = iidMass (fun x => min (p x) (q x)) 1 v := by
        simp [iidMass]
      simp_rw [he]
      rw [iid_sum]
      simp

#print axioms laminar_transport
#print axioms variation_report
#print axioms lossless_iff
#print axioms lossless_alphabet
#print axioms posterior_alphabet
#print axioms contraction_witness
#print axioms repeated_tv
#print axioms repeated_strict_iff
#print axioms crossing_tradeoff
#print axioms crossing_attain
#print axioms repeated_sharp
end
end Equiv.Perm
