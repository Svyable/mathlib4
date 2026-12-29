import Mathlib.GroupTheory.Perm.Cycle.Return
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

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
