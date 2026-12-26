/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Conditional products of probability mass functions

Two probability mass functions with the same pushforward to a common space
admit a coupling supported on pairs with equal images. The conditional product
constructs this coupling, with zero mass on null fibers.
-/

public section

open scoped ENNReal
open CompleteLattice

namespace PMF

noncomputable section

variable {α β γ : Type*}

/-- Pushforwards are equal when their maps agree on the support. -/
theorem map_eq_of_eq_on_support (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  classical
  ext b
  rw [map_apply, map_apply]
  apply tsum_congr
  intro a
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((p.mem_support_iff a).2 ha)]

/-- An atom is bounded by the mass of its image. -/
theorem le_map_apply (p : PMF α) (f : α → β) (a : α) : p a ≤ (p.map f) (f a) := by
  classical
  rw [map_apply]
  simpa using le_tsum (fun b ↦ if f a = f b then p b else 0) a

open Classical in
private def condProdWeight (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (ab : α × β) : ℝ≥0∞ :=
  if f ab.1 = g ab.2 then p ab.1 * q ab.2 / (p.map f) (f ab.1) else 0

private theorem condProdWeight_tsum_right (p : PMF α) (q : PMF β) (f : α → γ)
    (g : β → γ) (h : p.map f = q.map g) (a : α) :
    ∑' b, condProdWeight p q f g (a, b) = p a := by
  classical
  calc
    _ = ∑' b, p a * (if f a = g b then q b else 0) / (p.map f) (f a) := by
      apply tsum_congr
      intro b
      by_cases hb : f a = g b <;> simp [condProdWeight, hb]
    _ = p a * (∑' b, if f a = g b then q b else 0) / (p.map f) (f a) := by
      simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = p a * (q.map g) (f a) / (p.map f) (f a) := by rw [map_apply g q]
    _ = p a := by
      rw [← h]
      apply ENNReal.mul_div_cancel_right'
      · intro hz
        exact le_antisymm ((le_map_apply p f a).trans hz.le) bot_le
      · intro hz
        exact False.elim ((p.map f).apply_ne_top (f a) hz)

private theorem condProdWeight_swap (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) (b : β) :
    condProdWeight p q f g (a, b) = condProdWeight q p g f (b, a) := by
  classical
  by_cases he : f a = g b
  · simp [condProdWeight, he, ← h, mul_comm]
  · simp [condProdWeight, he, Ne.symm he]

private theorem condProdWeight_tsum_left (p : PMF α) (q : PMF β) (f : α → γ)
    (g : β → γ) (h : p.map f = q.map g) (b : β) :
    ∑' a, condProdWeight p q f g (a, b) = q b := by
  simp_rw [condProdWeight_swap p q f g h]
  exact condProdWeight_tsum_right q p g f h.symm b

/-- The conditional product of PMFs with equal pushforwards. The resulting joint probability
has the prescribed marginals and is supported on pairs with equal images. -/
def conditionalProduct (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : PMF (α × β) :=
  ⟨condProdWeight p q f g, summable.hasSum_iff.2 (by
    rw [tsum_prod (f := fun a b ↦ condProdWeight p q f g (a, b))]
    simp_rw [condProdWeight_tsum_right p q f g h]
    exact p.tsum_coe)⟩

open Classical in
/-- The conditional product weights on matching pairs are the product of the original
weights divided by their common pushforward mass. -/
theorem conditionalProduct_apply (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) (a : α) (b : β) :
    conditionalProduct p q f g h (a, b) =
      if f a = g b then p a * q b / (p.map f) (f a) else 0 := by
  unfold conditionalProduct condProdWeight
  rfl

@[simp]
theorem map_fst_conditionalProduct (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : (conditionalProduct p q f g h).map Prod.fst = p := by
  classical
  ext a
  calc
    _ = ∑' x : α, ∑' y : β, if a = x then condProdWeight p q f g (x, y) else 0 := by
      rw [map_apply, tsum_prod (f := fun x y ↦ if a = x then
        conditionalProduct p q f g h (x, y) else 0)]
      rfl
    _ = ∑' x : α, if a = x then ∑' y : β, condProdWeight p q f g (x, y) else 0 := by
      apply tsum_congr
      intro x
      by_cases hx : a = x <;> simp [hx]
    _ = ∑' y : β, condProdWeight p q f g (a, y) := by simp
    _ = p a := condProdWeight_tsum_right p q f g h a

@[simp]
theorem map_snd_conditionalProduct (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ)
    (h : p.map f = q.map g) : (conditionalProduct p q f g h).map Prod.snd = q := by
  classical
  ext b
  calc
    _ = ∑' x : α, ∑' y : β, if b = y then condProdWeight p q f g (x, y) else 0 := by
      rw [map_apply, tsum_prod (f := fun x y ↦ if b = y then
        conditionalProduct p q f g h (x, y) else 0)]
      rfl
    _ = ∑' y : β, ∑' x : α, if b = y then condProdWeight p q f g (x, y) else 0 := tsum_comm
    _ = ∑' y : β, if b = y then ∑' x : α, condProdWeight p q f g (x, y) else 0 := by
      apply tsum_congr
      intro y
      by_cases hy : b = y <;> simp [hy]
    _ = ∑' x : α, condProdWeight p q f g (x, b) := by simp
    _ = q b := condProdWeight_tsum_left p q f g h b

theorem eq_of_mem_support_conditionalProduct (p : PMF α) (q : PMF β) (f : α → γ)
    (g : β → γ) (h : p.map f = q.map g) {ab : α × β}
    (hab : ab ∈ (conditionalProduct p q f g h).support) : f ab.1 = g ab.2 := by
  classical
  by_contra he
  exact ((conditionalProduct p q f g h).mem_support_iff ab).1 hab (by
    rcases ab with ⟨a, b⟩
    simp [conditionalProduct_apply, he])

/-- Equality of the separator pushforwards is necessary and sufficient for an
agreement-supported coupling with the prescribed marginals. -/
theorem exists_coupling_iff_map_eq (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ) :
    (∃ r : PMF (α × β), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧
      ∀ ab ∈ r.support, f ab.1 = g ab.2) ↔ p.map f = q.map g := by
  constructor
  · rintro ⟨r, hp, hq, hs⟩
    rw [← hp, ← hq, map_comp, map_comp]
    exact map_eq_of_eq_on_support r hs
  · intro h
    exact ⟨conditionalProduct p q f g h, map_fst_conditionalProduct p q f g h,
      map_snd_conditionalProduct p q f g h, fun _ ha ↦
        eq_of_mem_support_conditionalProduct p q f g h ha⟩

end

end PMF
