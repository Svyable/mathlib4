import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Finset

namespace FiniteReporting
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

/-- Compatibility of the two unordered bipartitions defined by the cells. -/
def SplitCompatible (C D : Finset X) : Prop :=
  C ⊆ D ∨ D ⊆ C ∨ Disjoint C D ∨ ∀ x, x ∈ C ∨ x ∈ D

private theorem no_exchange (p q : X → ℝ) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, SplitCompatible C D)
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
    rcases lam C hC D hD with h | h | h | h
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
    · have hy' := (h y).resolve_left hy
      have hu' := (h u).resolve_left hu
      by_cases a : x ∈ D <;> by_cases b : v ∈ D <;> simp [hy', hu', a, b]
      linarith
  · rw [gain]
    simp [hx, hy, hu, hv, hr]


/-- One coupling simultaneously saturates all pairwise compatible splits. -/
theorem compatible_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, SplitCompatible C D) :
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


/-- A common coupling saturates the sharp overlap bound on every laminar cell. -/
theorem laminar_transport (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hP : ∑ x, p x = 1) (hQ : ∑ x, q x = 1) (H : Finset (Finset X))
    (lam : ∀ C ∈ H, ∀ D ∈ H, C ⊆ D ∨ D ⊆ C ∨ _root_.Disjoint C D) :
    ∃ w, Transport p q w ∧ ∀ C ∈ H, (∑ x ∈ C, ∑ y ∈ C, w x y) =
      min (∑ x ∈ C, p x) (∑ y ∈ C, q y) := by
  apply compatible_transport p q hp hq hP hQ H
  intro C hC D hD
  rcases lam C hC D hD with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))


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
    · cases i <;> simp [w] <;> ring
    · cases j <;> simp [w] <;> ring
  have h : (∑ i, w i i) = a := by simp [w]; ring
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
  have hP : ∑ x, p x = 1 := by simp [Fintype.sum_option, p]
  have hQ : ∑ x, q x = 1 := by simp [Fintype.sum_option, q]
  have hv : variation (p - q) = d := by
    rw [overlap_tv p q hP hQ]
    simp [Fintype.sum_option, p, q, min_eq_left hd, min_eq_right hd]
  refine ⟨p,q,hp,hq,hP,hQ,hv,fun n => ?_⟩
  rw [← hv]
  apply le_antisymm (repeated_tv p q hp hq hP hQ n)
  by_cases hn : 2 ≤ n
  · by_contra! he
    obtain ⟨⟨x,hx,h⟩,_⟩ := (repeated_strict_iff p q hp hq hP hQ n hn).mp he
    rcases x with _ | (_|_) <;> simp [p,q] at hx h
    linarith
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


/-- Four states in the regions 11, 10, 01, 00, respectively. -/
def Rectangle (C D : Finset X) (a b c d : X) : Prop :=
  a ∈ C ∧ a ∈ D ∧ b ∈ C ∧ b ∉ D ∧ c ∉ C ∧ c ∈ D ∧ d ∉ C ∧ d ∉ D

omit [Fintype X] in
theorem incompatible_iff_rectangle (C D : Finset X) :
    ¬ SplitCompatible C D ↔ ∃ a b c d, Rectangle C D a b c d := by
  constructor
  · intro h
    unfold SplitCompatible at h
    obtain ⟨h1,h⟩ := not_or.mp h
    obtain ⟨h2,h⟩ := not_or.mp h
    obtain ⟨h3,h4⟩ := not_or.mp h
    obtain ⟨a,ha,ha'⟩ := Finset.not_disjoint_iff.mp h3
    obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp h1
    obtain ⟨c,hc,hc'⟩ := Finset.not_subset.mp h2
    obtain ⟨d,hd⟩ := not_forall.mp h4
    exact ⟨a,b,c,d,ha,ha',hb,hb',hc',hc,(not_or.mp hd).1,(not_or.mp hd).2⟩
  · rintro ⟨a,b,c,d,ha,ha',hb,hb',hc,hc',hd,hd'⟩ (h|h|h|h)
    · exact hb' (h hb)
    · exact hc (h hc')
    · exact Finset.disjoint_left.mp h ha ha'
    · exact (h d).elim hd hd'

/-- The law of a fair choice of the two named states. -/
def twoPoint (a d : X) (x : X) : ℝ :=
  (if x = a then 1/2 else 0) + (if x = d then 1/2 else 0)

private theorem two_law (a d : X) :
    (∀ x, 0 ≤ twoPoint a d x) ∧ ∑ x, twoPoint a d x = 1 := by
  constructor
  · intro x; unfold twoPoint; split_ifs <;> norm_num
  · simp [twoPoint, sum_add_distrib]; norm_num

omit [Fintype X] in
private theorem two_mass (A : Finset X) (a d : X) (ha : a ∈ A) (hd : d ∉ A) :
    ∑ x ∈ A, twoPoint a d x = 1/2 := by
  simp [twoPoint, sum_add_distrib, ha, hd]

private theorem outside_row {a b c d : X} {w : X → X → ℝ}
    (hw : Transport (twoPoint a d) (twoPoint b c) w)
    {i : X} (hi : i ≠ a) (hi' : i ≠ d) (j : X) : w i j = 0 := by
  apply le_antisymm _ (hw.1 i j)
  have he := single_le_sum (fun y _ => hw.1 i y) (mem_univ j)
  simpa [hw.2.1, twoPoint, hi, hi'] using he

private theorem outside_col {a b c d : X} {w : X → X → ℝ}
    (hw : Transport (twoPoint a d) (twoPoint b c) w)
    {j : X} (hj : j ≠ b) (hj' : j ≠ c) (i : X) : w i j = 0 := by
  apply le_antisymm _ (hw.1 i j)
  have he := single_le_sum (fun x _ => hw.1 x j) (mem_univ i)
  simpa [hw.2.2, twoPoint, hj, hj'] using he

private theorem rect_inside {C D : Finset X} {a b c d : X}
    (hr : Rectangle C D a b c d) {w : X → X → ℝ}
    (hw : Transport (twoPoint a d) (twoPoint b c) w) :
    inside C w = w a b ∧ inside D w = w a c := by
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hr
  unfold inside
  constructor
  · rw [sum_eq_single_of_mem a ha]
    · exact sum_eq_single_of_mem b hb fun j hj h => outside_col hw h (fun e => hc (e ▸ hj)) a
    · intro i hi h
      exact sum_eq_zero fun j _ => outside_row hw h (fun e => hd (e ▸ hi)) j
  · rw [sum_eq_single_of_mem a ha']
    · exact sum_eq_single_of_mem c hc' fun j hj h => outside_col hw (fun e => hb' (e ▸ hj)) h a
    · intro i hi h
      exact sum_eq_zero fun j _ => outside_row hw h (fun e => hd' (e ▸ hi)) j

/-- Every coupling of the two diagonal laws has exactly half a unit
of combined internal mass across the conflicting cells. -/
theorem rectangle_tradeoff {C D : Finset X} {a b c d : X}
    (hr : Rectangle C D a b c d) {w : X → X → ℝ}
    (hw : Transport (twoPoint a d) (twoPoint b c) w) :
    (∑ i ∈ C, ∑ j ∈ C, w i j) + (∑ i ∈ D, ∑ j ∈ D, w i j) = 1/2 := by
  obtain ⟨hC,hD⟩ := rect_inside hr hw
  obtain ⟨ha,_,hb,_,hc,_,hd,_⟩ := hr
  have had : a ≠ d := fun e => hd (e ▸ ha)
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  change inside C w + inside D w = _
  rw [hC,hD]
  calc
    _ = ∑ j ∈ ({b,c} : Finset X), w a j := by simp [hbc]
    _ = ∑ j, w a j := sum_subset (subset_univ _) (by
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      exact outside_col hw hj.1 hj.2 a)
    _ = _ := by rw [hw.2.1]; simp [twoPoint,had]



/-- For partitions this is agreement at the sharp overlap bound. Using
the equality itself allows arbitrary systems of cells as well. -/
def Saturates (P : Finset (Finset X)) (p q : X → ℝ) (w : X → X → ℝ) : Prop :=
  (∑ C ∈ P, ∑ i ∈ C, ∑ j ∈ C, w i j) =
    ∑ C ∈ P, min (∑ i ∈ C, p i) (∑ j ∈ C, q j)

def UniversalAgreement (F : Finset (Finset (Finset X))) : Prop :=
  ∀ p q : X → ℝ, (∀ x, 0 ≤ p x) → (∀ x, 0 ≤ q x) →
    (∑ x, p x) = 1 → (∑ x, q x) = 1 →
      ∃ w, Transport p q w ∧ ∀ P ∈ F, Saturates P p q w

theorem saturates_iff {p q : X → ℝ} {w : X → X → ℝ} (hw : Transport p q w)
    (P : Finset (Finset X)) :
    Saturates P p q w ↔ ∀ C ∈ P, (∑ i ∈ C, ∑ j ∈ C, w i j) =
      min (∑ i ∈ C, p i) (∑ j ∈ C, q j) := by
  have h (C : Finset X) : inside C w ≤ min (∑ i ∈ C, p i) (∑ j ∈ C, q j) := by
    unfold inside
    apply le_min
    · apply sum_le_sum
      intro i _
      rw [← hw.2.1 i]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hw.1 i j)
    · rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← hw.2.2 j]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i j)
  constructor
  · intro he C hc
    apply le_antisymm (h C)
    by_contra! hl
    exact (sum_lt_sum (fun D _ => h D) ⟨C,hc,hl⟩).ne he
  · exact fun h' => sum_congr rfl h'

/-- A rectangle already precludes agreement optimality for its two partitions. -/
theorem rectangle_obstruction {P Q : Finset (Finset X)} {C D : Finset X}
    (hC : C ∈ P) (hD : D ∈ Q) {a b c d : X} (hr : Rectangle C D a b c d) :
    ¬ ∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
      Saturates P (twoPoint a d) (twoPoint b c) w ∧
      Saturates Q (twoPoint a d) (twoPoint b c) w := by
  rintro ⟨w,hw,hp,hq⟩
  have h := rectangle_tradeoff hr hw
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hr
  have he : twoPoint b c = twoPoint c b := by
    funext x
    exact add_comm _ _
  rw [(saturates_iff hw P).mp hp C hC, (saturates_iff hw Q).mp hq D hD,
    two_mass C a d ha hd, two_mass D a d ha' hd', two_mass C b c hb hc, he,
    two_mass D c b hc' hb', min_self] at h
  norm_num at h

/-- Universal simultaneous maximality is exactly compatibility of all cell
splits. No assumption of a total refinement order is required. -/
theorem universal_agreement_iff (F : Finset (Finset (Finset X))) :
    UniversalAgreement F ↔
      ∀ P ∈ F, ∀ Q ∈ F, ∀ C ∈ P, ∀ D ∈ Q, SplitCompatible C D := by
  constructor
  · intro h P hP Q hQ C hC D hD
    by_contra hn
    obtain ⟨a,b,c,d,hr⟩ := (incompatible_iff_rectangle C D).mp hn
    obtain ⟨w,hw,hs⟩ := h _ _ (two_law a d).1 (two_law b c).1
      (two_law a d).2 (two_law b c).2
    exact rectangle_obstruction hC hD hr ⟨w,hw,hs P hP,hs Q hQ⟩
  · intro h p q hp hq hP hQ
    let H := F.biUnion id
    have hc : ∀ C ∈ H, ∀ D ∈ H, SplitCompatible C D := by
      intro C hC D hD
      obtain ⟨P,hp',hc⟩ := mem_biUnion.mp hC
      obtain ⟨Q,hq',hd⟩ := mem_biUnion.mp hD
      exact h P hp' Q hq' C hc D hd
    obtain ⟨w,hw,hs⟩ := compatible_transport p q hp hq hP hQ H hc
    exact ⟨w,hw,fun P hP' => (saturates_iff hw P).mpr fun C hC =>
      hs C (mem_biUnion.mpr ⟨P,hP',hC⟩)⟩

/-- Testing only pairs of partitions and pairs of fair two-point laws suffices. -/
theorem fair_pair_test (F : Finset (Finset (Finset X))) :
    UniversalAgreement F ↔ ∀ P ∈ F, ∀ Q ∈ F, ∀ a b c d : X,
      ∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
        Saturates P (twoPoint a d) (twoPoint b c) w ∧
        Saturates Q (twoPoint a d) (twoPoint b c) w := by
  constructor
  · intro h P hP Q hQ a b c d
    obtain ⟨w,hw,hs⟩ := h _ _ (two_law a d).1 (two_law b c).1
      (two_law a d).2 (two_law b c).2
    exact ⟨w,hw,hs P hP,hs Q hQ⟩
  · intro h
    apply (universal_agreement_iff F).mpr
    intro P hP Q hQ C hC D hD
    by_contra hn
    obtain ⟨a,b,c,d,hr⟩ := (incompatible_iff_rectangle C D).mp hn
    exact rectangle_obstruction hC hD hr (h P hP Q hQ a b c d)


/-- Every point of the obstructing segment is realized on the original
space, with zero mass off the four directed pairs. -/
theorem rectangle_attain {C D : Finset X} {a b c d : X}
    (hr : Rectangle C D a b c d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    ∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
      (∑ i ∈ C, ∑ j ∈ C, w i j) = t ∧ (∑ i ∈ D, ∑ j ∈ D, w i j) = 1/2 - t := by
  let w := fun i j => atom a b t i j + atom a c (1/2 - t) i j +
    atom d b (1/2 - t) i j + atom d c t i j
  have hw : Transport (twoPoint a d) (twoPoint b c) w := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have h (x y : X) (s : ℝ) (hs : 0 ≤ s) : 0 ≤ atom x y s i j := by
        unfold atom
        split_ifs <;> first | exact hs | exact le_rfl
      exact add_nonneg (add_nonneg (add_nonneg (h _ _ t ht) (h _ _ _ (sub_nonneg.mpr ht')))
        (h _ _ _ (sub_nonneg.mpr ht'))) (h _ _ t ht)
    · intro i
      have row (x y : X) (s : ℝ) : ∑ j, atom x y s i j = if i = x then s else 0 := by
        by_cases e : i = x <;> simp [atom,e]
      simp only [w, sum_add_distrib, row, twoPoint]
      split_ifs <;> ring
    · intro j
      have col (x y : X) (s : ℝ) : ∑ i, atom x y s i j = if j = y then s else 0 := by
        simp [atom]
      simp only [w, sum_add_distrib, col, twoPoint]
      split_ifs <;> ring
  obtain ⟨hC,hD⟩ := rect_inside hr hw
  obtain ⟨ha,_,hb,_,hc,_,hd,_⟩ := hr
  have had : a ≠ d := fun e => hd (e ▸ ha)
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  exact ⟨w,hw,hC.trans (by simp [w, atom, had, hbc]),
    hD.trans (by simp [w, atom, had, hbc.symm])⟩

omit [Fintype X] in
theorem rectangle_four {C D : Finset X} {a b c d : X}
    (hr : Rectangle C D a b c d) : ({a,b,c,d} : Finset X).card = 4 := by
  obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hr
  have hab : a ≠ b := fun e => hb' (e ▸ ha')
  have hac : a ≠ c := fun e => hc (e ▸ ha)
  have had : a ≠ d := fun e => hd (e ▸ ha)
  have hbc : b ≠ c := fun e => hc (e ▸ hb)
  have hbd : b ≠ d := fun e => hd (e ▸ hb)
  have hcd : c ≠ d := fun e => hd' (e ▸ hc')
  simp [hab,hac,had,hbc,hbd,hcd]

theorem small_universal (F : Finset (Finset (Finset X))) (h : Fintype.card X ≤ 3) :
    UniversalAgreement F := by
  apply (universal_agreement_iff F).mpr
  intro P _ Q _ C _ D _
  by_contra hn
  obtain ⟨a,b,c,d,hr⟩ := (incompatible_iff_rectangle C D).mp hn
  have hl := card_le_univ ({a,b,c,d} : Finset X)
  rw [rectangle_four hr] at hl
  omega


/-- The gap to maximal agreement, measured over the whole partition. -/
def regret (P : Finset (Finset X)) (p q : X → ℝ) (w : X → X → ℝ) : ℝ :=
  ∑ C ∈ P, (min (∑ i ∈ C, p i) (∑ j ∈ C, q j) - inside C w)

/-- A second cell contributes the same deficit if it contains the other
two points of the witness. -/
def multiplicity (P : Finset (Finset X)) (d c : X) : ℝ :=
  if ∃ A ∈ P, d ∈ A ∧ c ∈ A then 2 else 1

private theorem opposite_entries {C D : Finset X} {a b c d : X}
    (hr : Rectangle C D a b c d) {w : X → X → ℝ}
    (hw : Transport (twoPoint a d) (twoPoint b c) w) : w d c = w a b := by
  have h := rectangle_tradeoff hr hw
  obtain ⟨hC,hD⟩ := rect_inside hr hw
  change inside C w + inside D w = _ at h
  rw [hC, hD] at h
  obtain ⟨ha,_,hb,_,hc,_,hd,_⟩ := hr
  have had : a ≠ d := fun e => hd (e ▸ ha)
  have hcb : c ≠ b := fun e => hc (e.symm ▸ hb)
  have col : w a c + w d c = 1/2 := by
    calc
      _ = ∑ i ∈ ({a,d} : Finset X), w i c := by simp [had]
      _ = ∑ i, w i c := sum_subset (subset_univ _) (by
        intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        exact outside_row hw hi.1 hi.2 c)
      _ = _ := by rw [hw.2.2]; simp [twoPoint,hcb]
  linarith

private theorem one_regret {P : Finset (Finset X)} {C D : Finset X}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hC : C ∈ P) {a b c d : X} (hr : Rectangle C D a b c d)
    {w : X → X → ℝ} (hw : Transport (twoPoint a d) (twoPoint b c) w) :
    regret P (twoPoint a d) (twoPoint b c) w = multiplicity P d c * (1/2 - w a b) := by
  have hop := opposite_entries hr hw
  have hin := (rect_inside hr hw).1
  obtain ⟨ha,_,hb,_,hc,_,hd,_⟩ := hr
  let g := fun A : Finset X =>
    min (∑ i ∈ A, twoPoint a d i) (∑ i ∈ A, twoPoint b c i) - inside A w
  have main : g C = 1/2 - w a b := by
    unfold g
    rw [two_mass C a d ha hd, two_mass C b c hb hc, min_self, hin]
  have rest (A : Finset X) (hA : A ∈ P.erase C) :
      g A = if d ∈ A ∧ c ∈ A then 1/2 - w a b else 0 := by
    have dis := hP C hC A (mem_erase.mp hA).2 (mem_erase.mp hA).1.symm
    have na := Finset.disjoint_left.mp dis ha
    have nb := Finset.disjoint_left.mp dis hb
    unfold g inside
    by_cases hd' : d ∈ A
    · by_cases hc' : c ∈ A
      · have hi : (∑ i ∈ A, ∑ j ∈ A, w i j) = w d c := by
          rw [sum_eq_single_of_mem d hd']
          · exact sum_eq_single_of_mem c hc' fun j hj h => outside_col hw (fun e => nb (e ▸ hj)) h d
          · intro i hi h
            exact sum_eq_zero fun j _ => outside_row hw (fun e => na (e ▸ hi)) h j
        rw [hi, hop]
        simp [twoPoint, sum_add_distrib, na, nb, hd', hc']
      · have hi : (∑ i ∈ A, ∑ j ∈ A, w i j) = 0 := by
          exact sum_eq_zero fun i _ => sum_eq_zero fun j hj =>
            outside_col hw (fun e => nb (e ▸ hj)) (fun e => hc' (e ▸ hj)) i
        rw [hi]
        norm_num [twoPoint, sum_add_distrib, na, nb, hd', hc']
    · have hi : (∑ i ∈ A, ∑ j ∈ A, w i j) = 0 :=
        sum_eq_zero fun i h => sum_eq_zero fun j _ =>
          outside_row hw (fun e => na (e ▸ h)) (fun e => hd' (e ▸ h)) j
      rw [hi]
      by_cases hc' : c ∈ A <;> norm_num [twoPoint, sum_add_distrib, na, nb, hd', hc']
  change (∑ A ∈ P, g A) = _
  rw [← sum_erase_add _ _ hC, main]
  unfold multiplicity
  split
  · rename_i h
    obtain ⟨B,hB,db,cb⟩ := h
    have he : B ∈ P.erase C := mem_erase.mpr ⟨fun e => hd (e ▸ db),hB⟩
    rw [sum_eq_single_of_mem B he, rest B he, ite_eq_left ⟨db,cb⟩]
    · ring
    · intro A hA hne
      rw [rest A hA, ite_eq_right]
      exact fun h => Finset.disjoint_left.mp (hP A (mem_erase.mp hA).2 B hB hne) h.1 db
  · rename_i h
    have hz : ∑ A ∈ P.erase C, g A = 0 := by
      apply sum_eq_zero
      intro A hA
      rw [rest A hA, ite_eq_right]
      exact fun ha' => h ⟨A,(mem_erase.mp hA).2,ha'⟩
    rw [hz, zero_add, one_mul]

/-- The exact attainable pair of whole-partition agreement losses. -/
theorem rectangle_regrets {P Q : Finset (Finset X)} {C D : Finset X}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hQ : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B)
    (hC : C ∈ P) (hD : D ∈ Q) {a b c d : X} (hr : Rectangle C D a b c d)
    (u v : ℝ) :
    (∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
      regret P (twoPoint a d) (twoPoint b c) w = u ∧
      regret Q (twoPoint a d) (twoPoint b c) w = v) ↔
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ u = multiplicity P d c * (1/2 - t) ∧
      v = multiplicity Q d b * t := by
  have rev : Rectangle D C a c b d := by
    obtain ⟨ha,ha',hb,hb',hc,hc',hd,hd'⟩ := hr
    exact ⟨ha',ha,hc',hc,hb',hb,hd',hd⟩
  have eq : twoPoint b c = twoPoint c b := by funext x; exact add_comm _ _
  have second (w : X → X → ℝ) (hw : Transport (twoPoint a d) (twoPoint b c) w) :
      regret Q (twoPoint a d) (twoPoint b c) w = multiplicity Q d b * (1/2 - w a c) := by
    rw [eq]
    exact one_regret hQ hD rev (eq ▸ hw)
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    have h := rectangle_tradeoff hr hw
    change inside C w + inside D w = _ at h
    obtain ⟨h1,h2⟩ := rect_inside hr hw
    rw [h1,h2] at h
    refine ⟨w a b,hw.1 _ _,by linarith [hw.1 a c],one_regret hP hC hr hw,?_⟩
    rw [second w hw, show 1/2 - w a c = w a b by linarith]
  · rintro ⟨t,ht,ht',rfl,rfl⟩
    obtain ⟨w,hw,h1,h2⟩ := rectangle_attain hr t ht ht'
    obtain ⟨e1,e2⟩ := rect_inside hr hw
    refine ⟨w,hw,?_,?_⟩
    · rw [one_regret hP hC hr hw, ← e1]; exact congrArg (fun z => multiplicity P d c * (1/2 - z)) h1
    · rw [second w hw, ← e2]
      change inside D w = _ at h2
      rw [h2, sub_sub_cancel]


/-- Sharp common additive tolerance for simultaneously optimizing the two
partitions under the rectangle witness laws. -/
theorem rectangle_minimax {P Q : Finset (Finset X)} {C D : Finset X}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hQ : ∀ A ∈ Q, ∀ B ∈ Q, A ≠ B → Disjoint A B)
    (hC : C ∈ P) (hD : D ∈ Q) {a b c d : X} (hr : Rectangle C D a b c d) (ε : ℝ) :
    (∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
      regret P (twoPoint a d) (twoPoint b c) w ≤ ε ∧
      regret Q (twoPoint a d) (twoPoint b c) w ≤ ε) ↔
    multiplicity P d c * multiplicity Q d b /
      (2 * (multiplicity P d c + multiplicity Q d b)) ≤ ε := by
  have choices (R : Finset (Finset X)) (i j : X) :
      multiplicity R i j = 1 ∨ multiplicity R i j = 2 := by
    unfold multiplicity
    split <;> simp
  constructor
  · rintro ⟨w,hw,hu,hv⟩
    obtain ⟨t,_,_,e,f⟩ := (rectangle_regrets hP hQ hC hD hr _ _).mp ⟨w,hw,rfl,rfl⟩
    rw [e] at hu
    rw [f] at hv
    rcases choices P d c with hp|hp <;> rcases choices Q d b with hq|hq
    all_goals
      rw [hp,hq]
      rw [hp] at hu
      rw [hq] at hv
      linarith
  · intro he
    let u := multiplicity P d c * multiplicity Q d b /
      (2 * (multiplicity P d c + multiplicity Q d b))
    have h : ∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
        regret P (twoPoint a d) (twoPoint b c) w = u ∧
        regret Q (twoPoint a d) (twoPoint b c) w = u := by
      apply (rectangle_regrets hP hQ hC hD hr u u).mpr
      refine ⟨multiplicity P d c / (2 * (multiplicity P d c + multiplicity Q d b)), ?_⟩
      unfold u
      rcases choices P d c with hp|hp <;> rcases choices Q d b with hq|hq
      all_goals
        rw [hp,hq]
        norm_num
    obtain ⟨w,hw,hu,hv⟩ := h
    exact ⟨w,hw,hu.le.trans he,hv.le.trans he⟩

/-- Rigidity: even allowing a different coupling per pair of partitions,
strictly sub-quarter regret on fair inputs forces universal exact agreement. -/
theorem quarter_rigidity (F : Finset (Finset (Finset X)))
    (hd : ∀ P ∈ F, ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) :
    UniversalAgreement F ↔ ∀ P ∈ F, ∀ Q ∈ F, ∀ a b c d : X,
      ∃ w, Transport (twoPoint a d) (twoPoint b c) w ∧
        regret P (twoPoint a d) (twoPoint b c) w < 1/4 ∧
        regret Q (twoPoint a d) (twoPoint b c) w < 1/4 := by
  constructor
  · intro h P hP Q hQ a b c d
    obtain ⟨w,hw,h1,h2⟩ := (fair_pair_test F).mp h P hP Q hQ a b c d
    unfold Saturates at h1 h2
    refine ⟨w,hw,?_,?_⟩
    · unfold regret inside
      rw [sum_sub_distrib, h1, sub_self]
      norm_num
    · unfold regret inside
      rw [sum_sub_distrib, h2, sub_self]
      norm_num
  · intro h
    apply (universal_agreement_iff F).mpr
    intro P hP Q hQ C hC D hD
    by_contra hn
    obtain ⟨a,b,c,d,hr⟩ := (incompatible_iff_rectangle C D).mp hn
    obtain ⟨w,hw,hu,hv⟩ := h P hP Q hQ a b c d
    obtain ⟨t,_,_,e,f⟩ := (rectangle_regrets (hd P hP) (hd Q hQ) hC hD hr _ _).mp
      ⟨w,hw,rfl,rfl⟩
    rw [e] at hu
    rw [f] at hv
    unfold multiplicity at hu hv
    split_ifs at hu hv <;> linarith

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
#print axioms compatible_transport
#print axioms incompatible_iff_rectangle
#print axioms rectangle_tradeoff
#print axioms saturates_iff
#print axioms rectangle_obstruction
#print axioms universal_agreement_iff
#print axioms fair_pair_test
#print axioms rectangle_attain
#print axioms rectangle_four
#print axioms small_universal
#print axioms rectangle_regrets
#print axioms rectangle_minimax
#print axioms quarter_rigidity
end
end FiniteReporting

namespace FiniteReporting
noncomputable section
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

def Law (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def fiber (f : X → Y) (z : Y) := univ.filter fun x => f x = z

def marginal (f : X → Y) (p : X → ℝ) (z : Y) := ∑ x ∈ fiber f z, p x

def attainable (f : X → Y) (p q : X → ℝ) :=
  ∑ z, min (marginal f p z) (marginal f q z)

def agreement (f : X → Y) (w : X → X → ℝ) :=
  ∑ x, ∑ y, if f x = f y then w x y else 0

def gap (f : X → Y) (p q : X → ℝ) (w : X → X → ℝ) :=
  attainable f p q - agreement f w

def Within (F : I → X → Y) (p q : X → ℝ) (ε : ℝ) : Prop :=
  ∃ w, Transport p q w ∧ ∀ i, gap (F i) p q w ≤ ε

def GlobalBound (F : I → X → Y) (ε : ℝ) : Prop :=
  ∀ p q, Law p → Law q → Within F p q ε

private theorem law_marginal (f : X → Y) {p : X → ℝ} (hp : Law p) : Law (marginal f p) := by
  refine ⟨fun z => sum_nonneg fun x _ => hp.1 x, ?_⟩
  unfold marginal fiber
  simp_rw [sum_filter]
  rw [sum_comm]
  simpa using hp.2

private theorem agreement_fibers (f : X → Y) (w : X → X → ℝ) :
    agreement f w = ∑ z, inside (fiber f z) w := by
  unfold agreement inside fiber
  simp_rw [sum_filter]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · simp only [ite_true]
    apply sum_congr rfl
    intro y _
    rw [eq_comm (a := f x) (b := f y)]
  · intro z _ hz
    simp [Ne.symm hz]

private theorem product_transport {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    Transport p q (fun x y => p x * q y) := by
  refine ⟨fun x y => mul_nonneg (hp.1 x) (hq.1 y), ?_, ?_⟩
  · intro x; rw [← mul_sum, hq.2, mul_one]
  · intro y; rw [← sum_mul, hp.2, one_mul]

theorem report_optimum (f : X → Y) {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    (∃ w, Transport p q w ∧ gap f p q w = 0) ∧
    ∀ w, Transport p q w → 0 ≤ gap f p q w ∧ gap f p q w ≤ 1 := by
  constructor
  · have lam : ∀ C ∈ univ.image (fiber f), ∀ D ∈ univ.image (fiber f),
        C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
      intro C hc D hd
      obtain ⟨a,_,rfl⟩ := mem_image.mp hc
      obtain ⟨b,_,rfl⟩ := mem_image.mp hd
      by_cases e : a = b
      · subst b; exact Or.inl (Subset.refl _)
      exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun _ h k =>
        e ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)))
    obtain ⟨w,hw,h⟩ := laminar_transport p q hp.1 hq.1 hp.2 hq.2 _ lam
    refine ⟨w,hw,?_⟩
    rw [gap, agreement_fibers, sub_eq_zero]
    exact sum_congr rfl fun z _ => (h _ (mem_image_of_mem _ (mem_univ z))).symm
  · intro w hw
    have hu : attainable f p q ≤ 1 := by
      calc
        _ ≤ ∑ z, marginal f p z := sum_le_sum fun z _ => min_le_left _ _
        _ = 1 := (law_marginal f hp).2
    rw [gap, agreement_fibers]
    refine ⟨sub_nonneg.mpr (sum_le_sum ?_), (sub_le_self _ ?_).trans hu⟩
    · intro z _
      unfold marginal inside
      apply le_min
      · apply sum_le_sum
        intro i _
        rw [← hw.2.1 i]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hw.1 i j)
      · rw [sum_comm]
        apply sum_le_sum
        intro j _
        rw [← hw.2.2 j]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hw.1 i j)
    · exact sum_nonneg fun _ _ => sum_nonneg fun i _ => sum_nonneg fun j _ => hw.1 i j

omit [Fintype I] in
/-- A single independent coupling controls arbitrarily many reports. -/
theorem alphabet_bound [Nonempty Y] (F : I → X → Y) :
    GlobalBound F (1 - 1 / (Fintype.card Y : ℝ)) := by
  intro p q hp hq
  refine ⟨_,product_transport hp hq,fun i => ?_⟩
  let a := marginal (F i) p
  let b := marginal (F i) q
  have ha := law_marginal (F i) hp
  let r : ℝ := Fintype.card Y
  have hr : 0 < r := by unfold r; exact_mod_cast (Fintype.card_pos (α := Y))
  have hs (z : Y) : min (a z) (b z) - a z * b z ≤
      (1 - 2 / r) * a z + (1 / r)^2 := by
    have h0 : 0 ≤ a z := ha.1 z
    have h1 : a z ≤ 1 := (single_le_sum (fun y _ => ha.1 y) (mem_univ z)).trans_eq ha.2
    have h2 : 2 / r = 2 * (1 / r) := by ring
    rw [h2]
    rcases le_total (a z) (b z) with h|h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg (a z - 1 / r), mul_nonneg h0 (sub_nonneg.mpr h)]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (a z - 1 / r), mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  rw [gap, agreement_fibers]
  have hprod (z : Y) : inside (fiber (F i) z) (fun x y => p x * q y) = a z * b z := by
    unfold inside a b marginal
    simp_rw [← mul_sum, ← sum_mul]
  simp_rw [hprod]
  unfold attainable
  rw [← sum_sub_distrib]
  refine (sum_le_sum (fun z _ => hs z)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have hsum : ∑ z, a z = 1 := ha.2
  rw [hsum]
  change (1 - 2 / r) * 1 + r * (1 / r)^2 ≤ 1 - 1 / r
  apply le_of_eq
  field_simp
  ring


/-- Separation in report space. A different witness per nonnegative
weight vector suffices for a single simultaneous bound. -/
private theorem orthant_test (T : Set (I → ℝ)) (hc : Convex ℝ T) (hk : IsCompact T)
    (ε : ℝ) (h : ∀ l : I → ℝ, (∀ i, 0 ≤ l i) →
      ∃ z ∈ T, ∑ i, l i * z i ≤ (∑ i, l i) * ε) :
    ∃ z ∈ T, ∀ i, z i ≤ ε := by
  let e := fun _ : I => ε
  by_contra hn
  have hd : Disjoint (Set.Iic e) T := Set.disjoint_left.mpr fun z he hz => hn ⟨z,hz,he⟩
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic e) isClosed_Iic hc hk hd
  let b := fun (i j : I) => if i = j then (1 : ℝ) else 0
  let l := fun i => f (b i)
  have he := hu e Set.self_mem_Iic
  have hl (i : I) : 0 ≤ l i := by
    by_contra! hneg
    let t := (u - f e) / (-l i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr he.le) (neg_nonneg.mpr hneg.le)
    have hle : e - t • b i ∈ Set.Iic e := by
      intro j
      change e j - t * b i j ≤ e j
      exact sub_le_self _ (mul_nonneg ht (by unfold b; split <;> simp))
    have hh := hu _ hle
    rw [map_sub, map_smul, smul_eq_mul] at hh
    have heq : t * (-l i) = u - f e := div_mul_cancel₀ _ (neg_pos.mpr hneg).ne'
    change f e - t * l i < u at hh
    linarith
  have repr (z : I → ℝ) : f z = ∑ i, l i * z i := by
    have hz : z = ∑ i, z i • b i := by
      ext j
      simp [Finset.sum_apply,b]
    calc
      _ = f (∑ i, z i • b i) := congrArg f hz
      _ = _ := by
        rw [map_sum]
        exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨z,hz,hle⟩ := h l hl
  have hzz := hv z hz
  rw [repr] at hzz he
  change ∑ i, l i * ε < u at he
  rw [← sum_mul] at he
  linarith

private theorem transport_compact (p q : X → ℝ) :
    IsCompact {w | Transport p q w} := by
  let K := {w | Transport p q w}
  have cl : IsClosed K := by
    unfold K Transport
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)) ?_
    exact IsClosed.inter (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)
      (isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const)
  apply (isCompact_Icc (a := (0 : X → X → ℝ)) (b := fun x _ => p x)).of_isClosed_subset cl
  intro w hw
  refine ⟨hw.1, fun x y => ?_⟩
  change w x y ≤ p x
  rw [← hw.2.1 x]
  exact single_le_sum (fun y _ => hw.1 x y) (mem_univ y)

private theorem mix_transport {p q : X → ℝ} {w z : X → X → ℝ}
    (hw : Transport p q w) (hz : Transport p q z) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Transport p q (fun i j => a * w i j + b * z i j) := by
  refine ⟨fun i j => add_nonneg (mul_nonneg ha (hw.1 i j)) (mul_nonneg hb (hz.1 i j)), ?_, ?_⟩
  · intro i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.2.1, hz.2.1, ← add_mul, hab, one_mul]
  · intro j
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw.2.2, hz.2.2, ← add_mul, hab, one_mul]

/-- Strong weighted transport duality, in threshold form. -/
theorem global_duality (F : I → X → Y) (p q : X → ℝ) (ε : ℝ) :
    Within F p q ε ↔ ∀ l : I → ℝ, (∀ i, 0 ≤ l i) →
      ∃ w, Transport p q w ∧ ∑ i, l i * gap (F i) p q w ≤ (∑ i, l i) * ε := by
  constructor
  · rintro ⟨w,hw,hg⟩ l hl
    refine ⟨w,hw,?_⟩
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hl i)
  · intro h
    let g := fun (w : X → X → ℝ) (i : I) => gap (F i) p q w
    let T := g '' {w | Transport p q w}
    have cont : Continuous g := by
      apply continuous_pi
      intro i
      simp only [g,gap,agreement_fibers,inside]
      fun_prop
    have hk : IsCompact T := (transport_compact p q).image cont
    have hc : Convex ℝ T := by
      rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
      refine ⟨_,mix_transport hw hz ha hb hab,?_⟩
      ext i
      simp only [g, gap, agreement_fibers, inside, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, sum_add_distrib, ← mul_sum]
      linear_combination -(attainable (F i) p q) * hab
    have test : ∀ l : I → ℝ, (∀ i, 0 ≤ l i) →
        ∃ z ∈ T, ∑ i, l i * z i ≤ (∑ i, l i) * ε := by
      intro l hl
      obtain ⟨w,hw,he⟩ := h l hl
      exact ⟨g w,⟨w,hw,rfl⟩,he⟩
    obtain ⟨_,⟨w,hw,rfl⟩,hg⟩ := orthant_test T hc hk ε test
    exact ⟨w,hw,hg⟩

/-- Any d nonempty-indexed family admits regret at most 1 - 1/d. -/
theorem report_count_bound [Nonempty I] (F : I → X → Y) :
    GlobalBound F (1 - 1 / (Fintype.card I : ℝ)) := by
  intro p q hp hq
  apply (global_duality F p q _).mpr
  intro l hl
  obtain ⟨j,_,hj⟩ := exists_max_image univ l univ_nonempty
  obtain ⟨w,hw,h0⟩ := (report_optimum (F j) hp hq).1
  refine ⟨w,hw,?_⟩
  have hsum : (∑ i, l i * gap (F i) p q w) + l j ≤ ∑ i, l i := by
    rw [← sum_erase_add _ (fun i => l i * gap (F i) p q w) (mem_univ j),
      h0, mul_zero, add_zero, ← sum_erase_add _ l (mem_univ j)]
    exact add_le_add (sum_le_sum fun i _ => mul_le_of_le_one_right (hl i)
      ((report_optimum (F i) hp hq).2 w hw).2) le_rfl
  have hmax : (∑ i, l i) ≤ (Fintype.card I : ℝ) * l j := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i hi => hj i hi))
  have hcard : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hdiv := (div_le_iff₀ hcard).mpr (hmax.trans_eq (mul_comm _ _))
  rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
  linarith


variable {J : Type*} [Fintype J]

/-- Push the uniform law through a parametrization, allowing repeated words. -/
def spread (u : Y → X) (x : X) : ℝ :=
  ∑ y, if u y = x then 1 / (Fintype.card Y : ℝ) else 0

private theorem law_spread [Nonempty Y] (u : Y → X) : Law (spread u) := by
  constructor
  · intro x
    apply sum_nonneg
    intro y _
    split <;> positivity
  · unfold spread
    rw [sum_comm]
    have hn : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Y)).ne'
    simp [hn]

omit [Fintype X] in
private theorem spread_support (u : Y → X) (x : X) (h : 0 < spread u x) :
    ∃ y, u y = x := by
  by_contra! hn
  simp [spread,hn] at h

private theorem uniform_marginal (f : X → Y) (u : Y → X) (e : Y ≃ Y)
    (he : ∀ y, f (u y) = e y) (z : Y) :
    marginal f (spread u) z = 1 / (Fintype.card Y : ℝ) := by
  unfold marginal spread
  rw [sum_comm]
  have aux (y : Y) : (∑ x ∈ fiber f z, if u y = x then 1 / (Fintype.card Y : ℝ) else 0) =
      if y = e.symm z then 1 / (Fintype.card Y : ℝ) else 0 := by
    simp [fiber,he,Equiv.eq_symm_apply]
  simp_rw [aux]
  simp

omit [Fintype I] in
/-- A certificate of global loss. Both latent sources are uniform on each
selected report, and any two supported words agree at most once. -/
theorem sparse_agreement_bound [Nonempty Y] [Nonempty J]
    (F : I → X → Y) (e : J → I) (u v : Y → X)
    (hu : ∀ j, ∃ a : Y ≃ Y, ∀ y, F (e j) (u y) = a y)
    (hv : ∀ j, ∃ a : Y ≃ Y, ∀ y, F (e j) (v y) = a y)
    (hs : ∀ y z i j, F (e i) (u y) = F (e i) (v z) →
      F (e j) (u y) = F (e j) (v z) → i = j)
    {ε : ℝ} (h : GlobalBound F ε) : 1 - 1 / (Fintype.card J : ℝ) ≤ ε := by
  obtain ⟨w,hw,hg⟩ := h _ _ (law_spread u) (law_spread v)
  have opt (i : J) : attainable (F (e i)) (spread u) (spread v) = 1 := by
    obtain ⟨a,ha⟩ := hu i
    obtain ⟨b,hb⟩ := hv i
    have eq : marginal (F (e i)) (spread v) = marginal (F (e i)) (spread u) :=
      funext fun z => (uniform_marginal _ _ b hb z).trans (uniform_marginal _ _ a ha z).symm
    unfold attainable
    simp only [eq,min_self]
    exact (law_marginal _ (law_spread u)).2
  have localBound (x y : X) :
      (∑ i, if F (e i) x = F (e i) y then w x y else 0) ≤ w x y := by
    rcases (hw.1 x y).eq_or_lt with hz|hz
    · simp [← hz]
    obtain ⟨s,rfl⟩ := spread_support u x (hz.trans_le
      ((single_le_sum (fun j _ => hw.1 x j) (mem_univ y)).trans_eq (hw.2.1 x)))
    obtain ⟨t,rfl⟩ := spread_support v y (hz.trans_le
      ((single_le_sum (fun i _ => hw.1 i y) (mem_univ _)).trans_eq (hw.2.2 y)))
    by_cases hit : ∃ i, F (e i) (u s) = F (e i) (v t)
    · obtain ⟨i,hi⟩ := hit
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      intro j _ hji
      exact ite_eq_right fun hj => hji (hs s t j i hj hi)
    · push Not at hit
      simp [hit,hz.le]
  have total : ∑ i, agreement (F (e i)) w ≤ 1 := by
    unfold agreement
    rw [sum_comm]
    calc
      _ ≤ ∑ x, spread u x := by
        apply sum_le_sum
        intro x _
        rw [sum_comm, ← hw.2.1 x]
        exact sum_le_sum fun y _ => localBound x y
      _ = 1 := (law_spread u).2
  have hall := sum_le_sum (s := univ) (fun i _ => hg (e i))
  simp only [gap,opt,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
  have hJ : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos (α := J))
  apply (sub_le_comm).mpr
  apply (le_div_iff₀ hJ).mpr
  nlinarith

/-- On the full product space a cyclic shift realizes the lower bound
for every cardinal that embeds into both the alphabet and the index set. -/
theorem cube_lower [DecidableEq I] [AddGroup Y] [Nonempty J] (e : J ↪ I) (o : J ↪ Y)
    {ε : ℝ} (h : GlobalBound (fun i (x : I → Y) => x i) ε) :
    1 - 1 / (Fintype.card J : ℝ) ≤ ε := by
  let shift : I → Y := Function.extend e o (fun _ => 0)
  have he (j : J) : shift (e j) = o j := e.injective.extend_apply o _ j
  apply sparse_agreement_bound (fun i (x : I → Y) => x i) e (fun y _ => y)
    (fun y i => shift i + y) _ _ _ h
  · intro j; exact ⟨Equiv.refl _, fun _ => rfl⟩
  · intro j; exact ⟨Equiv.addLeft (shift (e j)), fun _ => rfl⟩
  · intro y z i j hi hj
    change y = shift (e i) + z at hi
    change y = shift (e j) + z at hj
    rw [he] at hi hj
    exact o.injective (add_right_cancel (hi.symm.trans hj))

theorem cube_price [DecidableEq I] [AddGroup Y] [Nonempty I] (ε : ℝ) :
    GlobalBound (fun i (x : I → Y) => x i) ε ↔
      1 - 1 / ((min (Fintype.card I) (Fintype.card Y) : ℕ) : ℝ) ≤ ε := by
  constructor
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (min (Fintype.card I) (Fintype.card Y))) ≤ Fintype.card I by
        rw [Fintype.card_fin]; exact min_le_left _ _)
    obtain ⟨o⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin (min (Fintype.card I) (Fintype.card Y))) ≤ Fintype.card Y by
        rw [Fintype.card_fin]; exact min_le_right _ _)
    let _ : Nonempty (Fin (min (Fintype.card I) (Fintype.card Y))) :=
      ⟨⟨0,lt_min Fintype.card_pos Fintype.card_pos⟩⟩
    simpa only [Fintype.card_fin] using cube_lower e o h
  · intro h p q hp hq
    let F := fun i (x : I → Y) => x i
    rcases le_total (Fintype.card I) (Fintype.card Y) with hle|hle
    · rw [min_eq_left hle] at h
      obtain ⟨w,hw,hg⟩ := report_count_bound F p q hp hq
      exact ⟨w,hw,fun i => (hg i).trans h⟩
    · rw [min_eq_right hle] at h
      obtain ⟨w,hw,hg⟩ := alphabet_bound F p q hp hq
      exact ⟨w,hw,fun i => (hg i).trans h⟩

theorem boolean_cube_price (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) :
    GlobalBound (fun i (x : Fin d → Fin 2) => x i) ε ↔ 1 / 2 ≤ ε := by
  let _ : NeZero d := ⟨by omega⟩
  have h := cube_price (I := Fin d) (Y := Fin 2) ε
  rw [Fintype.card_fin, Fintype.card_fin, min_eq_right hd] at h
  norm_num at h
  exact h


private theorem matrix_test {Ω : Type*} [Fintype Ω] (A : Ω → I → ℝ)
    (test : ∀ l : I → ℝ, (∀ i, 0 ≤ l i) → ∃ x, ∑ i, l i * A x i ≤ 0) :
    ∃ w : Ω → ℝ, Law w ∧ ∀ i, ∑ x, w x * A x i ≤ 0 := by
  let g := fun (w : Ω → ℝ) i => ∑ x, w x * A x i
  let K := {w : Ω → ℝ | Law w}
  have compact : IsCompact K := by
    have cl : IsClosed K := by
      unfold K Law
      simp only [Set.ofPred_and, Set.ofPred_forall]
      exact IsClosed.inter (isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop))
        (isClosed_eq (by fun_prop) continuous_const)
    apply (isCompact_Icc (a := (0 : Ω → ℝ)) (b := fun _ => (1 : ℝ))).of_isClosed_subset cl
    intro w hw
    refine ⟨hw.1, fun x => ?_⟩
    exact (single_le_sum (fun y _ => hw.1 y) (mem_univ x)).trans_eq hw.2
  have convex : Convex ℝ K := by
    intro w hw z hz a b ha hb hab
    refine ⟨fun x => add_nonneg (mul_nonneg ha (hw.1 x)) (mul_nonneg hb (hz.1 x)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
      hw.2, hz.2, mul_one, hab]
  let T := g '' K
  have hk : IsCompact T := compact.image (show Continuous g by
    unfold g; fun_prop)
  have hc : Convex ℝ T := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩ a b ha hb hab
    refine ⟨_, convex hw hz ha hb hab, ?_⟩
    ext i
    simp only [g,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
  have h : ∀ l : I → ℝ, (∀ i, 0 ≤ l i) → ∃ z ∈ T, ∑ i, l i * z i ≤ (∑ i, l i) * 0 := by
    intro l hl
    obtain ⟨x,hx⟩ := test l hl
    have hx' : (Pi.single x (1 : ℝ)) ∈ K := by
      constructor
      · intro y
        by_cases h : y = x <;> simp [h]
      · simp [Pi.single_apply]
    refine ⟨_,⟨_,hx',rfl⟩,?_⟩
    have he (i : I) : g (Pi.single x 1) i = A x i := by
      unfold g
      rw [sum_eq_single_of_mem x (mem_univ _)]
      · simp
      · intro y _ hy; simp [hy]
    simp only [he,mul_zero]
    exact hx
  obtain ⟨_,⟨w,hw,rfl⟩,hs⟩ := orthant_test T hc hk 0 h
  exact ⟨w,hw,hs⟩

private theorem law_order {p q : X → ℝ} (hp : ∑ x, p x = 1) (hq : ∑ x, q x = 1)
    (h : ∀ x, p x ≤ q x) (x : X) : p x = q x := by
  by_contra hn
  have hh := sum_lt_sum (s := univ) (fun i _ => h i)
    ⟨x,mem_univ _,lt_of_le_of_ne (h x) hn⟩
  linarith

def pairLoss (f : X → Y) (p q : X → ℝ) (x y : X) :=
  attainable f p q - if f x = f y then 1 else 0

private theorem avg_loss (f : X → Y) (p q : X → ℝ) (w : X × X → ℝ) (hw : Law w) :
    (∑ z, w z * pairLoss f p q z.1 z.2) = gap f p q (fun x y => w (x,y)) := by
  simp only [pairLoss,mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]
  rw [gap, agreement, Fintype.sum_prod_type]
  simp [mul_ite]

def weightedCost (F : I → X → Y) (p q : X → ℝ) (l : I → ℝ) (x y : X) :=
  ∑ i, l i * pairLoss (F i) p q x y

private theorem weighted_lift (F : I → X → Y) {p q : X → ℝ} (hp : Law p)
    {w : X → X → ℝ} (hw : Transport p q w)
    (l : I → ℝ) (u v : X → ℝ) (h : ∀ x y, u x + v y ≤ weightedCost F p q l x y) :
    (∑ x, p x * u x) + (∑ y, q y * v y) ≤ ∑ i, l i * gap (F i) p q w := by
  let z := fun a : X × X => w a.1 a.2
  have hz : Law z := by
    refine ⟨fun a => hw.1 _ _, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [z,hw.2.1,hp.2]
  calc
    _ = ∑ a, z a * (u a.1 + v a.2) := by
      simp_rw [mul_add, sum_add_distrib]
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      unfold z
      congr 1
      · simp only [← sum_mul, hw.2.1]
      · conv => rhs; rw [sum_comm]
        simp only [← sum_mul, hw.2.2]
    _ ≤ ∑ a, z a * weightedCost F p q l a.1 a.2 :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h _ _) (hz.1 a)
    _ = _ := by
      unfold weightedCost
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      simp_rw [mul_left_comm (z _) (l i), ← mul_sum]
      exact congrArg (fun s => l i * s) (avg_loss (F i) p q z hz)


/-- A complete dual certificate. A violation needs only nonnegative report
weights and two real potentials, checked pointwise on pairs of states. -/
theorem potential_duality (F : I → X → Y) {p q : X → ℝ} (hp : Law p) (hq : Law q) (ε : ℝ) :
    Within F p q ε ↔
    ∀ (l : I → ℝ) (u v : X → ℝ), (∀ i, 0 ≤ l i) →
      (∀ x y, u x + v y ≤ weightedCost F p q l x y) →
      (∑ x, p x * u x) + (∑ y, q y * v y) ≤ (∑ i, l i) * ε := by
  constructor
  · intro h l u v hl huv
    obtain ⟨w,hw,hw'⟩ := (global_duality F p q ε).mp h l hl
    exact (weighted_lift F hp hw l u v huv).trans hw'
  · intro H
    let A : X × X → I ⊕ X ⊕ X → ℝ := fun z => Sum.elim
      (fun i => pairLoss (F i) p q z.1 z.2 - ε)
      (Sum.elim (fun x => (if x = z.1 then 1 else 0) - p x)
        (fun y => (if y = z.2 then 1 else 0) - q y))
    have test (r : I ⊕ X ⊕ X → ℝ) (hr : ∀ i, 0 ≤ r i) :
        ∃ z, ∑ i, r i * A z i ≤ 0 := by
      let l := fun i => r (.inl i)
      let a := fun x => r (.inr (.inl x))
      let b := fun y => r (.inr (.inr y))
      let c := ∑ x, p x * a x
      let d := ∑ y, q y * b y
      let t := (∑ i, l i) * ε
      let cost := fun z : X × X => weightedCost F p q l z.1 z.2 + a z.1 + b z.2
      have nn : Nonempty X := by
        by_contra! he
        have h := hp.2
        simp at h
      obtain ⟨z,_,hz⟩ := exists_min_image univ cost univ_nonempty
      have bound (x y : X) : (cost z - a x) + (-b y) ≤ weightedCost F p q l x y := by
        have h : cost z ≤ weightedCost F p q l x y + a x + b y := hz (x,y) (mem_univ _)
        linarith
      have hh := H l (fun x => cost z - a x) (fun y => -b y) (fun i => hr _) bound
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,mul_neg,sum_neg_distrib] at hh
      change cost z - c + -d ≤ t at hh
      refine ⟨z,?_⟩
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      change (∑ i, l i * (pairLoss (F i) p q z.1 z.2 - ε)) +
        ((∑ x, a x * ((if x = z.1 then 1 else 0) - p x)) +
         (∑ y, b y * ((if y = z.2 then 1 else 0) - q y))) ≤ 0
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      have ca : ∑ x, a x * p x = c := sum_congr rfl fun _ _ => mul_comm _ _
      have db : ∑ y, b y * q y = d := sum_congr rfl fun _ _ => mul_comm _ _
      rw [ca,db]
      unfold cost weightedCost t at hh
      linarith
    obtain ⟨w,hw,hs⟩ := matrix_test A test
    let z := fun x y => w (x,y)
    have rows : ∑ x, ∑ y, z x y = 1 := by
      simpa only [Fintype.sum_prod_type,z] using hw.2
    have row (x : X) : ∑ y, z x y ≤ p x := by
      have e := hs (.inr (.inl x))
      change (∑ v : X × X, w v * ((if x = v.1 then 1 else 0) - p x)) ≤ 0 at e
      rw [show (∑ v : X × X, w v * ((if x = v.1 then 1 else 0) - p x)) =
        (∑ y, z x y) - p x by
          simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]
          rw [Fintype.sum_prod_type]
          rw [sum_comm]
          simp [mul_ite,z]] at e
      exact sub_nonpos.mp e
    have col (y : X) : ∑ x, z x y ≤ q y := by
      have e := hs (.inr (.inr y))
      change (∑ v : X × X, w v * ((if y = v.2 then 1 else 0) - q y)) ≤ 0 at e
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul] at e
      rw [Fintype.sum_prod_type] at e
      simpa [mul_ite,z] using e
    have cols : ∑ y, ∑ x, z x y = 1 := by rw [sum_comm]; exact rows
    refine ⟨z,⟨fun i j => hw.1 (i,j),law_order rows hp.2 row,law_order cols hq.2 col⟩,?_⟩
    intro i
    have he := hs (.inl i)
    change (∑ v : X × X, w v * (pairLoss (F i) p q v.1 v.2 - ε)) ≤ 0 at he
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul] at he
    rw [avg_loss _ _ _ w hw] at he
    exact sub_nonpos.mp he


/-- The first strict global versus pairwise separation occurs on the
ternary three-cube. Every pair costs at most half, the triple costs 2/3. -/
theorem ternary_separation :
    (∀ i j : Fin 3, GlobalBound
      (fun k : Bool => fun x : Fin 3 → Fin 3 => x (if k then i else j)) (1/2)) ∧
    (∀ ε : ℝ, GlobalBound (fun i (x : Fin 3 → Fin 3) => x i) ε ↔ 2/3 ≤ ε) := by
  constructor
  · intro i j
    have h := report_count_bound (fun k : Bool => fun x : Fin 3 → Fin 3 => x (if k then i else j))
    norm_num at h
    exact h
  · intro ε
    have h := cube_price (I := Fin 3) (Y := Fin 3) ε
    norm_num at h
    exact h


section Parity
variable [DecidableEq I] [Nontrivial I]

/-- On the Boolean cube the even and odd laws cost exactly 1/d for the
whole family, although every proper subset admits zero loss for these laws. -/
theorem parity_separation :
    ∃ p q : (I → Fin 2) → ℝ, Law p ∧ Law q ∧
      (∀ S : Finset I, S ≠ univ → ∃ w, Transport p q w ∧
        ∀ i ∈ S, gap (fun x => x i) p q w = 0) ∧
      (∀ ε : ℝ, Within (fun i x => x i) p q ε ↔ 1 / (Fintype.card I : ℝ) ≤ ε) := by
  let X := I → Fin 2
  let bit (x : X) := ∑ i, x i
  let r : ℝ := 2 / (Fintype.card X : ℝ)
  let p (x : X) := if bit x = 0 then r else 0
  let q (x : X) := if bit x = 0 then 0 else r
  let mask := fun i j : I => if j = i then (1 : Fin 2) else 0
  let e (i : I) : X ≃ X := Equiv.addRight (mask i)
  have flip (i : I) (x : X) : q (e i x) = p x := by
    have hb : bit (e i x) = bit x + 1 := by
      change (∑ j, (x j + mask i j)) = _
      rw [sum_add_distrib]
      simp [mask,bit]
    have hd : bit x = 0 ∨ bit x = 1 := by omega
    unfold q p
    rw [hb]
    have h11 : (1 : Fin 2) + 1 = 0 := by decide
    rcases hd with h|h
    · simp [h]
    · rw [h,h11]
      simp
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast (Fintype.card_pos (α := X))
  have ht : (∑ x, p x) + (∑ x, q x) = 2 := by
    rw [← sum_add_distrib]
    have hh (x : X) : p x + q x = r := by unfold p q; split <;> simp
    simp_rw [hh]
    rw [sum_const, card_univ, nsmul_eq_mul]
    unfold r
    field_simp
  have hh : ∑ x, p x = ∑ x, q x := Fintype.sum_equiv (e (Classical.arbitrary I)) p q
    (fun x => (flip _ x).symm)
  have hr : 0 ≤ r := by unfold r; positivity
  have hp : Law p := ⟨fun x => by unfold p; split <;> first | exact hr | exact le_rfl,
    by linarith⟩
  have hq : Law q := ⟨fun x => by unfold q; split <;> first | exact hr | exact le_rfl,
    by linarith⟩
  let W := fun i (x y : X) => if e i x = y then p x else 0
  have tr (i : I) : Transport p q (W i) := by
    refine ⟨fun x y => by unfold W; split <;> first | exact hp.1 _ | exact le_rfl, ?_, ?_⟩
    · intro x; simp [W]
    · intro y
      have h := flip i ((e i).symm y)
      rw [Equiv.apply_symm_apply] at h
      rw [sum_eq_single_of_mem ((e i).symm y) (mem_univ _)]
      · simpa [W] using h.symm
      · intro x _ hx
        have ne : e i x ≠ y := fun hxy => hx ((e i).injective
          (hxy.trans ((e i).apply_symm_apply y).symm))
        exact ite_eq_right ne
  let F := fun i (x : X) => x i
  have agree (i j : I) (h : j ≠ i) : agreement (F j) (W i) = 1 := by
    have he (x : X) : F j (e i x) = F j x := by
      change x j + mask i j = x j
      simp [mask,h]
    unfold agreement
    rw [← hp.2]
    apply sum_congr rfl
    intro x _
    rw [sum_eq_single_of_mem (e i x) (mem_univ _)]
    · simp [he,W]
    · intro y _ hy
      simp [W,Ne.symm hy]
  have best (j : I) : attainable (F j) p q = 1 := by
    obtain ⟨i,hi⟩ := exists_ne j
    have h0 := ((report_optimum (F j) hp hq).2 _ (tr i)).1
    rw [gap, agree i j hi.symm] at h0
    apply le_antisymm _ (sub_nonneg.mp h0)
    exact (sum_le_sum (s := univ) (fun z _ =>
      min_le_left (marginal (F j) p z) (marginal (F j) q z))).trans_eq (law_marginal (F j) hp).2
  have perfect (i j : I) (h : j ≠ i) : gap (F j) p q (W i) = 0 := by
    rw [gap,best,agree i j h,sub_self]
  refine ⟨p,q,hp,hq,?_,?_⟩
  · intro S hS
    have hx : ∃ i, i ∉ S := by
      by_contra! hi
      exact hS (eq_univ_of_forall hi)
    obtain ⟨i,hi⟩ := hx
    exact ⟨_,tr i,fun j hj => perfect i j (fun h => hi (h ▸ hj))⟩
  · intro ε
    have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
    constructor
    · intro h
      let u := fun x : X => if bit x = 0 then (1 : ℝ) else 0
      have cert (x y : X) : u x + -u y ≤ weightedCost F p q (fun _ => 1) x y := by
        have hc (i : I) : 0 ≤ (1 : ℝ) * pairLoss (F i) p q x y := by
          rw [pairLoss,best]
          split <;> norm_num
        by_cases he : x = y
        · rw [he,add_neg_cancel]
          exact sum_nonneg fun i _ => he ▸ hc i
        have hd : ∃ i, F i x ≠ F i y := by
          by_contra! ha
          exact he (funext ha)
        obtain ⟨i,hi⟩ := hd
        have hb := single_le_sum (f := fun j => (1 : ℝ) * pairLoss (F j) p q x y)
          (fun j _ => hc j) (mem_univ i)
        apply le_trans _ hb
        rw [pairLoss,best,ite_eq_right hi]
        unfold u
        split_ifs <;> norm_num
      have hb := (potential_duality F hp hq ε).mp h (fun _ => 1) u (fun y => -u y)
        (fun _ => zero_le_one) cert
      have h1 (x : X) : p x * u x = p x := by unfold p u; split <;> simp
      have h2 (y : X) : q y * -u y = 0 := by unfold q u; split <;> simp
      simp only [h1,h2,hp.2,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at hb
      exact (div_le_iff₀ hI).mpr (hb.trans_eq (mul_comm _ _))
    · intro h
      apply (global_duality F p q ε).mpr
      intro l hl
      obtain ⟨i,_,hi⟩ := exists_min_image univ l univ_nonempty
      refine ⟨_, tr i, ?_⟩
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · have hs : (Fintype.card I : ℝ) * l i ≤ ∑ j, l j := by
          simpa only [sum_const, card_univ, nsmul_eq_mul] using
            (sum_le_sum (s := univ) (fun j hj => hi j hj))
        have he := mul_le_mul_of_nonneg_left h (sum_nonneg (s := univ) (fun j _ => hl j))
        rw [← mul_div_assoc,mul_one] at he
        exact (mul_le_of_le_one_right (hl i) ((report_optimum (F i) hp hq).2 _ (tr i)).2).trans
          (((le_div_iff₀ hI).mpr ((mul_comm _ _).le.trans hs)).trans he)
      · intro j _ hj
        rw [perfect i j hj, mul_zero]
end Parity

#print axioms report_optimum
#print axioms alphabet_bound
#print axioms global_duality
#print axioms report_count_bound
#print axioms sparse_agreement_bound
#print axioms cube_lower
#print axioms cube_price
#print axioms boolean_cube_price
#print axioms potential_duality
#print axioms ternary_separation
#print axioms parity_separation
end
end FiniteReporting
