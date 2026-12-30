import FiniteReporting

/-!
# A finite rational invariant for arbitrary families of reports

Each row is an incidence inequality. The two lists of rays are produced
independently. Only the proof of completeness uses real vector spaces.
-/

open Finset FiniteReporting

namespace FinitePrice

variable {K J : Type*}

def Lin (f : (K → ℝ) → ℝ) : Prop :=
  ∀ (a b : ℝ) (x y : K → ℝ), f (a • x + b • y) = a * f x + b * f y

def lift (x : K → ℚ) : K → ℝ := fun i => x i

/-- A nonnegative linear combination clearing the current row. -/
def edge (h : (K → ℚ) → ℚ) (x y : K → ℚ) : K → ℚ :=
  h y • x + (-h x) • y

/-- Keep the feasible rays and add intersections of opposite signs. -/
def cut [Fintype K] (h : (K → ℚ) → ℚ) (S : Finset (K → ℚ)) : Finset (K → ℚ) :=
  S.filter (fun x => 0 ≤ h x) ∪
    ((S.filter (fun x => h x < 0)) ×ˢ (S.filter (fun y => 0 < h y))).image
      (fun p => edge h p.1 p.2)

def unitRay [DecidableEq K] (i : K) : K → ℚ := fun j => if i = j then 1 else 0

def basis [Fintype K] [DecidableEq K] : Finset (K → ℚ) :=
  univ.image unitRay ∪ univ.image (fun i => -unitRay i)

def rays [Fintype K] [DecidableEq K] (h : J → (K → ℚ) → ℚ) :
    List J → Finset (K → ℚ)
  | [] => basis
  | j :: js => cut (h j) (rays h js)

private theorem on_edge {h : (K → ℚ) → ℚ} {g : (K → ℝ) → ℝ}
    (cast : ∀ x, (h x : ℝ) = g (lift x)) {f : (K → ℝ) → ℝ}
    (hf : Lin f) (x y : K → ℚ) :
    f (lift (edge h x y)) =
      g (lift y) * f (lift x) + -g (lift x) * f (lift y) := by
  have e : lift (edge h x y) = g (lift y) • lift x + (-g (lift x)) • lift y := by
    ext i
    simp [edge,lift,← cast]
  rw [e,hf]

variable [Fintype K] [DecidableEq K]

private theorem basis_test {f : (K → ℝ) → ℝ} (hf : Lin f)
    (h : ∀ x ∈ basis, f (lift x) ≤ 0) (v : K → ℝ) : f v ≤ 0 := by
  have hz : f 0 = 0 := by simpa using hf 0 0 v v
  have hu (i : K) : f (lift (unitRay i)) = 0 := by
    have h1 := h _ (mem_union_left _ (mem_image_of_mem unitRay (mem_univ i)))
    have h2 := h _ (mem_union_right _ (mem_image_of_mem (fun i => -unitRay i) (mem_univ i)))
    have ee : lift (-unitRay i) = (-1 : ℝ) • lift (unitRay i) + (0 : ℝ) • v := by
      ext j
      simp [lift]
    rw [ee,hf] at h2
    linarith
  have aux (s : Finset K) : f (∑ i ∈ s, v i • lift (unitRay i)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [sum_insert hi, ← one_smul ℝ (∑ j ∈ s, v j • lift (unitRay j)), hf, hu, ih]
      ring
  have e : ∑ i, v i • lift (unitRay i) = v := by
    ext j
    simp [Finset.sum_apply, lift, unitRay]
  exact (e ▸ aux univ : f v = 0).le

omit [DecidableEq K] in
private theorem extend_test (S : Finset (K → ℚ)) (h : (K → ℚ) → ℚ)
    (g : (K → ℝ) → ℝ) (cast : ∀ x, (h x : ℝ) = g (lift x))
    (f : (K → ℝ) → ℝ) (hf : Lin f)
    (ok : ∀ x ∈ cut h S, f (lift x) ≤ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x ∈ S, f (lift x) + r * g (lift x) ≤ 0 := by
  classical
  have good (x) (hx : x ∈ S) (h0 : 0 ≤ g (lift x)) : f (lift x) ≤ 0 := by
    rw [← cast] at h0
    exact ok x (mem_union_left _ (mem_filter.mpr ⟨hx,by exact_mod_cast h0⟩))
  let B := S.filter fun x => 0 < f (lift x)
  have bad (x) (hx : x ∈ B) : g (lift x) < 0 :=
    lt_of_not_ge fun h0 => (mem_filter.mp hx).2.not_ge (good x (mem_filter.mp hx).1 h0)
  by_cases hb : B.Nonempty
  · obtain ⟨x,hx,hm⟩ := exists_max_image B (fun x => f (lift x) / -g (lift x)) hb
    let r := f (lift x) / -g (lift x)
    have hr : 0 ≤ r := (div_pos (mem_filter.mp hx).2 (neg_pos.mpr (bad x hx))).le
    refine ⟨r,hr,fun y hy => ?_⟩
    rcases lt_or_ge 0 (g (lift y)) with hpos|hneg
    · have hx' := bad x hx
      rw [← cast] at hx' hpos
      have he : edge h x y ∈ cut h S := by
        apply mem_union_right
        exact mem_image.mpr ⟨(x,y), mem_product.mpr
          ⟨mem_filter.mpr ⟨(mem_filter.mp hx).1,by exact_mod_cast hx'⟩,
           mem_filter.mpr ⟨hy,by exact_mod_cast hpos⟩⟩,rfl⟩
      have hh := ok _ he
      rw [on_edge cast hf] at hh
      have eq : r * -g (lift x) = f (lift x) := div_mul_cancel₀ _ (neg_pos.mpr (bad x hx)).ne'
      apply nonpos_of_mul_nonpos_right _ (neg_pos.mpr (bad x hx))
      rw [← eq] at hh
      linarith
    · by_cases hfy : 0 < f (lift y)
      · have hy' : y ∈ B := mem_filter.mpr ⟨hy,hfy⟩
        have hle : f (lift y) ≤ r * -g (lift y) :=
          (div_le_iff₀ (neg_pos.mpr (bad y hy'))).mp (hm y hy')
        linarith
      · exact add_nonpos (le_of_not_gt hfy) (mul_nonpos_of_nonneg_of_nonpos hr hneg)
  · refine ⟨0,le_rfl,fun x hx => ?_⟩
    rw [zero_mul,add_zero]
    exact le_of_not_gt fun hx' => hb ⟨x,mem_filter.mpr ⟨hx,hx'⟩⟩

/-- Every real linear test is decided by the finite rational rays. -/
theorem ray_test (h : J → (K → ℚ) → ℚ) (g : J → (K → ℝ) → ℝ)
    (lin : ∀ j, Lin (g j)) (cast : ∀ j x, (h j x : ℝ) = g j (lift x))
    (js : List J) (f : (K → ℝ) → ℝ) (hf : Lin f) :
    (∀ z, (∀ j ∈ js, 0 ≤ g j z) → f z ≤ 0) ↔
    ∀ x ∈ rays h js, f (lift x) ≤ 0 := by
  induction js generalizing f with
  | nil =>
    exact ⟨fun ha x _ => ha _ (by simp), fun ha z _ => basis_test hf ha z⟩
  | cons j js ih =>
    constructor
    · intro ha x hx
      apply ha
      have prev (y) (hy : y ∈ rays h js) (k) (hk : k ∈ js) : 0 ≤ g k (lift y) := by
        have hh : Lin (fun z => -g k z) := by
          intro a b u v
          rw [lin k]
          ring
        exact neg_nonpos.mp ((ih _ hh).mp (fun z hz => neg_nonpos.mpr (hz k hk)) y hy)
      intro k hk
      rw [rays,cut,mem_union] at hx
      rcases hx with hx|hx
      · obtain ⟨hy,hp⟩ := mem_filter.mp hx
        rcases List.mem_cons.mp hk with rfl|ht
        · rw [← cast]; exact_mod_cast hp
        · exact prev x hy k ht
      · obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hx
        obtain ⟨hu,hv⟩ := mem_product.mp huv
        obtain ⟨hu,hu'⟩ := mem_filter.mp hu
        obtain ⟨hv,hv'⟩ := mem_filter.mp hv
        rw [on_edge (cast j) (lin k)]
        rcases List.mem_cons.mp hk with rfl|ht
        · exact le_of_eq (by ring)
        · have gu : g j (lift u) < 0 := by rw [← cast]; exact_mod_cast hu'
          have gv : 0 < g j (lift v) := by rw [← cast]; exact_mod_cast hv'
          exact add_nonneg (mul_nonneg gv.le (prev u hu k ht))
            (mul_nonneg (neg_nonneg.mpr gu.le) (prev v hv k ht))
    · intro ha z hz
      obtain ⟨r,hr,hh⟩ := extend_test (rays h js) (h j) (g j) (cast j) f hf ha
      have ht : Lin (fun y => f y + r * g j y) := by
        intro a b u v
        rw [hf,lin j]
        ring
      have hp := (ih _ ht).mpr hh z (fun k hk => hz k (List.mem_cons_of_mem _ hk))
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hr (hz j (by simp)))) hp

#print axioms ray_test
end FinitePrice
