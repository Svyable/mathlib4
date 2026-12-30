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
    rw [Finset.sum_apply, sum_eq_single j]
    · simp [lift, unitRay]
    · intro i _ hij
      simp [lift, unitRay,hij]
    · simp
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
          dsimp only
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
        dsimp only
        rw [hf,lin j]
        ring
      have hp := (ih _ ht).mpr hh z (fun k hk => hz k (List.mem_cons_of_mem _ hk))
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hr (hz j (by simp)))) hp


variable {X I Y R : Type*}

abbrev A (X I Y : Type*) := X ⊕ X ⊕ (I × Y)
abbrev B (X I : Type*) := I ⊕ X ⊕ X
abbrev AR (X I Y : Type*) := A X I Y ⊕ Bool ⊕ (Bool × I × Y)
abbrev BR (X I : Type*) := I ⊕ (X × X)

def P (a : A X I Y → R) (x : X) := a (.inl x)
def Q (a : A X I Y → R) (x : X) := a (.inr (.inl x))
def T (a : A X I Y → R) (i : I) (y : Y) := a (.inr (.inr (i,y)))
def L (b : B X I → R) (i : I) := b (.inl i)
def U (b : B X I → R) (x : X) := b (.inr (.inl x))
def V (b : B X I → R) (x : X) := b (.inr (.inr x))

variable [Fintype X] [Fintype I] [Fintype Y] [DecidableEq Y]

def ar [CommRing R] (F : I → X → Y) (j : AR X I Y) (a : A X I Y → R) : R :=
  match j with
  | .inl k => a k
  | .inr (.inl false) => (∑ x, P a x) - ∑ x, Q a x
  | .inr (.inl true) => (∑ x, Q a x) - ∑ x, P a x
  | .inr (.inr (false,i,y)) => (∑ x ∈ univ.filter (fun x => F i x = y), P a x) - T a i y
  | .inr (.inr (true,i,y)) => (∑ x ∈ univ.filter (fun x => F i x = y), Q a x) - T a i y

def hit [CommRing R] (F : I → X → Y) (l : I → R) (x y : X) :=
  ∑ i ∈ univ.filter (fun i => F i x = F i y), l i

def br [CommRing R] (F : I → X → Y) (j : BR X I) (b : B X I → R) : R :=
  match j with
  | .inl i => L b i
  | .inr (x,y) => -hit F (L b) x y - (U b x + V b y)

def num [CommRing R] (a : A X I Y → R) (b : B X I → R) :=
  (∑ x, P a x * U b x) + (∑ x, Q a x * V b x) + ∑ i, L b i * ∑ y, T a i y

def den [CommRing R] (a : A X I Y → R) (b : B X I → R) :=
  (∑ x, P a x) * ∑ i, L b i

noncomputable def test (ε : ℝ) (a : A X I Y → ℝ) (b : B X I → ℝ) :=
  num a b - den a b * ε

omit [Fintype I] [Fintype Y] in
private theorem ar_lin (F : I → X → Y) (j : AR X I Y) : Lin (ar F j) := by
  rcases j with k | (⟨⟩ | ⟨⟩) | ⟨⟨⟩ | ⟨⟩,i,y⟩ <;> intro s t a b <;>
    simp [ar,P,Q,T,sum_add_distrib,← mul_sum] <;> ring

omit [Fintype X] [Fintype Y] in
private theorem br_lin (F : I → X → Y) (j : BR X I) : Lin (br F j) := by
  rcases j with i | ⟨x,y⟩ <;> intro s t a b <;>
    simp [br,L,U,V,hit,sum_add_distrib,← mul_sum]
  ring

omit [Fintype I] [Fintype Y] in
private theorem ar_cast (F : I → X → Y) (j : AR X I Y) (a : A X I Y → ℚ) :
    ((ar F j a : ℚ) : ℝ) = ar F j (lift a) := by
  rcases j with k | (⟨⟩ | ⟨⟩) | ⟨⟨⟩ | ⟨⟩,i,y⟩ <;> simp [ar,P,Q,T,lift]

omit [Fintype X] [Fintype Y] in
private theorem br_cast (F : I → X → Y) (j : BR X I) (b : B X I → ℚ) :
    ((br F j b : ℚ) : ℝ) = br F j (lift b) := by
  rcases j with i | ⟨x,y⟩ <;> simp [br,L,U,V,hit,lift]


section
omit [Fintype K] [DecidableEq K]

private theorem plus {f g : (K → ℝ) → ℝ} (hf : Lin f) (hg : Lin g) :
    Lin (fun z => f z + g z) := by
  intro s t x y
  dsimp only
  rw [hf,hg]
  ring

private theorem diff {f g : (K → ℝ) → ℝ} (hf : Lin f) (hg : Lin g) :
    Lin (fun z => f z - g z) := by
  intro s t x y
  dsimp only
  rw [hf,hg]
  ring

private theorem times {f : (K → ℝ) → ℝ} (c : ℝ) (hf : Lin f) :
    Lin (fun z => f z * c) := by
  intro s t x y
  dsimp only
  rw [hf]
  ring

private theorem scale {f : (K → ℝ) → ℝ} (c : ℝ) (hf : Lin f) :
    Lin (fun z => c * f z) := by
  intro s t x y
  dsimp only
  rw [hf]
  ring

private theorem total {D : Type*} [Fintype D] {f : D → (K → ℝ) → ℝ} (hf : ∀ i, Lin (f i)) :
    Lin (fun z => ∑ i, f i z) := by
  intro s t x y
  simp only [show ∀ i, f i (s • x + t • y) = s * f i x + t * f i y from
    fun i => hf i s t x y,sum_add_distrib,← mul_sum]

private theorem coord (k : K) : Lin (fun z => z k) := fun _ _ _ _ => rfl

end

omit [DecidableEq Y] in
private theorem left_lin (ε : ℝ) (b : B X I → ℝ) :
    Lin (fun a : A X I Y → ℝ => test ε a b) := by
  unfold test num den P Q T
  refine diff (plus (plus ?_ ?_) ?_) (times _ (times _ ?_))
  · exact total fun x : X => times (U b x) (coord (K := A X I Y) (.inl x))
  · exact total fun x : X => times (V b x) (coord (K := A X I Y) (.inr (.inl x)))
  · exact total fun i : I => scale (L b i) (total fun y : Y =>
      coord (K := A X I Y) (.inr (.inr (i,y))))
  · exact total fun x : X => coord (K := A X I Y) (.inl x)

omit [DecidableEq Y] in
private theorem right_lin (ε : ℝ) (a : A X I Y → ℝ) : Lin (test ε a) := by
  unfold test num den L U V
  refine diff (plus (plus ?_ ?_) ?_) (times _ (scale _ ?_))
  · exact total fun x : X => scale (P a x) (coord (K := B X I) (.inr (.inl x)))
  · exact total fun x : X => scale (Q a x) (coord (K := B X I) (.inr (.inr x)))
  · exact total fun i : I => times (∑ y, T a i y) (coord (K := B X I) (.inl i))
  · exact total fun i : I => coord (K := B X I) (.inl i)


private theorem cost (F : I → X → Y) (p q : X → ℝ) (l : I → ℝ) (x y : X) :
    weightedCost F p q l x y =
    (∑ i, l i * attainable (F i) p q) - hit F l x y := by
  simp [weightedCost,pairLoss,hit,mul_sub,sum_sub_distrib,sum_filter,mul_ite]

private theorem scale_sum (p u : X → ℝ) {m : ℝ} (hm : 0 < m) :
    m * (∑ x, p x / m * u x) = ∑ x, p x * u x := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← mul_assoc,mul_div_cancel₀ _ hm.ne']

private theorem norm_law (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) {m : ℝ} (hm : 0 < m)
    (e : ∑ x, p x = m) : Law (fun x => p x / m) :=
  ⟨fun x => div_nonneg (hp x) hm.le,by rw [← sum_div,e,div_self hm.ne']⟩

private theorem mass_zero (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (e : ∑ x, p x = 0) :
    p = 0 := by
  ext x
  exact le_antisymm ((single_le_sum (f := p) (fun i _ => hp i) (mem_univ x)).trans e.le) (hp x)

private theorem global_test (F : I → X → Y) {ε : ℝ} (h : GlobalBound F ε)
    (a : A X I Y → ℝ) (ha : ∀ j, 0 ≤ ar F j a)
    (b : B X I → ℝ) (hb : ∀ j, 0 ≤ br F j b) : test ε a b ≤ 0 := by
  have hp (x) : 0 ≤ P a x := ha (.inl (.inl x))
  have hq (x) : 0 ≤ Q a x := ha (.inl (.inr (.inl x)))
  have hl (i) : 0 ≤ L b i := hb (.inl i)
  let m := ∑ x, P a x
  have eq : ∑ x, Q a x = m := le_antisymm
    (sub_nonneg.mp (ha (.inr (.inl false)))) (sub_nonneg.mp (ha (.inr (.inl true))))
  have ef (i y) : fiber (F i) y = univ.filter (fun x => F i x = y) := by
    ext x
    simp [fiber]
  have tp (i y) : T a i y ≤ marginal (F i) (P a) y := by
    simpa [ar, marginal, ef] using ha (.inr (.inr (false,i,y)))
  have tq (i y) : T a i y ≤ marginal (F i) (Q a) y := by
    simpa [ar, marginal, ef] using ha (.inr (.inr (true,i,y)))
  unfold test num den
  apply sub_nonpos.mpr
  rcases (show 0 ≤ m from sum_nonneg fun i _ => hp i).eq_or_lt with hz|hm
  · have p0 := mass_zero (P a) hp hz.symm
    have q0 := mass_zero (Q a) hq (eq.trans hz.symm)
    rw [p0,q0]
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,zero_add]
    apply sum_nonpos
    intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (hl i)
    apply sum_nonpos
    intro y _
    simpa [marginal,p0] using tp i y
  let p := fun x => P a x / m
  let q := fun x => Q a x / m
  have hp' : Law p := norm_law _ hp hm rfl
  have hq' : Law q := norm_law _ hq hm eq
  let s := ∑ i, L b i * attainable (F i) p q
  have hu (x y) : (U b x + s) + V b y ≤ weightedCost F p q (L b) x y := by
    have hh : U b x + V b y ≤ -hit F (L b) x y := sub_nonneg.mp (hb (.inr (x,y)))
    rw [cost]
    change _ ≤ s - _
    linarith
  have hd := (potential_duality F hp' hq' ε).mp (h p q hp' hq') (L b)
    (fun x => U b x + s) (V b) hl hu
  simp only [mul_add,sum_add_distrib,← sum_mul,hp'.2,one_mul] at hd
  have hd' := mul_le_mul_of_nonneg_left hd hm.le
  rw [mul_add,mul_add,scale_sum (P a) (U b) hm,scale_sum (Q a) (V b) hm] at hd'
  have ht : (∑ i, L b i * ∑ y, T a i y) ≤ m * s := by
    unfold s
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm m]
    apply mul_le_mul_of_nonneg_left _ (hl i)
    rw [attainable,mul_sum]
    apply sum_le_sum
    intro y _
    rcases le_total (marginal (F i) p y) (marginal (F i) q y) with hy|hy
    · rw [min_eq_left hy]
      simp only [marginal,p,← sum_div,mul_div_cancel₀ _ hm.ne']
      exact tp i y
    · rw [min_eq_right hy]
      simp only [marginal,q,← sum_div,mul_div_cancel₀ _ hm.ne']
      exact tq i y
  rw [← mul_assoc] at hd'
  change _ ≤ m * (∑ i, L b i) * ε
  linarith only [ht,hd']

private theorem test_global (F : I → X → Y) {ε : ℝ}
    (h : ∀ a, (∀ j, 0 ≤ ar F j a) → ∀ b, (∀ j, 0 ≤ br F j b) → test ε a b ≤ 0) :
    GlobalBound F ε := by
  intro p q hp hq
  apply (potential_duality F hp hq ε).mpr
  intro l u v hl huv
  let s := ∑ i, l i * attainable (F i) p q
  let t := fun z : I × Y => min (marginal (F z.1) p z.2) (marginal (F z.1) q z.2)
  let a : A X I Y → ℝ := Sum.elim p (Sum.elim q t)
  let b : B X I → ℝ := Sum.elim l (Sum.elim (fun x => u x - s) v)
  have ha (j) : 0 ≤ ar F j a := by
    rcases j with (x | x | z) | (⟨⟩ | ⟨⟩) | ⟨⟨⟩ | ⟨⟩,i,y⟩
    · exact hp.1 x
    · exact hq.1 x
    · exact le_min (sum_nonneg fun x _ => hp.1 x) (sum_nonneg fun x _ => hq.1 x)
    · simp [ar,P,Q,a,hp.2,hq.2]
    · simp [ar,P,Q,a,hp.2,hq.2]
    · simp [ar,P,T,a,t,marginal,fiber]
    · simp [ar,Q,T,a,t,marginal,fiber]
  have hb (j) : 0 ≤ br F j b := by
    rcases j with i | ⟨x,y⟩
    · exact hl i
    · change 0 ≤ -hit F l x y - (u x - s + v y)
      have hh := huv x y
      rw [cost] at hh
      change _ ≤ s - _ at hh
      linarith
  have hh := sub_nonpos.mp (h a ha b hb)
  change (∑ x, p x * (u x - s)) + (∑ y, q y * v y) + s ≤
    (∑ x, p x) * (∑ i, l i) * ε at hh
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul] at hh
  linarith


theorem ray_ok (h : J → (K → ℚ) → ℚ) (g : J → (K → ℝ) → ℝ)
    (lin : ∀ j, Lin (g j)) (cast : ∀ j x, (h j x : ℝ) = g j (lift x))
    (js : List J) (all : ∀ j, j ∈ js) {x} (hx : x ∈ rays h js) (j) :
    0 ≤ g j (lift x) := by
  have hh : Lin (fun z => -g j z) := by
    intro s t u v
    dsimp only
    rw [lin j]
    ring
  exact neg_nonpos.mp ((ray_test h g lin cast js _ hh).mp
    (fun z hz => neg_nonpos.mpr (hz j (all j))) x hx)

omit [Fintype I] [DecidableEq Y] in
private theorem one_bound (F : I → X → Y) : GlobalBound F 1 := by
  intro p q hp hq
  have hw : Transport p q (fun x y => p x * q y) := by
    refine ⟨fun x y => mul_nonneg (hp.1 x) (hq.1 y),fun x => ?_,fun y => ?_⟩
    · rw [← mul_sum,hq.2,mul_one]
    · rw [← sum_mul,hp.2,one_mul]
  exact ⟨_,hw,fun i => ((report_optimum (F i) hp hq).2 _ hw).2⟩

private theorem quotient (F : I → X → Y) {a : A X I Y → ℚ} {b : B X I → ℚ}
    (ha : ∀ j, 0 ≤ ar F j (lift a)) (hb : ∀ j, 0 ≤ br F j (lift b))
    {ε : ℝ} (he : 0 ≤ ε) :
    ((num a b / den a b : ℚ) : ℝ) ≤ ε ↔ test ε (lift a) (lift b) ≤ 0 := by
  have hn : ((num a b : ℚ) : ℝ) = num (lift a) (lift b) := by simp [num,P,Q,T,L,U,V,lift]
  have hd : ((den a b : ℚ) : ℝ) = den (lift a) (lift b) := by simp [den,P,L,lift]
  have hd0 : 0 ≤ den (lift a) (lift b) :=
    mul_nonneg (sum_nonneg fun x _ => ha (.inl (.inl x))) (sum_nonneg fun i _ => hb (.inl i))
  rw [Rat.cast_div,hn,hd,test,sub_nonpos]
  rcases hd0.eq_or_lt with h|h
  · have hh := global_test F (one_bound F) _ ha _ hb
    simp only [test,← h,zero_mul,sub_zero] at hh
    simp [← h,he,hh]
  · rw [div_le_iff₀ h,mul_comm ε]

variable [DecidableEq X] [DecidableEq I]

/-- Incidence-only rational score with explicit processing orders. -/
def scores (F : I → X → Y) (js : List (AR X I Y)) (ks : List (BR X I)) : Finset ℚ :=
  ((rays (ar F) js) ×ˢ (rays (br F) ks)).image (fun z => num z.1 z.2 / den z.1 z.2)

def priceOn (F : I → X → Y) (js : List (AR X I Y)) (ks : List (BR X I)) : ℚ :=
  (insert 0 (scores F js ks)).max' (insert_nonempty _ _)

/-- The exact threshold for all real law pairs, for any exhaustive row orders. -/
theorem priceOn_iff (F : I → X → Y) (js : List (AR X I Y)) (ks : List (BR X I))
    (hj : ∀ j, j ∈ js) (hk : ∀ k, k ∈ ks) (ε : ℝ) :
    (priceOn F js ks : ℝ) ≤ ε ↔ 0 ≤ ε ∧ GlobalBound F ε := by
  have left := fun {x} (hx : x ∈ rays (ar F) js) =>
    ray_ok _ _ (ar_lin F) (ar_cast F) js hj hx
  have right := fun {y} (hy : y ∈ rays (br F) ks) =>
    ray_ok _ _ (br_lin F) (br_cast F) ks hk hy
  constructor
  · intro h
    have bound (z : ℚ) (hz : z ∈ insert 0 (scores F js ks)) : (z : ℝ) ≤ ε := by
      have hz' : z ≤ priceOn F js ks := le_max' _ _ hz
      exact le_trans (by exact_mod_cast hz') h
    have he : 0 ≤ ε := by simpa using bound 0 (mem_insert_self _ _)
    refine ⟨he,test_global F ?_⟩
    intro a ha b hb
    refine (ray_test _ _ (ar_lin F) (ar_cast F) js _ (left_lin ε b)).mpr ?_ a (fun j _ => ha j)
    intro x hx
    refine (ray_test _ _ (br_lin F) (br_cast F) ks _ (right_lin ε (lift x))).mpr ?_ b
      (fun j _ => hb j)
    intro y hy
    apply (quotient F (left hx) (right hy) he).mp
    exact bound _ (mem_insert.mpr (.inr (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)))
  · rintro ⟨he,h⟩
    have hm : priceOn F js ks ∈ insert 0 (scores F js ks) := max'_mem _ _
    rcases mem_insert.mp hm with hz|hz
    · simpa [hz] using he
    · obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      rw [← e]
      exact (quotient F (left hx) (right hy) he).mpr
        (global_test F h _ (left hx) _ (right hy))

noncomputable def price (F : I → X → Y) : ℚ := priceOn F univ.toList univ.toList

theorem price_iff (F : I → X → Y) (ε : ℝ) :
    (price F : ℝ) ≤ ε ↔ 0 ≤ ε ∧ GlobalBound F ε :=
  priceOn_iff F _ _ (by simp) (by simp) ε

theorem sharp (F : I → X → Y) [Nonempty I] [Nonempty X] (ε : ℝ) :
    GlobalBound F ε ↔ (price F : ℝ) ≤ ε := by
  rw [price_iff]
  refine ⟨fun h => ⟨?_,h⟩,And.right⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i⟩ := ‹Nonempty I›
  let p : X → ℝ := fun y => if y = x then 1 else 0
  have hp : Law p := ⟨by intro y; unfold p; split <;> norm_num,by simp [p]⟩
  obtain ⟨w,hw,hw'⟩ := h p p hp hp
  exact (((report_optimum (F i) hp hp).2 w hw).1).trans (hw' i)


/-- Every partition induced by F also occurs in G, possibly with different labels. -/
def Included {D Z : Type*} (F : I → X → Y) (G : D → X → Z) : Prop :=
  ∀ i, ∃ j, ∀ x y, F i x = F i y ↔ G j x = G j y

variable {D Z : Type*} [Fintype D] [Fintype Z] [DecidableEq D] [DecidableEq Z]

theorem price_mono {F : I → X → Y} {G : D → X → Z} (h : Included F G) :
    price F ≤ price G := by
  have hg := (price_iff G (price G)).mp le_rfl
  suffices hle : (price F : ℝ) ≤ price G by exact_mod_cast hle
  apply (price_iff F _).mpr
  refine ⟨hg.1,?_⟩
  intro p q hp hq
  obtain ⟨w,hw,hw'⟩ := hg.2 p q hp hq
  refine ⟨w,hw,?_⟩
  intro i
  obtain ⟨j,hj⟩ := h i
  have same (z : X → X → ℝ) : agreement (F i) z = agreement (G j) z := by
    unfold agreement
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases e : F i x = F i y
    · simp [e,(hj x y).mp e]
    · simp [e,mt (hj x y).mpr e]
  obtain ⟨z,hz,hz'⟩ := (report_optimum (F i) hp hq).1
  have h0 := ((report_optimum (G j) hp hq).2 z hz).1
  have h1 := hw' j
  unfold gap at hz' h0 h1 ⊢
  rw [same] at hz' ⊢
  linarith

/-- Repeated reports, unused labels and relabellings leave the invariant unchanged. -/
theorem price_congr {F : I → X → Y} {G : D → X → Z}
    (h : Included F G) (k : Included G F) : price F = price G :=
  le_antisymm (price_mono h) (price_mono k)

theorem order_independent (F : I → X → Y) (js : List (AR X I Y)) (ks : List (BR X I))
    (hj : ∀ j, j ∈ js) (hk : ∀ k, k ∈ ks) : priceOn F js ks = price F := by
  have e (ε : ℝ) : (priceOn F js ks : ℝ) ≤ ε ↔ (price F : ℝ) ≤ ε :=
    (priceOn_iff F js ks hj hk ε).trans (price_iff F ε).symm
  have h : (priceOn F js ks : ℝ) = price F :=
    le_antisymm ((e _).mpr le_rfl) ((e _).mp le_rfl)
  exact_mod_cast h

#print axioms ray_test
#print axioms ray_ok
#print axioms priceOn_iff
#print axioms price_iff
#print axioms sharp
#print axioms price_mono
#print axioms price_congr
#print axioms order_independent
end FinitePrice
