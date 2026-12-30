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


/-! ### Rational least favourable experiments -/

omit [DecidableEq X] [DecidableEq Y] in
private theorem avg_loss (f : X → Y) (p q : X → ℝ) (w : X × X → ℝ) (hw : Law w) :
    (∑ z, w z * pairLoss f p q z.1 z.2) = gap f p q (fun x y => w (x,y)) := by
  simp only [pairLoss,mul_sub,sum_sub_distrib,← sum_mul,hw.2,one_mul]
  rw [gap, agreement, Fintype.sum_prod_type]
  simp [mul_ite]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq I] in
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

omit [DecidableEq X] [DecidableEq Y] in
private theorem law_marginal (f : X → Y) {p : X → ℝ} (hp : Law p) : Law (marginal f p) := by
  refine ⟨fun z => sum_nonneg fun x _ => hp.1 x, ?_⟩
  classical
  unfold marginal fiber
  simp_rw [sum_filter]
  rw [sum_comm]
  simpa using hp.2

/-- A positive price is attained against a single rational pair and a single
weight vector. The lower certificate holds against every real transport. -/
theorem rational_adversary (F : I → X → Y) (hpos : 0 < price F) :
    ∃ r t : X → ℚ, Law (lift r) ∧ Law (lift t) ∧
      ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ 0 < ∑ i, l i ∧
        ∀ w, Transport (lift r) (lift t) w →
          (∑ i, l i) * (price F : ℝ) ≤ ∑ i, l i * gap (F i) (lift r) (lift t) w := by
  have hm0 : priceOn F univ.toList univ.toList ∈ insert 0 (scores F univ.toList univ.toList) := max'_mem _ (insert_nonempty _ _)
  change price F ∈ insert 0 (scores F univ.toList univ.toList) at hm0
  obtain ⟨⟨x,y⟩,hxy,e⟩ := mem_image.mp ((mem_insert.mp hm0).resolve_left hpos.ne')
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  let a := lift x
  let b := lift y
  have ha : ∀ j, 0 ≤ ar F j a :=
    ray_ok _ _ (ar_lin F) (ar_cast F) univ.toList (by simp) hx
  have hb : ∀ j, 0 ≤ br F j b :=
    ray_ok _ _ (br_lin F) (br_cast F) univ.toList (by simp) hy
  change num x y / den x y = price F at e
  have hratio : num a b / den a b = (price F : ℝ) := by
    rw [← e]
    simp [num,den,a,b,P,Q,T,L,U,V,lift]
  have hdne : den a b ≠ 0 := by
    intro hd
    rw [hd,div_zero] at hratio
    exact (show (0 : ℝ) < price F by exact_mod_cast hpos).ne hratio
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
  have hm : 0 < m := lt_of_le_of_ne (sum_nonneg fun i _ => hp i)
    (fun h => hdne (show m * (∑ i, L b i) = 0 by rw [← h,zero_mul]))
  have hwgt : 0 < ∑ i, L b i := lt_of_le_of_ne (sum_nonneg fun i _ => hl i)
    (fun h => hdne (show m * (∑ i, L b i) = 0 by rw [← h,mul_zero]))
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
  let r := fun i => P x i / ∑ j, P x j
  let t := fun i => Q x i / ∑ j, P x j
  have er : lift r = p := by ext i; simp [lift,r,p,m,P,a]
  have et : lift t = q := by ext i; simp [lift,t,q,m,P,Q,a]
  refine ⟨r,t,er.symm ▸ hp',et.symm ▸ hq',L b,hl,hwgt,?_⟩
  rw [er,et]
  intro w hw
  have hd := weighted_lift F hp' hw (L b) (fun x => U b x + s) (V b) hu
  simp only [mul_add,sum_add_distrib,← sum_mul,hp'.2,one_mul] at hd
  have hd' := mul_le_mul_of_nonneg_left hd hm.le
  rw [mul_add,mul_add,scale_sum (P a) (U b) hm,scale_sum (Q a) (V b) hm] at hd'
  have he := (div_eq_iff hdne).mp hratio
  change _ = (price F : ℝ) * (m * ∑ i, L b i) at he
  unfold num at he
  apply le_of_mul_le_mul_left _ hm
  linarith only [ht,hd',he]

theorem worst_pair (F : I → X → Y) (hpos : 0 < price F) :
    ∃ r t : X → ℚ, Law (lift r) ∧ Law (lift t) ∧
      ∀ ε : ℝ, Within F (lift r) (lift t) ε ↔ (price F : ℝ) ≤ ε := by
  obtain ⟨r,t,hp,hq,l,hl,hL,h⟩ := rational_adversary F hpos
  refine ⟨r,t,hp,hq,fun ε => ⟨?_,?_⟩⟩
  · rintro ⟨w,hw,hw'⟩
    apply le_of_mul_le_mul_left _ hL
    refine (h w hw).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw' i) (hl i)
  · intro he
    exact ((price_iff F ε).mp he).2 _ _ hp hq


section Rigidity
open scoped Classical
omit [DecidableEq X] [DecidableEq Y] [DecidableEq I]

private theorem point_eq {D : Type*} [Fintype D] {f g : D → ℝ}
    (hle : ∀ i, f i ≤ g i) (he : ∑ i, f i = ∑ i, g i) (i : D) : f i = g i := by
  refine (hle i).eq_or_lt.resolve_right fun h => ?_
  exact (sum_lt_sum (fun j _ => hle j) ⟨i,mem_univ _,h⟩).ne he

private theorem balanced {p q : X → ℝ} (hp : Law p) (hq : Law q) (f : X → Y)
    (h : 1 ≤ attainable f p q) : marginal f p = marginal f q := by
  let t := fun z => min (marginal f p z) (marginal f q z)
  have a : ∀ z, t z ≤ marginal f p z := fun z => min_le_left _ _
  have b : ∀ z, t z ≤ marginal f q z := fun z => min_le_right _ _
  have e : ∑ z, t z = 1 :=
    le_antisymm ((sum_le_sum fun z _ => a z).trans_eq (law_marginal f hp).2) h
  exact funext fun z => (point_eq a (e.trans (law_marginal f hp).2.symm) z).symm.trans
    (point_eq b (e.trans (law_marginal f hq).2.symm) z)

private theorem rigid_weights [Nontrivial I] (F : I → X → Y)
    {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (l : I → ℝ) (hl : ∀ i, 0 ≤ l i) (hL : 0 < ∑ i, l i)
    (h : ∀ w, Transport p q w →
      (∑ i, l i) * (1 - 1 / (Fintype.card I : ℝ)) ≤ ∑ i, l i * gap (F i) p q w) :
    ∀ j w, Transport p q w → gap (F j) p q w = 0 →
      ∀ i, i ≠ j → gap (F i) p q w = 1 := by
  classical
  let m := (∑ i, l i) / (Fintype.card I : ℝ)
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  have hm : 0 < m := div_pos hL hn
  have hsum : ∑ _ : I, m = ∑ i, l i := by
    unfold m
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn.ne']
  have lo (w) (hw : Transport p q w) :
      (∑ i, l i) - m ≤ ∑ i, l i * gap (F i) p q w := by
    simpa [m,mul_sub,div_eq_mul_inv] using h w hw
  have up (j : I) (w) (hw : Transport p q w) (hz : gap (F j) p q w = 0) (i : I) :
      l i * gap (F i) p q w ≤ l i - (if i = j then l j else 0) := by
    by_cases e : i = j
    · subst i; simp [hz]
    · simp only [ite_eq_right e,sub_zero]
      exact mul_le_of_le_one_right (hl i) (((report_optimum (F i) hp hq).2 w hw).2)
  have le (j : I) : l j ≤ m := by
    obtain ⟨w,hw,hz⟩ := (report_optimum (F j) hp hq).1
    have he := (lo w hw).trans (sum_le_sum (s := univ) fun i _ => up j w hw hz i)
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] at he
    linarith
  have equal := point_eq (g := fun _ => m) le hsum.symm
  intro j w hw hz i hij
  have hu := up j w hw hz
  have he := point_eq hu (le_antisymm (sum_le_sum fun k _ => hu k) (by
    simp only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,equal j]
    exact lo w hw)) i
  rw [ite_eq_right hij,sub_zero,equal i] at he
  exact mul_left_cancel₀ hm.ne' (he.trans (mul_one m).symm)

private theorem gap_one {p q : X → ℝ} (hp : Law p) (hq : Law q)
    {w : X → X → ℝ} (hw : Transport p q w) (f : X → Y) (h : gap f p q w = 1) :
    marginal f p = marginal f q ∧ ∀ x y, 0 < w x y → f x ≠ f y := by
  have hn (x y) : 0 ≤ if f x = f y then w x y else 0 := by
    split
    · exact hw.1 x y
    · exact le_rfl
  have hu : attainable f p q ≤ 1 :=
    (sum_le_sum fun z _ => min_le_left (marginal f p z) (marginal f q z)).trans_eq
      (law_marginal f hp).2
  have ha : 0 ≤ agreement f w := sum_nonneg fun x _ => sum_nonneg fun y _ => hn x y
  unfold gap at h
  refine ⟨balanced hp hq f (by linarith),?_⟩
  intro x y hxy he
  have h1 : (if f x = f y then w x y else 0) ≤ agreement f w :=
    (single_le_sum (fun z _ => hn x z) (mem_univ y)).trans
      (single_le_sum (fun i _ => sum_nonneg fun z _ => hn i z) (mem_univ x))
  rw [ite_eq_left he] at h1
  linarith


/-- Conditional independence within matching cells gives positive mass to
every supported pair that agrees on this report. -/
private theorem full_matching {p q : X → ℝ} (hp : Law p) (hq : Law q)
    (f : X → Y) (e : marginal f p = marginal f q) :
    ∃ w, Transport p q w ∧ gap f p q w = 0 ∧
      ∀ x y, 0 < p x → 0 < q y → f x = f y → 0 < w x y := by
  let w := fun x y => if f x = f y then p x * q y / marginal f p (f x) else 0
  have pos (r : X → ℝ) (hr : Law r) (x) : r x ≤ marginal f r (f x) :=
    single_le_sum (fun i _ => hr.1 i) (show x ∈ fiber f (f x) by simp [fiber])
  have rows (x) : ∑ y, w x y = p x := by
    unfold w
    rw [← sum_filter,← sum_div,← mul_sum]
    have ef : univ.filter (fun y => f x = f y) = fiber f (f x) := by
      ext y; simp [fiber,eq_comm]
    rw [ef,e]
    change p x * marginal f q (f x) / marginal f q (f x) = p x
    rcases (hp.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    have ht := hx.trans_le (pos p hp x)
    rw [e] at ht
    exact mul_div_cancel_right₀ _ ht.ne'
  have cols (y) : ∑ x, w x y = q y := by
    have col (x) : w x y = if f x = f y then p x * q y / marginal f p (f y) else 0 := by
      by_cases h : f x = f y <;> simp [w,h]
    simp_rw [col]
    rw [← sum_filter,← sum_div,← sum_mul]
    change marginal f p (f y) * q y / marginal f p (f y) = q y
    rw [e,mul_comm]
    rcases (hq.1 y).eq_or_lt with hy|hy
    · simp [← hy]
    exact mul_div_cancel_right₀ _ (hy.trans_le (pos q hq y)).ne'
  refine ⟨w,⟨?_,rows,cols⟩,?_,?_⟩
  · intro x y
    unfold w
    split
    · exact div_nonneg (mul_nonneg (hp.1 x) (hq.1 y)) ((law_marginal f hp).1 _)
    · exact le_rfl
  · have hw (x y) : (if f x = f y then w x y else 0) = w x y := by
      by_cases h : f x = f y <;> simp [w,h]
    simp only [gap,attainable,e,min_self,agreement,hw,rows,hp.2,(law_marginal f hq).2,sub_self]
  · intro x y hx hy h
    dsimp only [w]
    rw [ite_eq_left h]
    exact div_pos (mul_pos hx hy) (hx.trans_le (pos p hp x))

/-- Equal one-report marginals and at most one match across the two supports. -/
def Trade (F : I → X → Y) (p q : X → ℝ) : Prop :=
  Law p ∧ Law q ∧ (∀ i, marginal (F i) p = marginal (F i) q) ∧
    ∀ x y, 0 < p x → 0 < q y → ∀ i j, F i x = F i y → F j x = F j y → i = j

theorem trade_lower [Nonempty I] (F : I → X → Y) {p q : X → ℝ}
    (ht : Trade F p q) {ε : ℝ} (h : Within F p q ε) :
    1 - 1 / (Fintype.card I : ℝ) ≤ ε := by
  obtain ⟨hp,hq,eq,hs⟩ := ht
  obtain ⟨w,hw,hg⟩ := h
  have opt (i : I) : attainable (F i) p q = 1 := by
    simp only [attainable,eq i,min_self]
    exact (law_marginal _ hq).2
  have localBound (x y : X) :
      (∑ i, if F i x = F i y then w x y else 0) ≤ w x y := by
    rcases (hw.1 x y).eq_or_lt with hz|hz
    · simp [← hz]
    have hx := hz.trans_le
      ((single_le_sum (fun j _ => hw.1 x j) (mem_univ y)).trans_eq (hw.2.1 x))
    have hy := hz.trans_le
      ((single_le_sum (fun i _ => hw.1 i y) (mem_univ _)).trans_eq (hw.2.2 y))
    by_cases hit : ∃ i, F i x = F i y
    · obtain ⟨i,hi⟩ := hit
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      intro j _ hji
      exact ite_eq_right fun hj => hji (hs x y hx hy j i hj hi)
    · push Not at hit
      simp [hit,hz.le]
  have total : ∑ i, agreement (F i) w ≤ 1 := by
    unfold agreement
    rw [sum_comm]
    calc
      _ ≤ ∑ x, p x := by
        apply sum_le_sum
        intro x _
        rw [sum_comm, ← hw.2.1 x]
        exact sum_le_sum fun y _ => localBound x y
      _ = 1 := hp.2
  have hall := sum_le_sum (s := univ) (fun i _ => hg i)
  simp only [gap,opt,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hall
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  apply (sub_le_comm).mpr
  apply (le_div_iff₀ hI).mpr
  nlinarith

end Rigidity

/-- Exact structural criterion for attaining the report-count ceiling. -/
theorem extremal_iff [Nontrivial I] (F : I → X → Y) :
    (price F : ℝ) = 1 - 1 / (Fintype.card I : ℝ) ↔
      ∃ r t : X → ℚ, Trade F (lift r) (lift t) := by
  have hn : (1 : ℝ) < Fintype.card I := by
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial I))
  have hc : 0 < 1 - 1 / (Fintype.card I : ℝ) :=
    sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < Fintype.card I)).mpr (by linarith))
  constructor
  · intro he
    have hp0 : (0 : ℝ) < price F := he.symm ▸ hc
    obtain ⟨r,t,hp,hq,l,hl,hL,h⟩ := rational_adversary F (by exact_mod_cast hp0)
    rw [he] at h
    have hg := rigid_weights F hp hq l hl hL h
    have eq (i : I) : marginal (F i) (lift r) = marginal (F i) (lift t) := by
      obtain ⟨j,hj⟩ := exists_ne i
      obtain ⟨w,hw,hz⟩ := (report_optimum (F j) hp hq).1
      exact (gap_one hp hq hw (F i) (hg j w hw hz i hj.symm)).1
    refine ⟨r,t,hp,hq,eq,?_⟩
    intro x y hx hy i j hi hj
    by_contra hne
    obtain ⟨w,hw,hz,hs⟩ := full_matching hp hq (F j) (eq j)
    exact (gap_one hp hq hw (F i) (hg j w hw hz i hne)).2 x y (hs x y hx hy hj) hi
  · rintro ⟨r,t,ht⟩
    have h := ((price_iff F (price F)).mp le_rfl).2
    exact le_antisymm ((price_iff F _).mpr ⟨hc.le,report_count_bound F⟩)
      (trade_lower F ht (h _ _ ht.1 ht.2.1))


section Size
open scoped Classical
omit [DecidableEq X] [DecidableEq Y] [DecidableEq I]

omit [Fintype I] [Fintype Y] in
theorem Trade.symm {F : I → X → Y} {p q : X → ℝ} (h : Trade F p q) : Trade F q p :=
  ⟨h.2.1,h.1,fun i => (h.2.2.1 i).symm,fun x y hx hy i j hi hj =>
    h.2.2.2 y x hy hx i j hi.symm hj.symm⟩

omit [Fintype Y] in
/-- Matching a positive atom in each report consumes disjoint portions of
the opposite law. -/
theorem Trade.atom_bound {F : I → X → Y} {p q : X → ℝ} (h : Trade F p q) (x : X) :
    (Fintype.card I : ℝ) * p x ≤ 1 := by
  rcases (h.1.1 x).eq_or_lt with hz|hx
  · simp [← hz]
  have one (y : X) : (∑ i, if F i y = F i x then q y else 0) ≤ q y := by
    rcases (h.2.1.1 y).eq_or_lt with hy|hy
    · simp [← hy]
    by_cases hit : ∃ i, F i y = F i x
    · obtain ⟨i,hi⟩ := hit
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      intro j _ hji
      exact ite_eq_right fun hj => hji (h.2.2.2 x y hx hy j i hj.symm hi.symm)
    · push Not at hit
      simp [hit,hy.le]
  calc
    _ = ∑ _ : I, p x := by simp
    _ ≤ ∑ i, marginal (F i) q (F i x) := by
      apply sum_le_sum
      intro i _
      rw [← h.2.2.1 i]
      exact single_le_sum (fun j _ => h.1.1 j) (show x ∈ fiber (F i) (F i x) by simp [fiber])
    _ ≤ ∑ y, q y := by
      unfold marginal fiber
      simp_rw [sum_filter]
      rw [sum_comm]
      exact sum_le_sum fun y _ => one y
    _ = 1 := h.2.1.2

omit [Fintype Y] in
theorem Trade.combined [Nontrivial I] {F : I → X → Y} {p q : X → ℝ}
    (h : Trade F p q) (x : X) : (Fintype.card I : ℝ) * (p x + q x) ≤ 1 := by
  rcases (h.1.1 x).eq_or_lt with hp|hp
  · rw [← hp,zero_add]; exact h.symm.atom_bound x
  rcases (h.2.1.1 x).eq_or_lt with hq|hq
  · rw [← hq,add_zero]; exact h.atom_bound x
  obtain ⟨i,j,hij⟩ := exists_pair_ne I
  exact (hij (h.2.2.2 x x hp hq i j rfl rfl)).elim

omit [Fintype Y] in
/-- At minimum size every state carries exactly one full atom across the two laws. -/
theorem Trade.tight [Nontrivial I] {F : I → X → Y} {p q : X → ℝ}
    (h : Trade F p q) (hs : Fintype.card X = 2 * Fintype.card I) (x : X) :
    (Fintype.card I : ℝ) * (p x + q x) = 1 := by
  refine point_eq (g := fun _ => 1) h.combined ?_ x
  rw [← mul_sum,sum_add_distrib,h.1.2,h.2.1.2,sum_const,card_univ,hs,nsmul_eq_mul]
  push_cast
  ring

end Size

/-- Sharp minimum size of a state space supporting the full loss. -/
theorem extremal_size [Nontrivial I] (F : I → X → Y)
    (he : (price F : ℝ) = 1 - 1 / (Fintype.card I : ℝ)) :
    2 * Fintype.card I ≤ Fintype.card X := by
  obtain ⟨r,t,h⟩ := (extremal_iff F).mp he
  have hu := sum_le_sum (s := univ) fun x _ => h.combined x
  rw [← mul_sum,sum_add_distrib,h.1.2,h.2.1.2,sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
  have h' : 2 * (Fintype.card I : ℝ) ≤ Fintype.card X := by linarith
  exact_mod_cast h'

def cyclicReports (n : ℕ) [NeZero n] (i : Fin n) (x : Bool × Fin n) :=
  if x.1 then i + x.2 else x.2

theorem cyclic_extremal (n : ℕ) [NeZero n] :
    Fintype.card (Bool × Fin n) = 2 * n ∧
      (price (cyclicReports n) : ℝ) = 1 - 1 / (n : ℝ) := by
  refine ⟨by simp,?_⟩
  have hu := (sharp (cyclicReports n) _).mp (report_count_bound (cyclicReports n))
  rw [Fintype.card_fin] at hu
  refine le_antisymm hu ?_
  have hg := ((price_iff (cyclicReports n) _).mp le_rfl).2
  suffices h : 1 - 1 / (Fintype.card (Fin n) : ℝ) ≤ price (cyclicReports n) by
    simpa using h
  apply sparse_agreement_bound (cyclicReports n) (fun i : Fin n => i)
    (fun y => (false,y)) (fun y => (true,y)) _ _ _ hg
  · intro j; exact ⟨Equiv.refl _,fun _ => rfl⟩
  · intro j; exact ⟨Equiv.addLeft j,fun _ => rfl⟩
  · intro y z i j hi hj
    change y = i + z at hi
    change y = j + z at hj
    exact add_right_cancel (hi.symm.trans hj)


/-! ### Minimum extremizers as Latin squares -/

section Latin
open scoped Classical
omit [DecidableEq X] [DecidableEq I] [DecidableEq Y]

/-- Rows are reports, columns are left states, entries are right states.
The last equivalence specifies the actual matching cells, allowing unused labels. -/
def Latin (F : I → X → Y) : Prop :=
  ∃ (u v : I → X) (s : I → I → I),
    Function.Injective u ∧ Function.Injective v ∧ (∀ a b, u a ≠ v b) ∧
    (∀ x, (∃ a, u a = x) ∨ ∃ b, v b = x) ∧
    (∀ i, Function.Bijective (s i)) ∧ (∀ a, Function.Bijective fun i => s i a) ∧
    ∀ i a b, F i (u a) = F i (v b) ↔ s i a = b

omit [Fintype Y] in
private theorem enumerate_side [Nontrivial I] {F : I → X → Y} {p q : X → ℝ}
    (h : Trade F p q) (hs : Fintype.card X = 2 * Fintype.card I) :
    ∃ u : I → X, Function.Injective u ∧ ∀ x, (∃ a, u a = x) ↔ 0 < p x := by
  let A := univ.filter fun x => 0 < p x
  have eq (x) : (Fintype.card I : ℝ) * p x = if 0 < p x then 1 else 0 := by
    rcases (h.1.1 x).eq_or_lt with hx|hx
    · simp [← hx]
    rw [ite_eq_left hx]
    have hz : q x = 0 := by
      rcases (h.2.1.1 x).eq_or_lt with hy|hy
      · exact hy.symm
      obtain ⟨i,j,hij⟩ := exists_pair_ne I
      exact (hij (h.2.2.2 x x hx hy i j rfl rfl)).elim
    simpa [hz] using h.tight hs x
  have hc : Fintype.card I = Fintype.card ↥A := by
    have he := congrArg (fun f : X → ℝ => ∑ x, f x) (funext eq)
    rw [← mul_sum,h.1.2,mul_one,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at he
    rw [Fintype.card_coe]
    exact_mod_cast he
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    exact (mem_filter.mp (e i).property).2
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact ⟨i,congrArg Subtype.val hi⟩

omit [Fintype Y] [Fintype I] in
private theorem partner {F : I → X → Y} {p q : X → ℝ} (h : Trade F p q)
    (x : X) (hx : 0 < p x) (i : I) : ∃ y, 0 < q y ∧ F i x = F i y := by
  have he : p x ≤ marginal (F i) p (F i x) :=
    single_le_sum (fun j _ => h.1.1 j) (show x ∈ fiber (F i) (F i x) by simp [fiber])
  rw [h.2.2.1 i] at he
  by_contra! hn
  apply (hx.trans_le he).not_ge
  apply sum_nonpos
  intro y hy
  exact le_of_not_gt fun hq => hn y hq (mem_filter.mp hy).2.symm

omit [Fintype Y] in
theorem Trade.latin [Nontrivial I] {F : I → X → Y} {p q : X → ℝ}
    (h : Trade F p q) (hs : Fintype.card X = 2 * Fintype.card I) : Latin F := by
  obtain ⟨u,hu,eu⟩ := enumerate_side h hs
  obtain ⟨v,hv,ev⟩ := enumerate_side h.symm hs
  have pu (a) := (eu _).mp ⟨a,rfl⟩
  have qv (b) := (ev _).mp ⟨b,rfl⟩
  have ex (i a : I) : ∃ b, F i (u a) = F i (v b) := by
    obtain ⟨y,hy,he⟩ := partner h _ (pu a) i
    obtain ⟨b,rfl⟩ := (ev y).mpr hy
    exact ⟨b,he⟩
  let s := fun i a => (ex i a).choose
  have hit (i a) : F i (u a) = F i (v (s i a)) := (ex i a).choose_spec
  have col (a) : Function.Bijective fun i => s i a := by
    apply Finite.injective_iff_bijective.mp
    intro i j he
    change s i a = s j a at he
    exact h.2.2.2 _ _ (pu a) (qv (s j a)) i j (he ▸ hit i a) (hit j a)
  have iffhit (i a b) : F i (u a) = F i (v b) ↔ s i a = b := by
    refine ⟨fun hab => ?_,fun e => e ▸ hit i a⟩
    obtain ⟨j,hj⟩ := (col a).2 b
    change s j a = b at hj
    have e := h.2.2.2 _ _ (pu a) (qv b) i j hab (hj ▸ hit j a)
    exact e.symm ▸ hj
  refine ⟨u,v,s,hu,hv,?_,?_,?_,col,iffhit⟩
  · intro a b e
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    exact hij (h.2.2.2 _ _ (pu a) (qv b) i j (congrArg _ e) (congrArg _ e))
  · intro x
    rw [eu,ev]
    by_contra! hn
    have h0 := h.tight hs x
    rw [le_antisymm hn.1 (h.1.1 x),le_antisymm hn.2 (h.2.1.1 x)] at h0
    norm_num at h0
  · intro i
    apply Finite.surjective_iff_bijective.mp
    intro b
    obtain ⟨x,hx,he⟩ := partner h.symm _ (qv b) i
    obtain ⟨a,rfl⟩ := (eu x).mpr hx
    exact ⟨a,(iffhit i a b).mp he.symm⟩

omit [Fintype Y] in
private theorem spread_law [Nonempty I] (u : I → X) : Law (spread u) := by
  constructor
  · intro x
    apply sum_nonneg
    intro y _
    split <;> positivity
  · unfold spread
    rw [sum_comm]
    have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
    simp [hn]

omit [Fintype Y] in
private theorem square_trade [Nonempty I] {F : I → X → Y} (u v : I → X) (s : I → I → I)
    (row : ∀ i, Function.Bijective (s i)) (col : ∀ a, Function.Bijective fun i => s i a)
    (hit : ∀ i a b, F i (u a) = F i (v b) ↔ s i a = b) :
    Trade F (spread u) (spread v) := by
  refine ⟨spread_law u,spread_law v,?_,?_⟩
  · intro i
    ext z
    unfold marginal spread
    rw [sum_comm]
    conv => rhs; rw [sum_comm]
    apply Fintype.sum_equiv (Equiv.ofBijective (s i) (row i))
    intro a
    have e := (hit i a (s i a)).mpr rfl
    simp [fiber,Equiv.ofBijective_apply,e]
  · have supp (g : I → X) (x) (hx : 0 < spread g x) : ∃ a, g a = x := by
      by_contra! hn
      simp [spread,hn] at hx
    intro x y hx hy i j hi hj
    obtain ⟨a,rfl⟩ := supp u x hx
    obtain ⟨b,rfl⟩ := supp v y hy
    exact (col a).1 (((hit i a b).mp hi).trans ((hit j a b).mp hj).symm)

omit [Fintype Y] in
theorem Latin.trade [Nonempty I] {F : I → X → Y} (h : Latin F) :
    ∃ p q, Trade F p q := by
  obtain ⟨u,v,s,_,_,_,_,row,col,hit⟩ := h
  exact ⟨_,_,square_trade u v s row col hit⟩

end Latin

theorem latin_iff [Nontrivial I] (F : I → X → Y)
    (hs : Fintype.card X = 2 * Fintype.card I) :
    (price F : ℝ) = 1 - 1 / (Fintype.card I : ℝ) ↔ Latin F := by
  constructor
  · intro he
    obtain ⟨_,_,h⟩ := (extremal_iff F).mp he
    exact h.latin hs
  · intro hl
    obtain ⟨p,q,h⟩ := hl.trade
    have hg := ((price_iff F (price F)).mp le_rfl).2
    let : Nonempty X := Fintype.card_pos_iff.mp (by rw [hs]; exact Nat.mul_pos (by decide) Fintype.card_pos)
    exact le_antisymm ((sharp F _).mp (report_count_bound F))
      (trade_lower F h (hg _ _ h.1 h.2.1))


section Stability
open scoped Classical
omit [DecidableEq X] [DecidableEq I] [DecidableEq Y]

/-- A lower certificate for the loss of a given pair. -/
def Challenges (F : I → X → Y) (p q : X → ℝ) (r : ℝ) : Prop :=
  ∃ l : I → ℝ, (∀ i, 0 ≤ l i) ∧ 0 < ∑ i, l i ∧
    ∀ w, Transport p q w → (∑ i, l i) * r ≤ ∑ i, l i * gap (F i) p q w

private theorem tv_eq (f : X → Y) {p q : X → ℝ} (hp : Law p) (hq : Law q) :
    variation (marginal f p - marginal f q) = 1 - attainable f p q := by
  let u := marginal f p
  let v := marginal f q
  have h (x : Y) : |(u - v) x| = u x + v x - 2 * min (u x) (v x) := by
    rw [Pi.sub_apply]
    rcases le_total (u x) (v x) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e), min_eq_left e]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr e), min_eq_right e]; ring
  change (∑ x, |(u - v) x|) / 2 = 1 - ∑ x, min (u x) (v x)
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,(law_marginal f hp).2,(law_marginal f hq).2]
  ring

omit [Fintype X] [Fintype Y] in
private theorem tangent_bound [Nontrivial I] (A l : I → ℝ) (r : ℝ)
    (ha : ∀ i, A i ≤ 1) (hl : ∀ i, 0 ≤ l i) (hL : 0 < ∑ i, l i)
    (hr : (Fintype.card I - 2 : ℝ) < (Fintype.card I - 1 : ℝ) * r)
    (h : ∀ i, l i * A i ≤ (∑ j, l j * A j) - (∑ j, l j) * r) :
    (Fintype.card I : ℝ)^2 * r ≤ (Fintype.card I - 1 : ℝ) * ∑ i, A i := by
  let n : ℝ := Fintype.card I
  let L := ∑ i, l i
  let T := ∑ i, l i * A i
  let M := T - L * r
  let a := (∑ i, A i) / n
  have hn : 1 < n := by
    unfold n
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial I))
  have hn2 : 2 ≤ n := by
    have h2 : 2 ≤ Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
    unfold n
    exact_mod_cast h2
  have hn0 : 0 < n := by linarith
  have ea : n * a = ∑ i, A i := mul_div_cancel₀ _ hn0.ne'
  have a1 : a ≤ 1 := by
    have h1 := sum_le_sum (s := univ) fun i _ => ha i
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at h1
    exact (div_le_iff₀ hn0).mpr (by rw [one_mul]; exact h1)
  change n - 2 < (n - 1) * r at hr
  change 0 < L at hL
  change ∀ i, l i * A i ≤ M at h
  have large (i : I) : n - 2 < (n - 1) * A i := by
    have h1 : T ≤ L - l i * (1 - A i) := by
      have ht (j : I) : l j * A j ≤ l j - if j = i then l i * (1 - A i) else 0 := by
        by_cases e : j = i
        · subst j; rw [ite_eq_left (rfl : i = i)]; linarith
        · rw [ite_eq_right e,sub_zero]
          exact mul_le_of_le_one_right (hl j) (ha j)
      simpa only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] using
        sum_le_sum (s := univ) fun j _ => ht j
    have h2 : T ≤ n * M - (M - l i * A i) := by
      have ht (j : I) : l j * A j ≤ M - if j = i then M - l i * A i else 0 := by
        by_cases e : j = i
        · subst j; rw [ite_eq_left (rfl : i = i)]; linarith
        · rw [ite_eq_right e,sub_zero]; exact h j
      simpa only [sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
        using sum_le_sum (s := univ) fun j _ => ht j
    unfold M at h2
    by_contra! hh
    linarith only [h2,mul_lt_mul_of_pos_left hr hL,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hn2),mul_le_mul_of_nonneg_left hh (hl i)]
  have ap : 0 < a := by
    apply div_pos _ hn0
    apply sum_pos _ univ_nonempty
    intro i _
    exact pos_of_mul_pos_right (by linarith [large i] : 0 < (n - 1) * A i) (by linarith)
  let B := fun i => (n - 1) * A i - (n - 2) * a
  have be : ∑ i, B i = n * a := by
    unfold B
    rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← ea]
    change (n - 1) * (n * a) - n * ((n - 2) * a) = n * a
    ring
  have each (i : I) : n * a * (l i * A i) - (n - 1) * a^2 * l i ≤ B i * M := by
    have bp : 0 ≤ B i := sub_nonneg.mpr
      ((mul_le_of_le_one_right (sub_nonneg.mpr hn2) a1).trans (large i).le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) bp)
    unfold B
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hn.le) (hl i)) (sq_nonneg (A i - a))]
  have he := sum_le_sum (s := univ) fun i _ => each i
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,be] at he
  change n * a * T - (n - 1) * a^2 * L ≤ n * a * M at he
  unfold M at he
  change n^2 * r ≤ (n - 1) * ∑ i, A i
  rw [← ea]
  apply le_of_mul_le_mul_left _ (mul_pos ap hL)
  linarith only [mul_le_mul_of_nonneg_left he hn0.le]

/-- Above the (n−1)-report ceiling the unweighted mean TV is at most the
shortfall from the n-report ceiling divided by that ceiling. -/
theorem stability [Nontrivial I] {F : I → X → Y} {p q : X → ℝ} {r : ℝ}
    (hp : Law p) (hq : Law q) (hc : Challenges F p q r)
    (hr : (Fintype.card I - 2 : ℝ) < (Fintype.card I - 1 : ℝ) * r) :
    (Fintype.card I - 1 : ℝ) * (∑ i, variation (marginal (F i) p - marginal (F i) q)) ≤
      (Fintype.card I : ℝ) * (Fintype.card I - 1) - (Fintype.card I : ℝ)^2 * r := by
  obtain ⟨l,hl,hL,h⟩ := hc
  let A := fun i => attainable (F i) p q
  have ha (i) : A i ≤ 1 :=
    (sum_le_sum fun z _ => min_le_left (marginal (F i) p z) (marginal (F i) q z)).trans_eq
      (law_marginal _ hp).2
  have bound (i) : l i * A i ≤ (∑ j, l j * A j) - (∑ j, l j) * r := by
    obtain ⟨w,hw,hz⟩ := (report_optimum (F i) hp hq).1
    have he := h w hw
    simp only [gap,mul_sub,sum_sub_distrib] at he
    have hn (j : I) : 0 ≤ l j * agreement (F j) w := by
      apply mul_nonneg (hl j)
      refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      split
      · exact hw.1 x y
      · exact le_rfl
    have hi := single_le_sum (fun j _ => hn j) (mem_univ i)
    rw [gap,sub_eq_zero] at hz
    unfold A
    rw [← hz] at hi
    linarith
  have ht := tangent_bound A l r ha hl hL hr bound
  simp_rw [fun i => tv_eq (F i) hp hq]
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  unfold A at ht
  linarith

end Stability

theorem near_extremal [Nontrivial I] (F : I → X → Y)
    (hr : (Fintype.card I - 2 : ℝ) < (Fintype.card I - 1 : ℝ) * (price F : ℝ)) :
    ∃ u v : X → ℚ, Law (lift u) ∧ Law (lift v) ∧
      (∀ ε : ℝ, Within F (lift u) (lift v) ε ↔ (price F : ℝ) ≤ ε) ∧
      (Fintype.card I - 1 : ℝ) *
        (∑ i, variation (marginal (F i) (lift u) - marginal (F i) (lift v))) ≤
          (Fintype.card I : ℝ) * (Fintype.card I - 1) - (Fintype.card I : ℝ)^2 * price F := by
  have hn : (2 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast (show 2 ≤ Fintype.card I from Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  have hp0 : (0 : ℝ) < price F := pos_of_mul_pos_right
    ((sub_nonneg.mpr hn).trans_lt hr) (by linarith)
  obtain ⟨u,v,hp,hq,hc⟩ := rational_adversary F (by exact_mod_cast hp0)
  refine ⟨u,v,hp,hq,?_,stability hp hq hc hr⟩
  intro ε
  constructor
  · rintro ⟨w,hw,hw'⟩
    obtain ⟨l,hl,hL,h⟩ := hc
    apply le_of_mul_le_mul_left _ hL
    refine (h w hw).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw' i) (hl i)
  · intro he
    exact ((price_iff F ε).mp he).2 _ _ hp hq


section Dilution
open scoped Classical
omit [DecidableEq X] [DecidableEq I] [DecidableEq Y]

private theorem dilute [Nonempty I] {F : I → X → Y} {p q : X → ℝ}
    (h : Trade F p q) (z : X) (hz : ∀ i y, 0 < q y → F i z ≠ F i y)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ p', (c = 1 → p' = p) ∧ Law p' ∧ (∀ i, attainable (F i) p' q = c) ∧
      Challenges F p' q (c * (1 - 1 / (Fintype.card I : ℝ))) := by
  let r := fun x => c * p x + if z = x then 1 - c else 0
  have hr : Law r := by
    constructor
    · intro x
      refine add_nonneg (mul_nonneg hc (h.1.1 x)) ?_
      split
      · exact sub_nonneg.mpr hc'
      · exact le_rfl
    · simp [r,sum_add_distrib,← mul_sum,h.1.2]
  have opt (i) : attainable (F i) r q = c := by
    have aux (b) : min (marginal (F i) r b) (marginal (F i) q b) =
        c * marginal (F i) q b := by
      by_cases e : F i z = b
      · have zero : marginal (F i) q b = 0 := by
          apply sum_eq_zero
          intro y hy
          exact le_antisymm (le_of_not_gt fun ht =>
            hz i y ht (e.trans (mem_filter.mp hy).2.symm)) (h.2.1.1 y)
        rw [zero,min_eq_right ((law_marginal (F i) hr).1 b),mul_zero]
      · have diff : marginal (F i) r b = c * marginal (F i) q b := by
          rw [← h.2.2.1 i]
          unfold marginal
          rw [mul_sum]
          apply sum_congr rfl
          intro y hy
          have hne : z ≠ y := fun he => e (he.symm ▸ (mem_filter.mp hy).2)
          simp [r,hne]
        rw [diff,min_eq_left (mul_le_of_le_one_left ((law_marginal (F i) h.2.1).1 b) hc')]
    unfold attainable
    simp_rw [aux]
    rw [← mul_sum,(law_marginal (F i) h.2.1).2,mul_one]
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.card_pos (α := I))
  refine ⟨r,by intro e; ext x; simp [r,e],hr,opt,fun _ => 1,fun _ => zero_le_one,by simpa using hn,?_⟩
  intro w hw
  have localBound (x y : X) :
      (∑ i, if F i x = F i y then w x y else 0) ≤ if z = x then 0 else w x y := by
    rcases (hw.1 x y).eq_or_lt with hw0|hw0
    · simp [← hw0]
    have hx := hw0.trans_le
      ((single_le_sum (fun j _ => hw.1 x j) (mem_univ y)).trans_eq (hw.2.1 x))
    have hy := hw0.trans_le
      ((single_le_sum (fun i _ => hw.1 i y) (mem_univ _)).trans_eq (hw.2.2 y))
    by_cases e : z = x
    · subst x
      simp [fun i => hz i y hy]
    rw [ite_eq_right e]
    have hp : 0 < p x := by
      simp only [r,ite_eq_right e,add_zero] at hx
      exact pos_of_mul_pos_right hx hc
    by_cases hit : ∃ i, F i x = F i y
    · obtain ⟨i,hi⟩ := hit
      rw [sum_eq_single_of_mem i (mem_univ _), ite_eq_left hi]
      intro j _ hji
      exact ite_eq_right fun hj => hji (h.2.2.2 x y hp hy j i hj hi)
    · push Not at hit
      simp [hit,hw0.le]
  have total : ∑ i, agreement (F i) w ≤ c := by
    unfold agreement
    rw [sum_comm]
    calc
      _ ≤ ∑ x, c * p x := by
        apply sum_le_sum
        intro x _
        rw [sum_comm]
        refine (sum_le_sum (s := univ) fun y _ => localBound x y).trans ?_
        by_cases e : z = x
        · simpa only [ite_eq_left e,sum_const_zero] using mul_nonneg hc (h.1.1 x)
        · simp [e,hw.2.1,r]
      _ = c := by rw [← mul_sum,h.1.2,mul_one]
  simp only [gap,opt,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul]
  have hdiv := mul_div_cancel₀ (1 : ℝ) hn.ne'
  linarith only [total,congrArg (fun t => c * t) hdiv]

/-- Sharpness at every scale. The extra state reports a fresh label on every test. -/
theorem stability_sharp (n : ℕ) [NeZero n] (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ (F : Fin n → Option (Bool × Fin n) → Option (Fin n)), ∃ p q, Law p ∧ Law q ∧
      (∀ i, variation (marginal (F i) p - marginal (F i) q) = 1 - c) ∧
      Challenges F p q (c * (1 - 1 / (n : ℝ))) ∧
      ∀ ε : ℝ, Within F p q ε ↔ c * (1 - 1 / (n : ℝ)) ≤ ε := by
  let F := fun i : Fin n => Option.map (cyclicReports n i)
  let u := fun a : Fin n => some (true,a)
  let v := fun a : Fin n => some (false,a)
  have ht : Trade F (spread u) (spread v) := by
    refine square_trade u v (fun i a => i + a) (fun i => (Equiv.addLeft i).bijective)
      (fun a => (Equiv.addRight a).bijective) ?_
    intro i a b
    simp [u,v,F,cyclicReports]
  have hz (i y) (hy : 0 < spread v y) : F i none ≠ F i y := by
    cases y with
    | none => simp [spread,v] at hy
    | some y => simp [F]
  obtain ⟨p,_,hp,opt,hch⟩ := dilute ht none hz c hc hc'
  rw [Fintype.card_fin] at hch
  have hq := ht.2.1
  refine ⟨F,p,spread v,hp,hq,fun i => ?_,hch,fun ε => ⟨?_,?_⟩⟩
  · rw [tv_eq _ hp hq,opt]
  · rintro ⟨w,hw,hw'⟩
    obtain ⟨l,hl,hL,H⟩ := hch
    apply le_of_mul_le_mul_left _ hL
    refine (H w hw).trans ?_
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hw' i) (hl i)
  · intro he
    apply (global_duality F p (spread v) ε).mpr
    intro l hl
    obtain ⟨j,_,hj⟩ := exists_max_image univ l univ_nonempty
    obtain ⟨w,hw,hw0⟩ := (report_optimum (F j) hp hq).1
    refine ⟨w,hw,?_⟩
    have hu (i) : l i * gap (F i) p (spread v) w ≤ l i * c - if i = j then l j * c else 0 := by
      by_cases e : i = j
      · subst i; simp [hw0]
      rw [ite_eq_right e,sub_zero]
      apply mul_le_mul_of_nonneg_left _ (hl i)
      rw [gap,opt]
      apply sub_le_self
      refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      split
      · exact hw.1 x y
      · exact le_rfl
    have hm := sum_le_sum (s := univ) fun i hi => hj i hi
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hm
    refine (sum_le_sum (s := univ) fun i _ => hu i).trans ?_
    rw [sum_sub_distrib,← sum_mul,sum_ite_eq',ite_eq_left (mem_univ j)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sum_nonneg fun i _ => hl i))
    have hm' := (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : (0 : ℝ) < n)).mpr
      (show (∑ i, l i) ≤ l j * n by rw [mul_comm]; exact hm)
    simp only [div_eq_mul_inv] at hm' ⊢
    linarith only [mul_le_mul_of_nonneg_right hm' hc]
end Dilution


/-- Three reports at the two-report ceiling. The extra report separates the
two sides completely, so the strict hypothesis in stability is essential. -/
theorem boundary_failure :
    ∃ (G : Option (Fin 2) → Option (Bool × Fin 2) → Option (Fin 2)), ∃ p q,
      Law p ∧ Law q ∧ Challenges G p q (1/2) ∧
      (∑ i, variation (marginal (G i) p - marginal (G i) q)) = 1 := by
  let F := fun i : Fin 2 => Option.map (cyclicReports 2 i)
  let u := fun a : Fin 2 => some (true,a)
  let v := fun a : Fin 2 => some (false,a)
  have ht : Trade F (spread u) (spread v) := by
    refine square_trade u v (fun i a => i + a) (fun i => (Equiv.addLeft i).bijective)
      (fun a => (Equiv.addRight a).bijective) ?_
    intro i a b
    simp [u,v,F,cyclicReports]
  let p := spread u
  let q := spread v
  let f : Option (Bool × Fin 2) → Option (Fin 2) := fun x =>
    if 0 < p x then some 0 else none
  let G : Option (Fin 2) → Option (Bool × Fin 2) → Option (Fin 2) :=
    fun i => i.elim f F
  have hd (x) (hx : 0 < p x) : q x = 0 := by
    rcases (ht.2.1.1 x).eq_or_lt with hy|hy
    · exact hy.symm
    exact (zero_ne_one (ht.2.2.2 x x hx hy 0 1 rfl rfl)).elim
  have sep : attainable f p q = 0 := by
    apply sum_eq_zero
    intro y _
    by_cases e : y = some 0
    · have eq : marginal f q y = 0 := by
        apply sum_eq_zero
        intro x hx
        have he : f x = some 0 := (show f x = y by simpa [fiber] using hx).trans e
        by_cases h : 0 < p x
        · exact hd x h
        · simp [f,h] at he
      rw [eq,min_eq_right ((law_marginal f ht.1).1 _)]
    · have eq : marginal f p y = 0 := by
        apply sum_eq_zero
        intro x hx
        apply le_antisymm _ (ht.1.1 x)
        apply le_of_not_gt
        intro hp
        change 0 < p x at hp
        exact e ((show f x = y by simpa [fiber] using hx).symm.trans (by simp [f,hp]))
      rw [eq,min_eq_left ((law_marginal f ht.2.1).1 _)]
  have opt (i) : attainable (F i) p q = 1 := by
    unfold p q attainable
    simp only [ht.2.2.1 i,min_self]
    exact (law_marginal _ ht.2.1).2
  refine ⟨G,p,q,ht.1,ht.2.1,?_,?_⟩
  · have hz (i y) (hy : 0 < spread v y) : F i none ≠ F i y := by
      cases y with
      | none => simp [spread,v] at hy
      | some y => simp [F]
    obtain ⟨r,er,_,_,hc⟩ := dilute ht none hz 1 zero_le_one le_rfl
    rw [er rfl] at hc
    obtain ⟨l,hl,hL,h⟩ := hc
    let m : Option (Fin 2) → ℝ := fun i => i.elim 0 l
    refine ⟨m,?_,?_,?_⟩
    · intro i
      cases i with
      | none => exact le_rfl
      | some j => exact hl j
    · simpa [m,Fintype.sum_option] using hL
    · intro w hw
      have ht' := h w hw
      norm_num [m,G,Fintype.sum_option,p,q] at ht' ⊢
      exact ht'
  · have hp : Law p := ht.1
    have hq : Law q := ht.2.1
    simp_rw [fun g => tv_eq g hp hq]
    norm_num [G,Fintype.sum_option,sep,opt]


/-! ### Agreement graph edit distance -/

section Edit
open scoped Classical
omit [DecidableEq X] [DecidableEq I] [DecidableEq Y]

omit [Fintype I] [Fintype Y] in
theorem Latin.cell {F : I → X → Y} (h : Latin F) (i : I) (x : X) :
    (fiber (F i) (F i x)).card = 2 := by
  obtain ⟨u,v,s,hu,hv,hd,cover,row,_,hit⟩ := h
  have left (a) : fiber (F i) (F i (u a)) = {u a,v (s i a)} := by
    ext y
    simp only [fiber,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro e
      rcases cover y with ⟨b,rfl⟩|⟨b,rfl⟩
      · have he := (hit i b (s i a)).mp (e.trans ((hit i a _).mpr rfl))
        exact Or.inl (congrArg u ((row i).1 he))
      · exact Or.inr (congrArg v ((hit i a b).mp e.symm).symm)
    · rintro (rfl|rfl)
      · rfl
      · exact ((hit i a _).mpr rfl).symm
  obtain ⟨a,ha⟩ : ∃ a, F i x = F i (u a) := by
    rcases cover x with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact ⟨a,rfl⟩
    · obtain ⟨a,he⟩ := (row i).2 b
      exact ⟨a,((hit i a b).mpr he).symm⟩
  rw [ha,left]
  simp [hd]

def changed {U V : Type*} [DecidableEq U] [DecidableEq V] (f : X → U) (g : X → V) (x : X) :=
  univ.filter fun y => ¬ (f y = f x ↔ g y = g x)

omit [Fintype I] [Fintype Y] in
private theorem mem_changed {U V : Type*} [DecidableEq U] [DecidableEq V]
    (f : X → U) (g : X → V) (x y : X) :
    y ∈ changed f g x ↔ ¬ (f y = f x ↔ g y = g x) := by simp [changed]

/-- Ordered incidences. Each changed unordered edge contributes twice. -/
def rowCost {U V : Type*} [DecidableEq U] [DecidableEq V] (f : X → U) (g : X → V) : ℕ :=
  ∑ x, (changed f g x).card

def edits {U V : Type*} [DecidableEq U] [DecidableEq V] (F : I → X → U) (G : I → X → V) :=
  (∑ i, rowCost (F i) (G i)) / 2

end Edit

omit [Fintype Y] [Fintype I] [DecidableEq X] [DecidableEq I] in
theorem constant_cost {F : I → X → Y} (h : Latin F) (i : I) (c : Y) :
    rowCost (fun _ : X => c) (F i) = Fintype.card X * (Fintype.card X - 2) := by
  classical
  have aux (x : X) :
      changed (fun _ => c) (F i) x = univ \ fiber (F i) (F i x) := by
    ext y
    simp [mem_changed,fiber]
  unfold rowCost
  simp_rw [aux,card_sdiff_of_subset (subset_univ _),h.cell]
  simp

/-- Delete one cyclic matching as a report and replace it with the indiscrete partition. -/
def damaged (m : ℕ) (i : Fin (m+1)) (x : Bool × Fin (m+1)) :=
  if i = Fin.last m then (0 : Fin (m+1)) else cyclicReports (m+1) i x

theorem damaged_price (m : ℕ) [NeZero m] :
    (price (damaged m) : ℝ) = 1 - 1 / (m : ℝ) := by
  have e (i : Fin m) : damaged m i.castSucc = cyclicReports (m+1) i.castSucc := by
    funext x
    simp [damaged]
  apply le_antisymm
  · apply (sharp _ _).mp
    have h := report_count_bound (fun i : Fin m => damaged m i.castSucc)
    rw [Fintype.card_fin] at h
    intro p q hp hq
    obtain ⟨w,hw,hw'⟩ := h p q hp hq
    refine ⟨w,hw,?_⟩
    intro i
    cases i using Fin.lastCases with
    | cast j => exact hw' j
    | last =>
      have hn : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
      have he : agreement (damaged m (Fin.last m)) w = 1 := by
        simp [agreement,damaged,hw.2.1,hp.2]
      have le : attainable (damaged m (Fin.last m)) p q ≤ 1 :=
        (sum_le_sum fun z _ => min_le_left (marginal (damaged m (Fin.last m)) p z)
          (marginal (damaged m (Fin.last m)) q z)).trans_eq (law_marginal _ hp).2
      rw [gap,he]
      exact (sub_nonpos.mpr le).trans (sub_nonneg.mpr (one_div_le_one_div_of_le
        (by norm_num : (0 : ℝ) < 1) hn |>.trans (by norm_num)))
  · have hg := ((price_iff (damaged m) _).mp le_rfl).2
    suffices h : 1 - 1 / (Fintype.card (Fin m) : ℝ) ≤ price (damaged m) by simpa using h
    apply sparse_agreement_bound (damaged m) (fun i : Fin m => i.castSucc)
      (fun y => (false,y)) (fun y => (true,y)) _ _ _ hg
    · intro j; rw [e]; exact ⟨Equiv.refl _,fun _ => rfl⟩
    · intro j; rw [e]; exact ⟨Equiv.addLeft j.castSucc,fun _ => rfl⟩
    · intro y z i j hi hj
      rw [e] at hi hj
      change y = i.castSucc + z at hi
      change y = j.castSucc + z at hj
      exact Fin.castSucc_injective m (add_right_cancel (hi.symm.trans hj))

theorem damaged_distance (m : ℕ) [NeZero m] :
    (∀ G : Fin (m+1) → Bool × Fin (m+1) → Fin (m+1), Latin G →
      2 * (m+1) * m ≤ edits (damaged m) G) ∧
    Latin (cyclicReports (m+1)) ∧
    edits (damaged m) (cyclicReports (m+1)) = 2 * (m+1) * m := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  let : Nontrivial (Fin (m+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have hc := (latin_iff (cyclicReports (m+1)) (by simp)).mp
    (by simpa using (cyclic_extremal (m+1)).2)
  have last (G : Fin (m+1) → Bool × Fin (m+1) → Fin (m+1)) (h : Latin G) :
      rowCost (damaged m (Fin.last m)) (G (Fin.last m)) = 2 * (m+1) * m * 2 := by
    have e : damaged m (Fin.last m) = fun _ => 0 := by funext x; simp [damaged]
    rw [e,constant_cost h]
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    rw [show 2 * (m+1) - 2 = 2*m by omega]
    ring
  refine ⟨?_,hc,?_⟩
  · intro G h
    have hl := single_le_sum (f := fun i => rowCost (damaged m i) (G i))
      (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last m))
    rw [last G h] at hl
    unfold edits
    omega
  · unfold edits
    rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _),last _ hc]
    · omega
    · intro i _ hi
      simp [rowCost,changed,damaged,hi]


/-! ### Finite exact stability profile -/

section Profile
variable [Nontrivial I]

/-- The finite set of admissible repairs, with no prescribed split or labelling. -/
noncomputable def repairs (H : I → X → Y) : Finset (I → X → Y) :=
  univ.filter fun G => price G = price H

omit [Nontrivial I] in
private theorem eligible (H : I → X → Y) : H ∈ repairs H := by simp [repairs]

noncomputable def distance (H F : I → X → Y) : ℕ :=
  ((repairs H).image (edits F)).min' ⟨edits F H,mem_image_of_mem _ (eligible H)⟩

private theorem equivalent (H G : I → X → Y) (hH : Latin H)
    (hs : Fintype.card X = 2 * Fintype.card I) : G ∈ repairs H ↔ Latin G := by
  have e := (latin_iff H hs).mpr hH
  rw [← latin_iff G hs,← e]
  simp [repairs]

theorem best_repair (H F : I → X → Y) (hH : Latin H)
    (hs : Fintype.card X = 2 * Fintype.card I) :
    (∃ G : I → X → Y, Latin G ∧ edits F G = distance H F) ∧
    ∀ G : I → X → Y, Latin G → distance H F ≤ edits F G := by
  have hm : distance H F ∈ (repairs H).image (edits F) := min'_mem _ _
  obtain ⟨G,hg,e⟩ := mem_image.mp hm
  refine ⟨⟨G,(equivalent H G hH hs).mp hg,e⟩,?_⟩
  intro K hk
  exact min'_le _ _ (mem_image_of_mem _ ((equivalent H K hH hs).mpr hk))

/-- Exact worst repair budget at rational price deficit d. -/
noncomputable def profile (H : I → X → Y) (d : ℚ) : ℕ :=
  (insert 0 ((univ.filter fun F : I → X → Y => price H - price F ≤ d).image
    (distance H))).max' (insert_nonempty _ _)

theorem profile_exact (H : I → X → Y) (hH : Latin H)
    (hs : Fintype.card X = 2 * Fintype.card I) (d : ℚ) (hd : 0 ≤ d) :
    (∀ F : I → X → Y, price H - price F ≤ d → ∃ G : I → X → Y, Latin G ∧ edits F G ≤ profile H d) ∧
    (∃ F : I → X → Y, price H - price F ≤ d ∧ ∀ G : I → X → Y, Latin G → profile H d ≤ edits F G) := by
  constructor
  · intro F hf
    obtain ⟨G,hg,e⟩ := (best_repair H F hH hs).1
    refine ⟨G,hg,e.trans_le ?_⟩
    exact le_max' _ _ (mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_univ F,hf⟩))))
  · have hm : profile H d ∈ insert 0 ((univ.filter fun F : I → X → Y =>
        price H - price F ≤ d).image (distance H)) := max'_mem _ _
    rcases mem_insert.mp hm with h|h
    · exact ⟨H,by simpa using hd,fun _ _ => h.trans_le (Nat.zero_le _)⟩
    obtain ⟨F,hf,e⟩ := mem_image.mp h
    exact ⟨F,(mem_filter.mp hf).2,fun G hg =>
      e.symm.trans_le ((best_repair H F hH hs).2 G hg)⟩

end Profile


omit [Fintype Y] [DecidableEq X] [DecidableEq I] in
theorem edits_zero (F G : I → X → Y) :
    edits F G = 0 ↔ ∀ i x y, F i y = F i x ↔ G i y = G i x := by
  constructor
  · intro h i x y
    by_contra he
    classical
    have hxy : x ≠ y := by rintro rfl; simp at he
    let f := fun a => (changed (F i) (G i) a).card
    have hx : 0 < f x := card_pos.mpr ⟨y,(mem_changed _ _ _ _).mpr he⟩
    have hy : 0 < f y := card_pos.mpr ⟨x,(mem_changed _ _ _ _).mpr
      (fun e => he (eq_comm.trans (e.trans eq_comm)))⟩
    have hs : f x + f y ≤ rowCost (F i) (G i) := by
      have ht := sum_le_sum_of_subset_of_nonneg (f := f) (subset_univ ({x,y} : Finset X))
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hxy] at ht
      exact ht
    have hu := single_le_sum (f := fun j => rowCost (F j) (G j))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold edits at h
    omega
  · intro h
    simp [edits,rowCost,changed,h]

/-- The highest price below the ceiling, with zero as fallback. -/
noncomputable def runnerUp (H : I → X → Y) : ℚ :=
  (insert 0 ((univ.filter fun F : I → X → Y => price F < price H).image price)).max'
    (insert_nonempty _ _)

theorem zero_radius [Nontrivial I] (H : I → X → Y) (hH : Latin H)
    (hs : Fintype.card X = 2 * Fintype.card I) (d : ℚ) (hd : 0 ≤ d) :
    profile H d = 0 ↔ d < price H - runnerUp H := by
  have hi : runnerUp H ∈ insert 0 ((univ.filter fun F : I → X → Y =>
      price F < price H).image price) := max'_mem _ _
  have hn : (1 : ℝ) < Fintype.card I := by
    exact_mod_cast (Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial I))
  have he := (latin_iff H hs).mpr hH
  have hp : 0 < price H := by
    have hr : (0 : ℝ) < price H := by
      rw [he]
      exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0 : ℝ) < Fintype.card I)).mpr (by linarith))
    exact_mod_cast hr
  have high (F : I → X → Y) : price F ≤ price H := by
    let : Nonempty X := Fintype.card_pos_iff.mp (by rw [hs]; exact Nat.mul_pos (by decide) Fintype.card_pos)
    have ht := (sharp F _).mp (report_count_bound F)
    rw [← he] at ht
    exact_mod_cast ht
  constructor
  · intro hz
    by_contra! ht
    obtain ⟨F,hf,e⟩ : ∃ F : I → X → Y, price F < price H ∧ price F = runnerUp H := by
      rcases mem_insert.mp hi with h|h
      · let : Nonempty Y := ⟨H (Classical.choice (inferInstance : Nonempty I))
          (Classical.choice (Fintype.card_pos_iff.mp (by rw [hs]; exact Nat.mul_pos (by decide) Fintype.card_pos)))⟩
        let F : I → X → Y := fun _ _ => Classical.choice (inferInstance : Nonempty Y)
        have hf : price F = 0 := by
          have ha : GlobalBound F 0 := by
            intro p q h1 h2
            obtain ⟨w,hw,hw'⟩ := (report_optimum (F (Classical.choice (inferInstance : Nonempty I))) h1 h2).1
            exact ⟨w,hw,fun _ => hw'.le⟩
          have hl := ((price_iff F _).mp le_rfl).1
          have hu := (price_iff F 0).mpr ⟨le_rfl,ha⟩
          exact_mod_cast le_antisymm hu hl
        exact ⟨F,hf.trans_lt hp,hf.trans h.symm⟩
      obtain ⟨F,hf,e⟩ := mem_image.mp h
      exact ⟨F,(mem_filter.mp hf).2,e⟩
    obtain ⟨G,hg,hg'⟩ := (profile_exact H hH hs d hd).1 F (by rw [e]; exact ht)
    have eq := (edits_zero F G).mp (Nat.eq_zero_of_le_zero (hg'.trans_eq hz))
    have pe := price_congr (F := F) (G := G) (fun i => ⟨i,fun x y => eq i y x⟩)
      (fun i => ⟨i,fun x y => (eq i y x).symm⟩)
    have eg := (equivalent H G hH hs).mpr hg
    exact hf.ne (pe.trans (mem_filter.mp eg).2)
  · intro h
    obtain ⟨F,hf,hg⟩ := (profile_exact H hH hs d hd).2
    have eq : price F = price H := by
      refine (high F).eq_or_lt.resolve_right fun lt => ?_
      have le : price F ≤ runnerUp H := le_max' _ _
        (mem_insert.mpr (.inr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ F,lt⟩))))
      linarith
    have hl := (equivalent H F hH hs).mp (mem_filter.mpr ⟨mem_univ _,eq⟩)
    exact Nat.eq_zero_of_le_zero ((hg F hl).trans_eq ((edits_zero F F).mpr fun _ _ _ => Iff.rfl))


/-! ### Obstruction even when every row already is a perfect matching -/

section Partner
open scoped Classical
omit [DecidableEq I] [Fintype I] [Fintype Y]

omit [DecidableEq Y] in
private theorem two_cell {f : X → Y} (x : X) (hc : (fiber f (f x)).card = 2) :
    ∃ y, x ≠ y ∧ ∀ z, f z = f x ↔ z = x ∨ z = y := by
  obtain ⟨a,b,hne,he⟩ := card_eq_two.mp hc
  have hx : x ∈ fiber f (f x) := by simp [fiber]
  rw [he,mem_insert,mem_singleton] at hx
  have eq (z) : f z = f x ↔ z = a ∨ z = b := by
    have hs : z ∈ fiber f (f x) ↔ z = a ∨ z = b := by rw [he,mem_insert,mem_singleton]
    simpa [fiber] using hs
  rcases hx with rfl|rfl
  · exact ⟨b,hne,eq⟩
  · exact ⟨a,hne.symm,fun z => (eq z).trans or_comm⟩

omit [DecidableEq X] [DecidableEq Y] [Fintype X] in
theorem Latin.unique {G : I → X → Y} (h : Latin G) (i j : I) {x y : X}
    (ne : x ≠ y) (hi : G i y = G i x) (hj : G j y = G j x) : i = j := by
  obtain ⟨u,v,s,_,_,_,cover,row,col,hit⟩ := h
  rcases cover x with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases cover y with ⟨b,rfl⟩|⟨b,rfl⟩
  · have he := (hit i b (s i a)).mp (hi.trans ((hit i a _).mpr rfl))
    exact (ne (congrArg u ((row i).1 he).symm)).elim
  · exact (col a).1 (((hit i a b).mp hi.symm).trans ((hit j a b).mp hj.symm).symm)
  · exact (col b).1 (((hit i b a).mp hi).trans ((hit j b a).mp hj).symm)
  · obtain ⟨c,hc⟩ := (row i).2 b
    have he := (hit i c a).mp (((hit i c b).mpr hc).trans hi)
    exact (ne (congrArg v (he.symm.trans hc))).elim

private theorem mismatch (f g : X → Y) (x : X)
    (hf : (fiber f (f x)).card = 2) (hg : (fiber g (g x)).card = 2) :
    (changed f g x).card =
      if ∀ y, f y = f x ↔ g y = g x then 0 else 2 := by
  obtain ⟨a,ha,ea⟩ := two_cell x hf
  obtain ⟨b,hb,eb⟩ := two_cell x hg
  split
  next he => simp [changed,he]
  next he =>
    have hn : a ≠ b := by
      rintro rfl
      exact he fun y => (ea y).trans (eb y).symm
    have hs : (changed f g x) = {a,b} := by
      ext y
      simp only [mem_changed,mem_insert,mem_singleton,ea,eb]
      by_cases e : y = x
      · subst y; simp [ha,hb]
      by_cases e' : y = a
      · subst y; simp [ha.symm,hn]
      simp [e,e']
    rw [hs]
    simp [hn]

theorem repeated_row {G : I → X → Y} (h : Latin G) (i j : I) (hne : i ≠ j)
    (f : X → Y) (hf : ∀ x, (fiber f (f x)).card = 2) :
    2 * Fintype.card X ≤ rowCost f (G i) + rowCost f (G j) := by
  unfold rowCost
  rw [← sum_add_distrib,show 2 * Fintype.card X = ∑ _ : X, (2 : ℕ) by simp [mul_comm]]
  apply sum_le_sum
  intro x _
  rw [mismatch _ _ _ (hf x) (h.cell i x),mismatch _ _ _ (hf x) (h.cell j x)]
  split_ifs with hi hj
  · obtain ⟨y,hy,ey⟩ := two_cell x (hf x)
    have e := (ey y).mpr (Or.inr rfl)
    exact (hne (h.unique i j hy ((hi y).mp e) ((hj y).mp e))).elim
  all_goals omega

theorem matching_upper (f g : X → Y) (hf : ∀ x, (fiber f (f x)).card = 2)
    (hg : ∀ x, (fiber g (g x)).card = 2) :
    rowCost f g ≤ Fintype.card X * 2 := by
  calc
    _ ≤ ∑ _ : X, 2 := by
      apply sum_le_sum
      intro x _
      rw [mismatch _ _ _ (hf x) (hg x)]
      split <;> norm_num
    _ = _ := by simp

end Partner


def repeated (m : ℕ) (i : Fin (m+1)) :=
  cyclicReports (m+1) (if i = Fin.last m then 0 else i)

theorem repeated_price (m : ℕ) [NeZero m] :
    (price (repeated m) : ℝ) = 1 - 1 / (m : ℝ) := by
  have e (i : Fin m) : repeated m i.castSucc = cyclicReports (m+1) i.castSucc := by
    funext x
    simp [repeated]
  apply le_antisymm
  · apply (sharp _ _).mp
    have h := report_count_bound (fun i : Fin m => repeated m i.castSucc)
    rw [Fintype.card_fin] at h
    intro p q hp hq
    obtain ⟨w,hw,hw'⟩ := h p q hp hq
    refine ⟨w,hw,?_⟩
    intro i
    cases i using Fin.lastCases with
    | cast j => exact hw' j
    | last =>
      have he : repeated m (Fin.last m) = repeated m (Fin.castSucc (0 : Fin m)) := by
        rw [e]
        simp [repeated]
      rw [he]
      exact hw' 0
  · have hg := ((price_iff (repeated m) _).mp le_rfl).2
    suffices h : 1 - 1 / (Fintype.card (Fin m) : ℝ) ≤ price (repeated m) by simpa using h
    apply sparse_agreement_bound (repeated m) (fun i : Fin m => i.castSucc)
      (fun y => (false,y)) (fun y => (true,y)) _ _ _ hg
    · intro j; rw [e]; exact ⟨Equiv.refl _,fun _ => rfl⟩
    · intro j; rw [e]; exact ⟨Equiv.addLeft j.castSucc,fun _ => rfl⟩
    · intro y z i j hi hj
      rw [e] at hi hj
      change y = i.castSucc + z at hi
      change y = j.castSucc + z at hj
      exact Fin.castSucc_injective m (add_right_cancel (hi.symm.trans hj))


theorem repeated_distance (m : ℕ) [NeZero m] :
    (∀ i x, (fiber (repeated m i) (repeated m i x)).card = 2) ∧
    (∀ G : Fin (m+1) → Bool × Fin (m+1) → Fin (m+1), Latin G →
      2 * (m+1) ≤ edits (repeated m) G) ∧
    edits (repeated m) (cyclicReports (m+1)) = 2 * (m+1) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  let : Nontrivial (Fin (m+1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  have hc := (latin_iff (cyclicReports (m+1)) (by simp)).mp
    (by simpa using (cyclic_extremal (m+1)).2)
  have cells (i x) : (fiber (repeated m i) (repeated m i x)).card = 2 := hc.cell (if i = Fin.last m then 0 else i) x
  have lower (G : Fin (m+1) → Bool × Fin (m+1) → Fin (m+1)) (hg : Latin G) :
      2 * (m+1) ≤ edits (repeated m) G := by
    have ne : (0 : Fin (m+1)) ≠ Fin.last m := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_zero,Fin.val_last] at hv
      omega
    have h1 := repeated_row hg 0 (Fin.last m) ne (cyclicReports (m+1) 0) (hc.cell 0)
    have h2 := sum_le_sum_of_subset_of_nonneg
      (f := fun i => rowCost (repeated m i) (G i))
      (subset_univ ({0,Fin.last m} : Finset (Fin (m+1)))) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at h2
    have e : repeated m 0 = cyclicReports (m+1) 0 := by simp [repeated]
    have e' : repeated m (Fin.last m) = cyclicReports (m+1) 0 := by simp [repeated]
    rw [e,e'] at h2
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h1
    unfold edits
    omega
  refine ⟨cells,lower,le_antisymm ?_ (lower _ hc)⟩
  unfold edits
  rw [sum_eq_single_of_mem (Fin.last m) (mem_univ _)]
  · have h := matching_upper _ _ (cells (Fin.last m)) (hc.cell (Fin.last m))
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
    omega
  · intro i _ hi
    simp [rowCost,changed,repeated,hi]


/-! ### No dimension-free stability, even for distinct perfect matchings -/

section Capacity
omit [Fintype Y] [DecidableEq I]

/-- A state with only k possible partners must change partners in at least n-k rows. -/
theorem partner_capacity {F G : I → X → Y} (hG : Latin G)
    (hf : ∀ i x, (fiber (F i) (F i x)).card = 2)
    {D : Type*} [Fintype D] (key : I → X → D)
    (same : ∀ i j x, key i x = key j x → ∀ y, F i y = F i x ↔ F j y = F j x) :
    Fintype.card X * (Fintype.card I - Fintype.card D) ≤ edits F G := by
  classical
  have localCost (x : X) :
      (Fintype.card I - Fintype.card D) * 2 ≤ ∑ i, (changed (F i) (G i) x).card := by
    let S := univ.filter fun i => ∀ y, F i y = F i x ↔ G i y = G i x
    have inj : Set.InjOn (fun i => key i x) (S : Set I) := by
      intro i hi j hj e
      obtain ⟨y,ne,hy⟩ := two_cell x (hf i x)
      have h := (hy y).mpr (Or.inr rfl)
      exact hG.unique i j ne (((mem_filter.mp hi).2 y).mp h)
        (((mem_filter.mp hj).2 y).mp ((same i j x e y).mp h))
    have hs : S.card ≤ Fintype.card D := by
      rw [← card_image_of_injOn inj]
      exact card_le_univ _
    calc
      _ ≤ (univ \ S).card * 2 := by
        rw [card_sdiff_of_subset (subset_univ _),card_univ]
        omega
      _ = ∑ _i ∈ univ \ S, 2 := by simp
      _ ≤ ∑ i ∈ univ \ S, (changed (F i) (G i) x).card := by
        apply sum_le_sum
        intro i hi
        rw [mismatch _ _ _ (hf i x) (hG.cell i x)]
        split
        next he => exact ((mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
        next => exact le_rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have h := sum_le_sum (s := univ) fun x _ => localCost x
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,sum_comm] at h
  norm_cast at h
  unfold edits rowCost
  omega

theorem matching_diameter (F G : I → X → Y)
    (hf : ∀ i x, (fiber (F i) (F i x)).card = 2) (hg : Latin G) :
    edits F G ≤ Fintype.card I * Fintype.card X := by
  have h := sum_le_sum (s := univ) fun i _ => matching_upper _ _ (hf i) (hg.cell i)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at h
  norm_cast at h
  unfold edits
  omega

end Capacity

namespace Blocks

variable {k m : ℕ} [NeZero k] [NeZero m]

abbrev Index (k m : ℕ) := Fin k × Fin m
abbrev State (k m : ℕ) := Bool × Index k m

def shift (i : Index k m) (b : Fin m) : Fin k :=
  if b ≠ 0 ∧ i.2 = b then i.1 + 1 else i.1

private theorem base_shift (a : Fin k) (b : Fin m) : shift (a,0) b = a := by
  unfold shift
  rw [ite_eq_right (fun h => h.1 (Eq.symm h.2))]
def family (i : Index k m) (x : State k m) : Index k m :=
  (if x.1 then shift i x.2.2 + x.2.1 else x.2.1, x.2.2)

def target (i : Index k m) (x : State k m) : Index k m :=
  if x.1 then i + x.2 else x.2

theorem target_latin : Latin (@target k m) := by
  refine ⟨fun a => (true,a),fun b => (false,b),fun i a => i+a,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ _ e => congrArg Prod.snd e
  · exact fun _ _ e => congrArg Prod.snd e
  · simp
  · rintro ⟨b,x⟩
    cases b <;> simp
  · exact fun i => (Equiv.addLeft i).bijective
  · exact fun a => (Equiv.addRight a).bijective
  · simp [target]

theorem distinct [Nontrivial (Fin k)] (i j : Index k m)
    (h : ∀ x y, family i x = family i y ↔ family j x = family j y) : i = j := by
  have eq (b : Fin m) : shift i b = shift j b := by
    have he := (h (true,(0,b)) (false,(shift i b,b))).mp (by simp [family])
    simpa [family] using he.symm
  have hk : 1 < k := by
    simpa using Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance : Nontrivial (Fin k))
  have first : i.1 = j.1 := by simpa [shift] using eq 0
  apply Prod.ext first
  by_contra ne
  by_cases hi : i.2 = 0
  · have hj : j.2 ≠ 0 := fun e => ne (hi.trans e.symm)
    have hh := eq j.2
    simp [shift,hj,ne,first] at hh
    omega
  · have hh := eq i.2
    simp [shift,hi,Ne.symm ne,first] at hh
    omega

private theorem cell_eq (i : Index k m) (x y : State k m) :
    family i y = family i x ↔
      target (shift i x.2.2,0) y = target (shift i x.2.2,0) x := by
  rcases x with ⟨a,u,b⟩
  rcases y with ⟨c,v,d⟩
  cases a <;> cases c <;> by_cases e : d = b <;> simp [target,family,Prod.ext_iff,e]

theorem perfect (i : Index k m) (x : State k m) :
    (fiber (family i) (family i x)).card = 2 := by
  have e : fiber (family i) (family i x) =
      fiber (target (shift i x.2.2,0)) (target (shift i x.2.2,0) x) := by
    ext y
    simp [fiber,cell_eq i x y]
  rw [e]
  exact target_latin.cell _ _

theorem lower (G : Index k m → State k m → Index k m) (hg : Latin G) :
    2 * (k*m) * (k*m-k) ≤ edits family G := by
  have h := partner_capacity hg perfect (fun i x => shift i x.2.2) (by
    intro i j x e y
    rw [cell_eq i x y,cell_eq j x y,e])
  simpa [State,Index] using h

theorem exact_edits :
    edits (@family k m _ _) target = 2 * (k*m) * (k*m-k) := by
  refine le_antisymm ?_ (lower _ target_latin)
  let S : Finset (Index k m) := univ.image (fun a : Fin k => (a,0))
  have hs : S.card = k := by
    unfold S
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have same (i : Index k m) (hi : i ∈ S) : family i = target i := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    funext x
    rcases x with ⟨b,u,v⟩
    cases b <;> simp [family,target,base_shift]
  have hu : (∑ i : Index k m, rowCost (family i) (target i)) ≤
      (k*m-k) * (2 * (k*m) * 2) := by
    rw [← sum_sdiff (subset_univ S)]
    have hz : ∑ i ∈ S, rowCost (family i) (target i) = 0 := by
      apply sum_eq_zero
      intro i hi
      rw [same i hi]
      simp [rowCost,changed]
    rw [hz,add_zero]
    have h := sum_le_sum (s := univ \ S) fun i _ =>
      matching_upper _ _ (perfect i) (target_latin.cell i)
    rw [sum_const,card_sdiff_of_subset (subset_univ S),hs,nsmul_eq_mul] at h
    simpa [Index,State] using h
  rw [show (k*m-k) * (2 * (k*m) * 2) = 2 * (k*m) * (k*m-k) * 2 by ring] at hu
  unfold edits
  omega


theorem price_lower : 1 - 1 / (k : ℝ) ≤ (price (@family k m _ _) : ℝ) := by
  have hg := ((price_iff (@family k m _ _) _).mp le_rfl).2
  suffices h : 1 - 1 / (Fintype.card (Fin k) : ℝ) ≤ price (@family k m _ _) by simpa using h
  apply sparse_agreement_bound (@family k m _ _) (fun i : Fin k => (i,0))
    (fun y => (false,y)) (fun y => (true,y)) _ _ _ hg
  · intro i; exact ⟨Equiv.refl _,fun _ => rfl⟩
  · intro i
    refine ⟨Equiv.addLeft (i,0),?_⟩
    rintro ⟨a,b⟩
    simp [family,base_shift]
  · intro y z i j hi hj
    have eq := congrArg Prod.fst (hi.symm.trans hj)
    simpa [family,base_shift] using eq
end Blocks


section Cover
open scoped Classical
omit [DecidableEq X] [DecidableEq Y] [DecidableEq I]

private theorem by_cell (f : X → Y) (w : X → X → ℝ) :
    agreement f w = ∑ z, ∑ x ∈ fiber f z, ∑ y ∈ fiber f z, w x y := by
  unfold agreement fiber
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

/-- It suffices to cover cells, even when the resulting reports mix cells
from several different partitions. -/
theorem cell_cover_bound {J : Type*} [Fintype J] [Nonempty J]
    (F : I → X → Y) (R : J → X → Y)
    (cover : ∀ i z, ∃ j, fiber (F i) z = fiber (R j) z) :
    GlobalBound F (1 - 1 / (Fintype.card J : ℝ)) := by
  intro p q hp hq
  have opt (j : J) : ∃ w, Transport p q w ∧ ∀ z,
      (∑ x ∈ fiber (R j) z, ∑ y ∈ fiber (R j) z, w x y) =
        min (marginal (R j) p z) (marginal (R j) q z) := by
    have lam : ∀ C ∈ univ.image (fiber (R j)), ∀ D ∈ univ.image (fiber (R j)),
        C ⊆ D ∨ D ⊆ C ∨ Disjoint C D := by
      intro C hc D hd
      obtain ⟨a,_,rfl⟩ := mem_image.mp hc
      obtain ⟨b,_,rfl⟩ := mem_image.mp hd
      by_cases e : a = b
      · subst b; exact Or.inl (Subset.refl _)
      exact Or.inr (Or.inr (Finset.disjoint_left.mpr fun _ h k =>
        e ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)))
    obtain ⟨w,hw,h⟩ := laminar_transport p q hp.1 hq.1 hp.2 hq.2 _ lam
    exact ⟨w,hw,fun z => h _ (mem_image_of_mem _ (mem_univ z))⟩
  choose w hw he using opt
  have bound (i : I) : attainable (F i) p q ≤ ∑ j, agreement (F i) (w j) := by
    simp_rw [by_cell]
    rw [sum_comm]
    apply sum_le_sum
    intro z _
    obtain ⟨j,e⟩ := cover i z
    unfold marginal
    rw [e,← show (∑ x ∈ fiber (R j) z, ∑ y ∈ fiber (R j) z, w j x y) =
      min (∑ x ∈ fiber (R j) z, p x) (∑ y ∈ fiber (R j) z, q y) from he j z]
    exact single_le_sum (fun k _ => sum_nonneg fun x _ =>
      sum_nonneg fun y _ => (hw k).1 x y) (mem_univ j)
  let n : ℝ := Fintype.card J
  have hn : 1 ≤ n := by
    unfold n
    exact_mod_cast (show 1 ≤ Fintype.card J from Fintype.card_pos)
  have each (i : I) : ∑ j, gap (F i) p q (w j) ≤ n - 1 := by
    simp only [gap,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    have ha : attainable (F i) p q ≤ 1 :=
      (sum_le_sum fun z _ => min_le_left (marginal (F i) p z) (marginal (F i) q z)).trans_eq
        (law_marginal _ hp).2
    change n * _ - _ ≤ n - 1
    linarith only [bound i,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hn)]
  apply (global_duality F p q _).mpr
  intro l hl
  obtain ⟨j,_,hj⟩ := exists_min_image univ (fun j => ∑ i, l i * gap (F i) p q (w j)) univ_nonempty
  refine ⟨w j,hw j,?_⟩
  have hu := sum_le_sum (s := univ) fun k hk => hj k hk
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hu
  have h2 : (∑ i, ∑ k, l i * gap (F i) p q (w k)) ≤ (∑ i, l i) * (n - 1) := by
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (each i) (hl i)
  have hn0 : 0 < n := by linarith
  apply le_of_mul_le_mul_left _ hn0
  refine (hu.trans h2).trans_eq ?_
  change _ = n * (_ * (1 - 1 / n))
  rw [mul_left_comm n,mul_sub n,mul_one,mul_div_cancel₀ _ hn0.ne']

end Cover

theorem Blocks.exact_price (k m : ℕ) [NeZero k] [NeZero m] :
    (price (@Blocks.family k m _ _) : ℝ) = 1 - 1 / (k : ℝ) := by
  refine le_antisymm ((sharp _ _).mp ?_) Blocks.price_lower
  have cover (i : Blocks.Index k m) (z : Blocks.Index k m) :
      ∃ j : Fin k, fiber (Blocks.family i) z = fiber (Blocks.family (j,0)) z := by
    refine ⟨Blocks.shift i z.2,?_⟩
    ext x
    rcases x with ⟨a,u,b⟩
    by_cases e : b = z.2
    · subst b
      simp [fiber,Blocks.family,Prod.ext_iff,Blocks.base_shift]
    · simp [fiber,Blocks.family,Prod.ext_iff,e]
  simpa using cell_cover_bound (@Blocks.family k m _ _) (fun j : Fin k => Blocks.family (j,0)) cover


namespace Blocks

/-- Arbitrarily close to the price ceiling and simultaneously to the full
two-edge-per-match edit bound, even with no repeated partition. -/
theorem no_uniform_stability (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∃ F : Index k k → State k k → Index k k, 1 < k ∧
      (∀ i x, (fiber (F i) (F i x)).card = 2) ∧
      (∀ i j : Index k k, (∀ x y, F i x = F i y ↔ F j x = F j y) → i = j) ∧
      (1 - 1 / ((k : ℝ) * k)) - (price F : ℝ) < ε ∧
      ∀ G : Index k k → State k k → Index k k, Latin G →
        (2 - ε) * ((k : ℝ) * k)^2 < edits F G := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (2 / ε))
  have h1 : (1 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have h2 : 2 < (k : ℝ) * ε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
  have hnat : 1 < k := by exact_mod_cast h1
  let inst : NeZero k := ⟨by omega⟩
  let : Nontrivial (Fin k) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hnat)
  have hp : (0 : ℝ) < k := by linarith
  refine ⟨k,family,hnat,perfect,distinct,?_,?_⟩
  · rw [exact_price]
    have h3 : 1 / (k : ℝ) < ε := (div_lt_iff₀ hp).mpr (by linarith)
    linarith [one_div_pos.mpr (mul_pos hp hp)]
  · intro G hg
    have ht : k ≤ k*k := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (2 : ℝ) * (k*k) * (↑(k*k-k : ℕ) : ℝ) ≤ edits family G := by
      exact_mod_cast lower G hg
    rw [Nat.cast_sub ht,Nat.cast_mul] at h4
    refine lt_of_lt_of_le ?_ h4
    linarith only [mul_lt_mul_of_pos_right h2 (mul_pos hp (mul_pos hp hp))]

end Blocks


section Fracture
omit [Fintype Y] [DecidableEq I]

/- Losing one matching edge changes at least four partner lists. -/
omit [Fintype I] in
theorem broken_edge (f g : X → Y)
    (hf : ∀ x, (fiber f (f x)).card = 2) (hg : ∀ x, (fiber g (g x)).card = 2)
    {a b : X} (hab : a ≠ b) (e : f a = f b) (d : g a ≠ g b) :
    8 ≤ rowCost f g := by
  classical
  obtain ⟨c,hac,hc⟩ := two_cell a (hg a)
  obtain ⟨t,hbt,ht⟩ := two_cell b (hg b)
  have ca := (hc c).mpr (Or.inr rfl)
  have tb := (ht t).mpr (Or.inr rfl)
  have hbc : b ≠ c := fun h => d (ca.symm.trans (congrArg g h.symm))
  have hat : a ≠ t := fun h => d ((congrArg g h).trans tb)
  have hct : c ≠ t := fun h => d (ca.symm.trans ((congrArg g h).trans tb))
  have miss (x : X) (ha : a ≠ x) (hb : b ≠ x) : f a ≠ f x := by
    obtain ⟨y,_,hy⟩ := two_cell a (hf a)
    intro he
    exact hb (((hy b).mp e.symm).resolve_left hab.symm |>.trans
      (((hy x).mp he.symm).resolve_left ha.symm).symm)
  let C := fun x => (changed f g x).card
  have cost (x y : X) (h : ¬ (f y = f x ↔ g y = g x)) : C x = 2 := by
    unfold C
    rw [mismatch _ _ _ (hf x) (hg x)]
    split
    next he => exact (h (he y)).elim
    next => rfl
  have ha := cost a b (fun h => d ((h.mp e.symm).symm))
  have hb := cost b a (fun h => d (h.mp e))
  have h1 := cost c a (fun h => miss c hac hbc (h.mpr ca.symm))
  have h2 := cost t b (fun h => miss t hat hbt (e.trans (h.mpr tb.symm)))
  have H := sum_le_sum_of_subset_of_nonneg (f := C)
    (subset_univ ({a,b,c,t} : Finset X)) (fun _ _ _ => Nat.zero_le _)
  change 8 ≤ ∑ x, C x
  refine le_trans ?_ H
  simp [hab,hac,hat,hbc,hbt,hct,ha,hb,h1,h2]

theorem shared_edge_bound (F G : I → X → Y) (hg : Latin G)
    (hf : ∀ i x, (fiber (F i) (F i x)).card = 2)
    {a b : X} (hab : a ≠ b) (e : ∀ i, F i a = F i b)
    {i j : I} (ne : i ≠ j) :
    rowCost (F i) (G i) + rowCost (F j) (G j) +
      8 * (Fintype.card I - 3) ≤ ∑ r, rowCost (F r) (G r) := by
  classical
  let S := univ \ ({i,j} : Finset I)
  let K := S.filter fun r => G r a = G r b
  have hk : K.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr t ht
    exact hg.unique r t hab.symm (mem_filter.mp hr).2 (mem_filter.mp ht).2
  have hs : S.card = Fintype.card I - 2 := by
    unfold S
    rw [card_sdiff_of_subset (subset_univ _)]
    simp [ne]
  have hsk : Fintype.card I - 3 ≤ (S \ K).card := by
    have sub : K ⊆ S := filter_subset _ _
    rw [card_sdiff_of_subset sub]
    omega
  have sub : 8 * (Fintype.card I - 3) ≤ ∑ r ∈ S, rowCost (F r) (G r) := by
    calc
      _ ≤ ∑ _r ∈ S \ K, 8 := by rw [sum_const,nsmul_eq_mul]; norm_cast; omega
      _ ≤ ∑ r ∈ S \ K, rowCost (F r) (G r) := by
        refine sum_le_sum fun r hr => broken_edge _ _ (hf r) (hg.cell r) hab (e r) ?_
        exact fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
  rw [← sum_sdiff (subset_univ ({i,j} : Finset I)),sum_pair ne,add_comm]
  exact Nat.add_le_add_right sub _

end Fracture

namespace Pinned

variable {m : ℕ} [NeZero m]

abbrev Idx (m : ℕ) := Option (Fin m)
abbrev Space (m : ℕ) := Bool × Idx m

def row (a : Fin m) (x : Space m) : Idx m :=
  if x.1 then x.2.map (a + ·) else x.2

def family (i : Idx m) := row (i.getD 0)

theorem perfect (i : Idx m) (x : Space m) :
    (fiber (family i) (family i x)).card = 2 := by
  let a := i.getD 0
  have cell (y : Idx m) : fiber (row a) y = {(false,y),(true,y.map (· - a))} := by
    ext z
    rcases z with ⟨b,t⟩
    cases b <;> cases t <;> cases y <;> simp [fiber,row,eq_sub_iff_add_eq,add_comm]
  change (fiber (row a) (family i x)).card = 2
  rw [cell]
  simp

theorem exact_price : (price (@family m _) : ℝ) = 1 - 1 / (m : ℝ) := by
  apply le_antisymm
  · apply (sharp _ _).mp
    have h := report_count_bound (@row m)
    rw [Fintype.card_fin] at h
    intro p q hp hq
    obtain ⟨w,hw,hw'⟩ := h p q hp hq
    exact ⟨w,hw,fun i => hw' (i.getD 0)⟩
  · have ht : Trade (@row m) (spread (fun a : Fin m => (true,some a)))
        (spread (fun a : Fin m => (false,some a))) := by
      refine square_trade _ _ (fun i a => i+a) (fun i => (Equiv.addLeft i).bijective)
        (fun a => (Equiv.addRight a).bijective) ?_
      intro i a b
      simp [row]
    have hg := ((price_iff (@family m _) _).mp le_rfl).2
    obtain ⟨w,hw,h⟩ := hg _ _ ht.1 ht.2.1
    have he := trade_lower _ ht (ε := (price (@family m _) : ℝ)) ⟨w,hw,fun i => h (some i)⟩
    simpa using he

theorem lower (G : Idx m → Space m → Idx m) (hg : Latin G) :
    6 * m ≤ edits family G + 6 := by
  have h := shared_edge_bound family G hg perfect
    (show (true,none) ≠ (false,none) by simp) (fun _ => rfl)
    (show (none : Idx m) ≠ some 0 by simp)
  have h2 := repeated_row hg none (some 0) (by simp) (family none) (perfect none)
  change 2 * Fintype.card (Space m) ≤ rowCost (family none) (G none) +
    rowCost (family (some 0)) (G (some 0)) at h2
  simp only [Space,Idx,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,Fintype.card_fin] at h h2
  unfold edits Space Idx
  omega

end Pinned


namespace Pinned

/-- The conjectured right hand side after clearing the n² normalization. -/
noncomputable def scale {m : ℕ} (F : Idx m → Space m → Idx m) : ℝ :=
  ((m : ℝ) + 1)^3 * ((1 - 1 / ((m : ℝ) + 1)) - price F)

theorem scale_le {m : ℕ} [NeZero m] {F : Idx m → Space m → Idx m}
    (hp : 1 - 1 / (m : ℝ) ≤ price F) : scale F ≤ (m : ℝ) + 3 := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))
  have h1 : 0 < (m : ℝ) := by linarith
  have h2 : 0 < (m : ℝ) + 1 := by linarith
  have a := mul_div_cancel₀ (1 : ℝ) h1.ne'
  have b := mul_div_cancel₀ (1 : ℝ) h2.ne'
  unfold scale
  apply le_of_mul_le_mul_left _ h1
  have he : (m : ℝ) * (((m : ℝ)+1)^3 * (1 / (m : ℝ) - 1 / ((m : ℝ)+1))) =
      ((m : ℝ)+1)^2 := by
    calc
      _ = ((m : ℝ)+1)^3 * (m * (1 / (m : ℝ))) -
          m * ((m : ℝ)+1)^2 * (((m : ℝ)+1) * (1 / ((m : ℝ)+1))) := by ring
      _ = _ := by rw [a,b]; ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (show 1 - 1 / ((m : ℝ)+1) - price F ≤
      1 / (m : ℝ) - 1 / ((m : ℝ)+1) by linarith) (pow_nonneg h2.le 3)) h1.le) ?_
  rw [he]
  linarith

theorem refute_two (m : ℕ) [NeZero m] (hm : 4 ≤ m)
    (G : Idx m → Space m → Idx m) (hg : Latin G) :
    2 * scale (@family m _) < edits family G := by
  have hu := scale_le (@exact_price m _).ge
  have hl : 6 * (m : ℝ) ≤ (edits family G : ℝ) + 6 := by exact_mod_cast lower G hg
  have h4 : (4 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem necessary_six (C : ℝ) (hc : 0 ≤ C) (h : C < 6) (N : ℕ) :
    ∃ m : ℕ, ∃ inst : NeZero m, N < m ∧
      ∀ G : Idx m → Space m → Idx m, Latin G →
        C * scale (@family m inst) < edits (@family m inst) G := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N : ℝ) ((6 + 3*C) / (6-C)))
  have hn : (N : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hn' : N < m := by exact_mod_cast hn
  let inst : NeZero m := ⟨by omega⟩
  refine ⟨m,inst,hn',?_⟩
  intro G hg
  have ht := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hm)
  have hu := mul_le_mul_of_nonneg_left (scale_le (@exact_price m _).ge) hc
  have hl : 6 * (m : ℝ) ≤ (edits family G : ℝ) + 6 := by exact_mod_cast lower G hg
  linarith

end Pinned


section Triangle
omit [Fintype I] [Fintype Y] [DecidableEq I] [DecidableEq X] in
theorem row_triangle (f g h : X → Y) : rowCost f h ≤ rowCost f g + rowCost g h := by
  classical
  unfold rowCost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine le_trans (card_le_card ?_) (card_union_le (changed f g x) (changed g h x))
  intro y hy
  rw [mem_union,mem_changed,mem_changed]
  rw [mem_changed] at hy
  by_contra! hn
  exact hy (hn.1.trans hn.2)
end Triangle

omit [DecidableEq X] [DecidableEq Y] [Fintype Y] in
private theorem fiber_rule (f : X → Y) (z : Y) (x : X) :
    x ∈ fiber f z ↔ f x = z := by simp [fiber]

namespace Pinned
variable {m : ℕ} [NeZero m]

def exchange (x : Space m) : Idx m :=
  if x.1 then Equiv.swap none (some 0) x.2 else x.2

def varied (i : Idx m) : Space m → Idx m := i.elim exchange row

theorem varied_perfect (i : Idx m) (x : Space m) :
    (fiber (varied i) (varied i x)).card = 2 := by
  cases i with
  | some a => exact perfect (some a) x
  | none =>
    let s : Equiv.Perm (Idx m) := Equiv.swap none (some 0)
    have cell (y : Idx m) : fiber exchange y = {(false,y),(true,s.symm y)} := by
      ext z
      rcases z with ⟨b,t⟩
      rw [fiber_rule]
      cases b
      · simp [exchange]
      · rw [mem_insert,mem_singleton]
        change s t = y ↔ (true,t) = (false,y) ∨ (true,t) = (true,s.symm y)
        have hh : t = s.symm y ↔ s t = y := by rw [Equiv.eq_symm_apply]
        simp [hh]
    change (fiber exchange (exchange x)).card = 2
    rw [cell]
    simp

theorem distinct (i j : Idx m)
    (h : ∀ x y, varied i x = varied i y ↔ varied j x = varied j y) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some b =>
      have he := h (true,none) (false,none)
      simp [varied,exchange,row] at he
  | some a =>
    cases j with
    | none =>
      have he := h (true,none) (false,none)
      simp [varied,exchange,row] at he
    | some b =>
      have he := h (true,some 0) (false,some a)
      simpa [varied,row,eq_comm] using he

private theorem exchange_cost (m : ℕ) [NeZero m] :
    rowCost (@family m _ none) (varied none) ≤ 8 := by
  have hu (b : Bool) (a : Idx m) :
      (changed (family none) (varied none) (b,a)).card ≤
        (if a = none then 2 else 0) + (if a = some 0 then 2 else 0) := by
    rw [mismatch _ _ _ (perfect none (b,a)) (varied_perfect none (b,a))]
    by_cases ha : a = none
    · rw [ite_eq_left ha]; split_ifs <;> omega
    by_cases hb : a = some 0
    · rw [ite_eq_left hb]; split_ifs <;> omega
    have eq (y : Space m) : family none y = family none (b,a) ↔
        varied none y = varied none (b,a) := by
      have fixed : Equiv.swap none (some 0) a = a := Equiv.swap_apply_of_ne_of_ne ha hb
      have id0 (x : Space m) : family none x = x.2 := by
        rcases x with ⟨u,t⟩
        cases u <;> cases t <;> simp [family,row]
      rw [id0,id0]
      rcases y with ⟨u,t⟩
      have he : Equiv.swap none (some 0) t = a ↔ t = a := by
        calc
          _ ↔ Equiv.swap none (some 0) t = Equiv.swap none (some 0) a := by rw [fixed]
          _ ↔ _ := (Equiv.swap none (some 0)).injective.eq_iff
      cases b <;> cases u <;> simp [varied,exchange,fixed,he]
    rw [ite_eq_left eq]
    exact Nat.zero_le _
  unfold rowCost
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun b _ => sum_le_sum fun a _ => hu b a).trans ?_
  simp [sum_add_distrib]

theorem varied_lower (G : Idx m → Space m → Idx m) (hg : Latin G) :
    6 * m ≤ edits varied G + 10 := by
  have h := lower G hg
  have ht : rowCost (family none) (G none) ≤ 8 + rowCost (varied none) (G none) :=
    (row_triangle _ _ _).trans (Nat.add_le_add_right (exchange_cost m) _)
  unfold edits at h ⊢
  rw [Fintype.sum_option] at h ⊢
  have eq (i : Fin m) : varied (some i) = family (some i) := rfl
  simp_rw [eq]
  omega

theorem varied_price (m : ℕ) [NeZero m] : 1 - 1 / (m : ℝ) ≤ price (@varied m _) := by
  have hi : Included (@family m _) (@varied m _) :=
    fun i => ⟨some (i.getD 0),fun _ _ => Iff.rfl⟩
  rw [← exact_price]
  exact_mod_cast price_mono hi

theorem distinct_barrier (C : ℝ) (hc : 0 ≤ C) (h : C < 6) (N : ℕ) :
    ∃ m : ℕ, ∃ inst : NeZero m, N < m ∧
      ∀ G : Idx m → Space m → Idx m, Latin G →
        C * scale (@varied m inst) < edits (@varied m inst) G := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N : ℝ) ((10 + 3*C) / (6-C)))
  have hn : (N : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hn' : N < m := by exact_mod_cast hn
  let inst : NeZero m := ⟨by omega⟩
  refine ⟨m,inst,hn',?_⟩
  intro G hg
  have ht := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hm)
  have hu := mul_le_mul_of_nonneg_left (scale_le (varied_price m)) hc
  have hl : 6 * (m : ℝ) ≤ (edits varied G : ℝ) + 10 := by exact_mod_cast varied_lower G hg
  linarith
end Pinned


namespace Prolong

open Pinned
variable {m : ℕ}

/-- The missing row and column have common index r after reordering.
The permutation d lists the transversal symbols with the missing one at r. -/
structure Core (m : ℕ) where
  L : Fin m → Fin m → Fin m
  rows : ∀ i, Function.Bijective (L i)
  cols : ∀ a, Function.Bijective fun i => L i a
  r : Fin m
  d : Fin m → Fin m
  inj : Function.Injective d
  diag : ∀ i, i ≠ r → L i i = d i

def swapIn (f : Fin m → Fin m) (i : Fin m) (a : Idx m) : Idx m :=
  (Equiv.swap none (some i) a).map f

private theorem mapped (f : Fin m → Fin m) (hf : Function.Injective f) :
    Function.Bijective (Option.map f) := by
  apply Finite.injective_iff_bijective.mp
  rintro (_|x) (_|y) h <;> simp at h ⊢
  exact hf h

private theorem swapped (f : Fin m → Fin m) (hf : Function.Injective f) (i : Fin m) :
    Function.Bijective (swapIn f i) :=
  (mapped f hf).comp (Equiv.swap none (some i)).bijective

def extend (C : Core m) (i a : Idx m) : Idx m :=
  match i with
  | none => swapIn C.d C.r a
  | some j => if j = C.r then a.map (C.L j) else swapIn (C.L j) j a

theorem rows (C : Core m) (i : Idx m) : Function.Bijective (extend C i) := by
  cases i with
  | none => exact swapped _ C.inj _
  | some j =>
    by_cases h : j = C.r
    · have e : extend C (some j) = Option.map (C.L j) := by funext a; simp [extend,h]
      rw [e]
      exact mapped _ (C.rows j).1
    · have e : extend C (some j) = swapIn (C.L j) j := by funext a; simp [extend,h]
      rw [e]
      exact swapped _ (C.rows j).1 _

def transpose (C : Core m) : Core m :=
  ⟨fun i a => C.L a i,C.cols,C.rows,C.r,C.d,C.inj,C.diag⟩

private theorem other (f : Fin m → Fin m) (i a : Fin m) (h : a ≠ i) :
    swapIn f i (some a) = some (f a) := by
  unfold swapIn
  rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
  rfl

private theorem boundary (C : Core m) (i : Fin m) :
    extend C (some i) none = extend C none (some i) := by
  by_cases h : i = C.r
  · subst i; simp [extend,swapIn]
  · simp only [extend,ite_eq_right h,other _ _ _ h]
    simp [swapIn,C.diag i h]

theorem transpose_eq (C : Core m) (i a : Idx m) :
    extend C i a = extend (transpose C) a i := by
  cases i with
  | none =>
    cases a with
    | none => rfl
    | some j => exact (boundary (transpose C) j).symm
  | some j =>
    cases a with
    | none => exact boundary C j
    | some b =>
      by_cases e : j = b
      · subst b; simp [extend,transpose,swapIn]
      · simp [extend,transpose,other _ _ _ e,other _ _ _ (Ne.symm e)]

theorem columns (C : Core m) (a : Idx m) :
    Function.Bijective (fun i => extend C i a) := by
  rw [show (fun i => extend C i a) = extend (transpose C) a from
    funext fun i => transpose_eq C i a]
  exact rows _ _

def report (f : Idx m → Idx m) (x : Space m) := if x.1 then f x.2 else x.2

def repair (C : Core m) (i : Idx m) := report (extend C i)

theorem latin_repair (C : Core m) : Latin (repair C) := by
  refine ⟨fun a => (true,a),fun b => (false,b),extend C,?_,?_,?_,?_,rows C,columns C,?_⟩
  · exact fun _ _ e => congrArg Prod.snd e
  · exact fun _ _ e => congrArg Prod.snd e
  · simp
  · rintro ⟨b,x⟩
    cases b <;> simp
  · simp [repair,report]

end Prolong


namespace Prolong
open Pinned
variable {m : ℕ}

theorem report_cell {f : Idx m → Idx m} (h : Function.Bijective f)
    (x : Space m) : (fiber (report f) (report f x)).card = 2 := by
  obtain ⟨a,ha⟩ := h.2 (report f x)
  have e : fiber (report f) (report f x) = {(false,report f x),(true,a)} := by
    ext z
    rw [fiber_rule]
    rcases z with ⟨b,t⟩
    cases b
    · simp [report]
    · change f t = report f x ↔ _
      rw [← ha,h.1.eq_iff]
      simp
  rw [e]
  simp

private theorem switch_cost {f : Idx m → Idx m} (hf : Function.Bijective f)
    (i : Fin m) :
    rowCost (report f) (report (f ∘ Equiv.swap none (some i))) ≤ 8 := by
  let s : Equiv.Perm (Idx m) := Equiv.swap none (some i)
  let g := f ∘ s
  have hg : Function.Bijective g := hf.comp s.bijective
  let v := fun b : Bool => if b then Equiv.refl (Idx m) else Equiv.ofBijective f hf
  have hu (b : Bool) (a : Idx m) :
      (changed (report f) (report g) (b,v b a)).card ≤
        (if a = none then 2 else 0) + (if a = some i then 2 else 0) := by
    rw [mismatch _ _ _ (report_cell hf _) (report_cell hg _)]
    by_cases ha : a = none
    · rw [ite_eq_left ha]; split_ifs <;> omega
    by_cases hb : a = some i
    · rw [ite_eq_left hb]; split_ifs <;> omega
    have eq (y : Space m) : report f y = report f (b,v b a) ↔
        report g y = report g (b,v b a) := by
      have fixed : s a = a := Equiv.swap_apply_of_ne_of_ne ha hb
      have e (t) : f (s t) = f a ↔ f t = f a := by
        rw [hf.1.eq_iff,hf.1.eq_iff]
        exact (congrArg (fun u => s t = u) fixed.symm).to_iff.trans s.injective.eq_iff
      rcases y with ⟨u,t⟩
      cases b <;> cases u <;> simp [report,v,g,fixed,e]
    rw [ite_eq_left eq]
    exact Nat.zero_le _
  unfold rowCost
  rw [Fintype.sum_prod_type]
  have aux (b : Bool) : ∑ a, (changed (report f) (report g) (b,a)).card ≤ 4 := by
    rw [← Equiv.sum_comp (v b) (fun a => (changed (report f) (report g) (b,a)).card)]
    refine (sum_le_sum fun a _ => hu b a).trans ?_
    simp [sum_add_distrib]
  exact (sum_le_sum (s := univ) fun b _ => aux b).trans (by simp)

theorem repair_bound (C : Core m) (F : Idx m → Space m → Idx m)
    (h : ∀ i, F (some i) = report (Option.map (C.L i)))
    (h0 : ∀ x, (fiber (F none) (F none x)).card = 2) :
    edits F (repair C) ≤ 6*m-2 := by
  have hc := latin_repair C
  have hu (i : Fin m) : rowCost (F (some i)) (repair C (some i)) ≤ 8 := by
    rw [h]
    by_cases e : i = C.r
    · have eq : repair C (some i) = report (Option.map (C.L i)) := by
        unfold repair
        congr 1
        funext a
        simp [extend,e]
      rw [eq]
      simp [rowCost,changed]
    · have eq : extend C (some i) = swapIn (C.L i) i := by funext a; simp [extend,e]
      rw [repair,eq]
      exact switch_cost (mapped _ (C.rows i).1) i
  have h1 := matching_upper _ _ h0 (hc.cell none)
  have h2 := sum_le_sum (s := univ.erase C.r) fun i _ => hu i
  have hr : rowCost (F (some C.r)) (repair C (some C.r)) = 0 := by
    have eq : repair C (some C.r) = F (some C.r) := by
      rw [h,repair]
      congr 1
      funext a
      simp [extend]
    rw [eq]
    simp [rowCost,changed]
  have he := sum_erase_add univ (fun i => rowCost (F (some i)) (repair C (some i))) (mem_univ C.r)
  rw [hr,add_zero] at he
  rw [he,sum_const,card_erase_of_mem (mem_univ C.r)] at h2
  simp only [Space,Idx,Fintype.card_prod,Fintype.card_bool,Fintype.card_option,
    Fintype.card_fin,card_univ,nsmul_eq_mul] at h1 h2
  have hm := C.r.isLt
  norm_cast at h2
  unfold edits
  rw [Fintype.sum_option]
  omega

end Prolong


namespace Prolong
open Pinned

variable {m : ℕ} [NeZero m]

def orderRow (i : Fin m) : Fin m :=
  if m % 2 = 1 ∨ 2*i.val < m then i
  else if _h : i.val + 1 = m then ⟨m/2,by omega⟩ else ⟨i.val+1,by omega⟩

omit [NeZero m] in
theorem order_bij : Function.Bijective (@orderRow m) := by
  apply Finite.injective_iff_bijective.mp
  intro a b e
  have he := congrArg Fin.val e
  unfold orderRow at he
  apply Fin.ext
  split_ifs at he <;> (try dsimp only at he) <;> omega

def symbol (i : Fin m) : Fin m :=
  if _e : 2*i.val < m then ⟨2*i.val,by omega⟩ else ⟨2*i.val+1-m-m%2,by omega⟩

omit [NeZero m] in
theorem symbol_inj : Function.Injective (@symbol m) := by
  intro a b e
  have he := congrArg Fin.val e
  unfold symbol at he
  apply Fin.ext
  split_ifs at he <;> dsimp only at he <;> omega

def lastIndex (m : ℕ) [NeZero m] : Fin m := ⟨m-1,by have := NeZero.ne m; omega⟩

theorem diagonal (i : Fin m) (h : i ≠ lastIndex m) : orderRow i + i = symbol i := by
  have hi : i.val + 1 ≠ m := by
    intro he
    apply h
    apply Fin.ext
    unfold lastIndex
    simp only
    omega
  apply Fin.ext
  change ((orderRow i).val + i.val) % m = (symbol i).val
  by_cases e : 2*i.val < m
  · simp [orderRow,e,symbol]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · have he : m ≤ (orderRow i).val + i.val := by
      unfold orderRow
      split_ifs <;> (try dsimp only) <;> omega
    rw [Nat.mod_eq_sub_mod he,Nat.mod_eq_of_lt (by omega)]
    unfold symbol orderRow
    split_ifs <;> dsimp only <;> omega

def cyclicCore (m : ℕ) [NeZero m] : Core m where
  L i a := orderRow i + a
  rows i := (Equiv.addLeft (orderRow i)).bijective
  cols a := (Equiv.addRight a).bijective.comp order_bij
  r := lastIndex m
  d := symbol
  inj := symbol_inj
  diag := diagonal

omit [NeZero m] in
private theorem relabel {F : Idx m → Space m → Idx m} (h : Latin F) (e : Equiv.Perm (Idx m)) :
    Latin (F ∘ e) := by
  obtain ⟨u,v,s,hu,hv,hd,cover,hr,hc,hit⟩ := h
  exact ⟨u,v,s ∘ e,hu,hv,hd,cover,fun i => hr (e i),
    fun a => (hc a).comp e.bijective,fun i => hit (e i)⟩

/-- The extra report is arbitrary. The other m reports are a cyclic square
on 2m states with a common exceptional edge. -/
theorem cyclic_repair (F : Idx m → Space m → Idx m)
    (h : ∀ i, F (some i) = row i)
    (h0 : ∀ x, (fiber (F none) (F none x)).card = 2) :
    ∃ G : Idx m → Space m → Idx m, Latin G ∧ edits F G ≤ 6*m-2 := by
  let e := Equiv.ofBijective (Option.map (@orderRow m)) (mapped _ order_bij.1)
  let T := repair (cyclicCore m)
  refine ⟨T ∘ e.symm,relabel (latin_repair _) e.symm,?_⟩
  have he := repair_bound (cyclicCore m) (F ∘ e) (by
    intro i
    change F (some (orderRow i)) = _
    rw [h]
    rfl) h0
  unfold edits at he ⊢
  rw [← Equiv.sum_comp e (fun i => rowCost (F i) ((T ∘ e.symm) i))]
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using he

end Prolong


namespace Pinned

theorem scale_ge (m : ℕ) [NeZero m] : (m : ℝ) + 2 ≤ scale (@family m _) := by
  have h1 : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h2 : 0 < (m : ℝ) + 1 := by linarith
  have a := mul_div_cancel₀ (1 : ℝ) h1.ne'
  have b := mul_div_cancel₀ (1 : ℝ) h2.ne'
  unfold scale
  rw [exact_price]
  apply le_of_mul_le_mul_left _ h1
  have he : (m : ℝ) * (((m : ℝ)+1)^3 * ((1 - 1 / ((m : ℝ)+1)) - (1 - 1 / (m : ℝ)))) =
      ((m : ℝ)+1)^2 := by
    calc
      _ = ((m : ℝ)+1)^3 * (m * (1 / (m : ℝ))) -
          m * ((m : ℝ)+1)^2 * (((m : ℝ)+1) * (1 / ((m : ℝ)+1))) := by ring
      _ = _ := by rw [a,b]; ring
  rw [he]
  linarith

/-- The optimal uniform coefficient on the pinned cyclic sequence is six. -/
theorem six_iff (C : ℝ) (hc : 0 ≤ C) :
    (∀ (m : ℕ) (inst : NeZero m), ∃ G : Idx m → Space m → Idx m, Latin G ∧
      (edits (@family m inst) G : ℝ) ≤ C * scale (@family m inst)) ↔ 6 ≤ C := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨m,inst,_,bad⟩ := necessary_six C hc ht 0
    obtain ⟨G,hg,le⟩ := h m inst
    exact (bad G hg).not_ge le
  · intro h m inst
    obtain ⟨G,hg,hu⟩ := Prolong.cyclic_repair (@family m inst) (fun _ => rfl) (perfect none)
    refine ⟨G,hg,?_⟩
    have hb : (edits family G : ℝ) ≤ 6*m+2 := by
      exact_mod_cast (show edits family G ≤ 6*m+2 by omega)
    have hs := scale_ge m
    have hm : 0 ≤ (m : ℝ) := by positivity
    exact le_trans (by linarith : (edits family G : ℝ) ≤ 6 * scale (@family m inst))
      (mul_le_mul_of_nonneg_right h (by linarith))

end Pinned


namespace Prolong
open Pinned
variable {m : ℕ}

/-- Repeating any core row gives exactly the old ceiling. -/
theorem core_price (C : Core m) (F : Idx m → Space m → Idx m)
    (h : ∀ i, F (some i) = report (Option.map (C.L i)))
    (j : Fin m) (hj : F none = F (some j)) :
    (price F : ℝ) = 1 - 1 / (m : ℝ) := by
  let : Nonempty (Fin m) := ⟨j⟩
  apply le_antisymm
  · apply (sharp _ _).mp
    have hh := report_count_bound (fun i : Fin m => F (some i))
    rw [Fintype.card_fin] at hh
    intro p q hp hq
    obtain ⟨w,hw,hw'⟩ := hh p q hp hq
    refine ⟨w,hw,?_⟩
    rintro (_|i)
    · rw [hj]; exact hw' j
    · exact hw' i
  · have ht : Trade (fun i : Fin m => F (some i))
        (spread (fun a : Fin m => (true,some a))) (spread (fun a : Fin m => (false,some a))) := by
      refine square_trade _ _ C.L C.rows C.cols ?_
      intro i a b
      simp [h,report]
    have hg := ((price_iff F _).mp le_rfl).2
    obtain ⟨w,hw,hw'⟩ := hg _ _ ht.1 ht.2.1
    have he := trade_lower _ ht (ε := (price F : ℝ)) ⟨w,hw,fun i => hw' (some i)⟩
    simpa using he

theorem core_six (C : Core m) (F : Idx m → Space m → Idx m)
    (h : ∀ i, F (some i) = report (Option.map (C.L i)))
    (j : Fin m) (hj : F none = F (some j)) :
    Latin (repair C) ∧ (edits F (repair C) : ℝ) ≤ 6 * Pinned.scale F := by
  let : NeZero m := ⟨by have := j.isLt; omega⟩
  have hc : ∀ x, (fiber (F none) (F none x)).card = 2 := by
    rw [hj,h]
    exact report_cell (mapped _ (C.rows j).1)
  have hu := repair_bound C F h hc
  have hs : Pinned.scale F = Pinned.scale (@family m _) := by
    unfold Pinned.scale
    rw [core_price C F h j hj,exact_price]
  refine ⟨latin_repair C,?_⟩
  rw [hs]
  have hb : (edits F (repair C) : ℝ) ≤ 6*m := by
    exact_mod_cast (show edits F (repair C) ≤ 6*m by omega)
  linarith [scale_ge m]

end Prolong

#print axioms Prolong.rows
#print axioms Prolong.transpose_eq
#print axioms Prolong.columns
#print axioms Prolong.latin_repair
#print axioms Prolong.report_cell
#print axioms Prolong.repair_bound
#print axioms Prolong.order_bij
#print axioms Prolong.symbol_inj
#print axioms Prolong.diagonal
#print axioms Prolong.cyclic_repair
#print axioms Pinned.scale_ge
#print axioms Pinned.six_iff
#print axioms Prolong.core_price
#print axioms Prolong.core_six
#print axioms broken_edge
#print axioms shared_edge_bound
#print axioms Pinned.perfect
#print axioms Pinned.exact_price
#print axioms Pinned.lower
#print axioms Pinned.scale_le
#print axioms Pinned.refute_two
#print axioms Pinned.necessary_six
#print axioms row_triangle
#print axioms Pinned.varied_perfect
#print axioms Pinned.distinct
#print axioms Pinned.varied_lower
#print axioms Pinned.varied_price
#print axioms Pinned.distinct_barrier
#print axioms partner_capacity
#print axioms matching_diameter
#print axioms Blocks.target_latin
#print axioms Blocks.distinct
#print axioms Blocks.perfect
#print axioms Blocks.lower
#print axioms Blocks.exact_edits
#print axioms Blocks.price_lower
#print axioms cell_cover_bound
#print axioms Blocks.exact_price
#print axioms Blocks.no_uniform_stability
#print axioms Latin.cell
#print axioms constant_cost
#print axioms damaged_price
#print axioms damaged_distance
#print axioms best_repair
#print axioms profile_exact
#print axioms edits_zero
#print axioms zero_radius
#print axioms Latin.unique
#print axioms repeated_row
#print axioms matching_upper
#print axioms repeated_price
#print axioms repeated_distance
#print axioms Trade.latin
#print axioms Latin.trade
#print axioms latin_iff
#print axioms stability
#print axioms near_extremal
#print axioms stability_sharp
#print axioms boundary_failure
#print axioms rational_adversary
#print axioms worst_pair
#print axioms trade_lower
#print axioms extremal_iff
#print axioms Trade.symm
#print axioms Trade.atom_bound
#print axioms Trade.combined
#print axioms extremal_size
#print axioms cyclic_extremal
#print axioms Trade.tight
#print axioms ray_test
#print axioms ray_ok
#print axioms priceOn_iff
#print axioms price_iff
#print axioms sharp
#print axioms price_mono
#print axioms price_congr
#print axioms order_independent
end FinitePrice
