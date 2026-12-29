/-
Copyright (c) 2026 Michael Stoll, Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Ralf Stephan
-/
module

public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.Order.Northcott

import Mathlib.Data.Fintype.Pi

/-!
# Results on the Northcott property for heights

Assume that `K` is a field with a family of admissible absolute values that satisfies
the Northcott property for `mulHeight₁`.
We provide instances showing that `K` also satisfies the Northcott property

* for `logHeight₁`,
* for `Projectivization.mulHeight`,
* for `Projectivization.logHeight`.

The projective-space argument is adapted from Ralf Stephan's
[TauCeti proof](https://github.com/TauCetiProject/TauCeti/blob/3b8e3a1a5e2eba91c26ce3194549ead045dc29af/TauCeti/NumberTheory/Height/Northcott.lean),
originally developed in [Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/blob/e443c2479e19f7665b31d8e94e2317c8ced1ca06/ArithmeticHeights/Northcott.lean)
(licensed under Apache 2.0). The proof normalizes one nonzero coordinate and bounds all ratios
by the tuple height using the native height API.
-/

namespace Height

public section

open Real Northcott

variable {K : Type*} [Field K]

/-- A field that satisfies the Northcott property for `mulHeight₁` also does for `logHeight₁`. -/
instance [AdmissibleAbsValues K] [Northcott (mulHeight₁ (K := K))] :
    Northcott (logHeight₁ (K := K)) :=
  comp_of_bddAbove mulHeight₁ log fun B ↦ bddAbove_def.mpr ⟨exp B, fun _ ↦ le_exp_of_log_le⟩

end

end Height

namespace Projectivization

public section

open Height Real

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- Projective multiplicative height has the Northcott property whenever scalar multiplicative
height does. -/
instance instNorthcottMulHeight [Northcott (mulHeight₁ (K := K))] :
    Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le B := by
    have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
      Set.Finite.pi' fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B
    have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
        Set {w : ι → K // w ≠ 0}).Finite :=
      hpi.preimage Subtype.val_injective.injOn
    refine (hsub.image (mk' K)).subset ?_
    rintro x hx
    obtain ⟨i₀, hi₀⟩ : ∃ i, x.rep i ≠ 0 := Function.ne_iff.mp x.rep_ne_zero
    let v : ι → K := (x.rep i₀)⁻¹ • x.rep
    have hv : v ≠ 0 := by simp [v, hi₀, x.rep_ne_zero]
    refine ⟨⟨v, hv⟩, fun i ↦ ?_, ?_⟩
    · change mulHeight₁ (v i) ≤ B
      rw [show v i = x.rep i / x.rep i₀ by simp [v, div_eq_mul_inv, mul_comm],
        mulHeight₁_div_eq_mulHeight]
      have hpair : ![x.rep i, x.rep i₀] = x.rep ∘ ![i, i₀] := by
        ext j
        fin_cases j <;> rfl
      rw [hpair]
      refine (mulHeight_comp_le _ _).trans ?_
      rw [← mulHeight_mk x.rep_ne_zero, x.mk_rep]
      exact hx
    · change mk K v hv = x
      calc
        _ = mk K x.rep x.rep_ne_zero :=
          (mk_eq_mk_iff' K v x.rep hv x.rep_ne_zero).2 ⟨(x.rep i₀)⁻¹, rfl⟩
        _ = x := x.mk_rep

/-- Projective logarithmic height has the Northcott property whenever projective multiplicative
height does. -/
instance instNorthcottLogHeight [Northcott (mulHeight (K := K) (ι := ι))] :
    Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩

end

end Projectivization
