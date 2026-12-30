/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.ConditionalProduct
public import Mathlib.MeasureTheory.Measure.Coupling

/-!
# Conditional products as couplings

The countable-separator construction in `ConditionalProduct` satisfies the native
`Measure.IsCoupling` interface from Shiran Yu's coupling development. Equal separator
pushforwards are precisely the condition for a coupling concentrated on matching fibers.

No topology, standard Borel hypothesis, nonzero fiber mass or probability normalization
is required.
-/

public section

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass γ] [Countable γ]

/-- The conditional product is a coupling whenever its two separator pushforwards coincide. -/
theorem isCoupling_conditionalProduct (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g) :
    (conditionalProduct μ ν f g).IsCoupling μ ν :=
  ⟨map_fst_conditionalProduct μ ν hf hg h, map_snd_conditionalProduct μ ν hf hg h⟩

/-- Equal pushforwards admit precisely a coupling with almost surely matching separator images. -/
theorem exists_isCoupling_iff_map_eq_of_countable (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (∃ ρ : Measure (α × β), ρ.IsCoupling μ ν ∧
      (fun z : α × β => f z.1) =ᵐ[ρ] (fun z => g z.2)) ↔ μ.map f = ν.map g := by
  constructor
  · rintro ⟨ρ, hρ, hae⟩
    exact (exists_coupling_iff_map_eq_of_countable μ ν hf hg).mp
      ⟨ρ, hρ.fst_eq, hρ.snd_eq, hae⟩
  · intro h
    exact ⟨conditionalProduct μ ν f g, isCoupling_conditionalProduct μ ν hf hg h,
      ae_eq_conditionalProduct μ ν hf hg⟩

end MeasureTheory.Measure
