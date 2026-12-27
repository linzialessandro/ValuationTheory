/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.Ostrowski.Sum

/-! # Maximal number of valuation extensions -/

public section

namespace ValuativeRel

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
  [FiniteDimensional K L]

/-- If the number of extensions equals the degree, each extension has ramification index
and inertia degree one. Indeed, every summand in the fundamental inequality is at least one,
so equality of the two bounds forces equality term by term. -/
theorem extensionRamificationIdx_eq_one_and_extensionInertiaDeg_eq_one_of_natCard_eq_finrank
    (h : Nat.card (extensions K L) = Module.finrank K L) (w : extensions K L) :
    extensionRamificationIdx w = 1 ∧ extensionInertiaDeg w = 1 := by
  let : Fintype (extensions K L) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones] at h
  have hl := fun i (_ : i ∈ (Finset.univ : Finset (extensions K L))) ↦
    one_le_extensionRamificationIdx_mul_extensionInertiaDeg i
  have he := (Finset.sum_le_sum hl).antisymm
    ((sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L).trans_eq h.symm)
  have hw := (Finset.sum_eq_sum_iff_of_le hl).mp he w (Finset.mem_univ w)
  exact ⟨Nat.eq_one_of_dvd_one ⟨_, hw⟩, Nat.eq_one_of_dvd_one ⟨_, hw.trans (Nat.mul_comm _ _)⟩⟩

end ValuativeRel

namespace ValuativeExtension

open ValuativeRel

/-- Every extension of the valuation is immediate when the number of extensions equals
the field degree. No normality or separability assumption is needed. -/
theorem isImmediate_of_natCard_extensions_eq_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [w : ValuativeRel L] [hw : ValuativeExtension K L]
    [FiniteDimensional K L] (h : Nat.card (extensions K L) = Module.finrank K L) :
    IsImmediate K L :=
  isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
    (extensionRamificationIdx_eq_one_and_extensionInertiaDeg_eq_one_of_natCard_eq_finrank h ⟨w, hw⟩)

end ValuativeExtension
