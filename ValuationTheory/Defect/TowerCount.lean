/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.Defect.Tower

/-! # Maximal splitting in towers -/

public section

namespace ValuativeRel

variable (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
  [Algebra K L] [IsScalarTower K E L] [ValuativeRel K] [FiniteDimensional K L]

/-- A valuation has as many extensions to the top of a finite tower as the total degree
if and only if it has the maximal number of extensions to the intermediate field and
each of those extensions has the maximal number of extensions to the top. -/
theorem natCard_extensions_eq_finrank_tower_iff :
    Nat.card (extensions K L) = Module.finrank K L ↔
      Nat.card (extensions K E) = Module.finrank K E ∧
      ∀ w : extensions K E, letI := w.1; Nat.card (extensions E L) = Module.finrank E L := by
  have : FiniteDimensional K E := FiniteDimensional.left K E L
  have : FiniteDimensional E L := FiniteDimensional.right K E L
  let : Fintype (extensions K E) := Fintype.ofFinite _
  let : ∀ w : extensions K E, Fintype (letI := w.1; extensions E L) :=
    fun w ↦ letI := w.1; Fintype.ofFinite _
  let f : extensions K E → ℕ := fun w ↦ letI := w.1; Nat.card (extensions E L)
  have hs : Nat.card (extensions K L) = ∑ w, f w := by
    rw [Nat.card_congr (extensionsEquivSigma K E L), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    exact Finset.sum_congr rfl fun w _ ↦ Nat.card_eq_fintype_card.symm
  have hb : ∀ w, f w ≤ Module.finrank E L := fun w ↦ by
    let := w.1
    exact natCard_extensions_le_finrank E L
  have hc : (∑ _w : extensions K E, Module.finrank E L) =
      Nat.card (extensions K E) * Module.finrank E L := by
    simp [Nat.card_eq_fintype_card]
  rw [hs, ← Module.finrank_mul_finrank K E L]
  constructor
  · intro h
    have he := (Finset.sum_le_sum fun w _ ↦ hb w).antisymm
      (hc.trans_le ((Nat.mul_le_mul_right _ (natCard_extensions_le_finrank K E)).trans_eq h.symm))
    exact ⟨Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hc.symm.trans (he.symm.trans h)),
      fun w ↦ (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hb i).mp he w (Finset.mem_univ w)⟩
  · rintro ⟨h, hw⟩
    exact (Finset.sum_congr rfl fun w _ ↦ show f w = Module.finrank E L from hw w).trans
      (hc.trans (congrArg (· * Module.finrank E L) h))

end ValuativeRel
