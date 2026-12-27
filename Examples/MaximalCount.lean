/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import ValuationTheory.Ostrowski.MaximalCount

/-! # Consequences of attaining the maximal number of valuation extensions -/

open ValuativeRel ValuativeExtension
open scoped ValuativeRel

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
  [FiniteDimensional K L]

-- The fundamental inequality becomes an equality, without choosing a valuation on L.
example [Fintype (extensions K L)] (h : Nat.card (extensions K L) = Module.finrank K L) :
    ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
      Module.finrank K L := by
  rw [← h, Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  obtain ⟨he, hf⟩ :=
    extensionRamificationIdx_eq_one_and_extensionInertiaDeg_eq_one_of_natCard_eq_finrank h w
  rw [he, hf, one_mul]

variable [ValuativeRel L] [ValuativeExtension K L]

-- The chosen extension induces a surjection on residue fields.
example (h : Nat.card (extensions K L) = Module.finrank K L) :
    Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) :=
  (isImmediate_of_natCard_extensions_eq_finrank h).2

-- A single non-immediate extension forces strict inequality.
example (h : ¬ IsImmediate K L) :
    Nat.card (extensions K L) < Module.finrank K L :=
  lt_of_le_of_ne (natCard_extensions_le_finrank K L)
    fun he ↦ h (isImmediate_of_natCard_extensions_eq_finrank he)
