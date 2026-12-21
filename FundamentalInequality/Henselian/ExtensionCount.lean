/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import FundamentalInequality.Henselian.DecompositionFieldProps

/-! # Counting valuation extensions in normal extensions -/

public section

namespace ValuativeRel

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
  [FiniteDimensional K L] [ValuativeRel K]

/-- In a finite normal extension, the number of valuation extensions divides the degree.
Indeed, it is the degree of the decomposition field of any one extension. -/
theorem natCard_extensions_dvd_finrank :
    Nat.card (extensions K L) ∣ Module.finrank K L := by
  obtain ⟨w, hw⟩ := Classical.choice (inferInstance : Nonempty (extensions K L))
  let _ := w
  have : ValuativeExtension K L := hw
  rw [natCard_extensions_eq_finrank_decompositionField]
  exact ⟨_, (Module.finrank_mul_finrank K (decompositionField K (L := L)) L).symm⟩

/-- In a normal extension of prime degree, a valuation extends uniquely or has as many
extensions as the degree. -/
theorem natCard_extensions_eq_one_or_eq_finrank_of_prime (hp : (Module.finrank K L).Prime) :
    Nat.card (extensions K L) = 1 ∨ Nat.card (extensions K L) = Module.finrank K L :=
  hp.eq_one_or_self_of_dvd _ (natCard_extensions_dvd_finrank K L)

end ValuativeRel
