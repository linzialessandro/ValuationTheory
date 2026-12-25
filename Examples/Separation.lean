/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import ValuationTheory.Separation

/-! # Separating extensions by strict valuation inequalities -/

open ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B C : ValuationSubring L}

-- The same element has value strictly below one and strictly above one, respectively.
example [Algebra.IsAlgebraic K L] (hB : B ∈ A.lyingOver L) (hC : C ∈ A.lyingOver L)
    (hne : B ≠ C) : ∃ x : L, B.valuation x < 1 ∧ 1 < C.valuation x := by
  obtain ⟨x, hx, hx'⟩ := exists_mem_nonunits_notMem_of_ne hB hC hne
  exact ⟨x, B.mem_nonunits_iff.mp hx, lt_of_not_ge (mt (C.valuation_le_one_iff x).mp hx')⟩

-- A witness for nonuniqueness must move the element.
example [Normal K L] (hB : B ∈ A.lyingOver L) (h : ¬ Subsingleton (A.lyingOver L)) :
    ∃ (σ : Gal(L/K)) (x : L), σ x ≠ x ∧ B.valuation x < 1 ∧ 1 < B.valuation (σ x) := by
  obtain ⟨σ, x, hx, hout⟩ := (not_subsingleton_lyingOver_iff_exists_conjugate_notMem hB).mp h
  refine ⟨σ, x, ?_, B.mem_nonunits_iff.mp hx, lt_of_not_ge (mt (B.valuation_le_one_iff _).mp hout)⟩
  exact fun he ↦ hout (he.symm ▸ B.nonunits_subset hx)

-- It suffices to check that conjugates of nonunits stay in the valuation ring.
example [Normal K L] (hB : B ∈ A.lyingOver L)
    (h : ∀ (σ : Gal(L/K)) (x : L), x ∈ B.nonunits → σ x ∈ B) :
    Subsingleton (A.lyingOver L) := by
  by_contra hne
  obtain ⟨σ, x, hx, hout⟩ := (not_subsingleton_lyingOver_iff_exists_conjugate_notMem hB).mp hne
  exact hout (h σ x hx)
