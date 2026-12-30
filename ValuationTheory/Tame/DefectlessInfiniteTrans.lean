/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.DefectlessInfinite
public import ValuationTheory.Tame.ValuationBasis

/-!
# Infinite transitivity of defectlessness

A finite compositum can be approximated by a finite subextension that
preserves degree, ramification index, and inertia degree. Combined with
tower transitivity this yields defectlessness of finite subextensions.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Value-group representatives of a finite compositum. (Kuhlmann, Lemma 14.1) -/
theorem exists_valueGroup_representatives
    (E F : IntermediateField K K̃) [FiniteDimensional K F] :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel E
    let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    letI := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
    haveI := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
    haveI := finiteDimensional_extendScalars_sup_left E F
    ∃ z : Fin (ramificationIdx E N) → N,
      (∀ i, z i ≠ 0) ∧
        ∀ i j, i ≠ j →
          ∀ c : E, c ≠ 0 →
            valuation N (z i) ≠
              valuation N (algebraMap E N c) * valuation N (z j) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel E
  let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
  let := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
  have := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
  have := finiteDimensional_extendScalars_sup_left E F
  have : Finite (valueGroupQuotient E N) :=
    finite_valueGroup_quotient (K := E) (L := N)
  have : Fintype (valueGroupQuotient E N) := Fintype.ofFinite _
  have hcard : Fintype.card (valueGroupQuotient E N) =
      ramificationIdx E N := by
    rw [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let eqv : valueGroupQuotient E N ≃ Fin (ramificationIdx E N) :=
    Fintype.equivFinOfCardEq hcard
  have hz_ex : ∀ i, ∃ z : N, z ≠ 0 ∧
      valuation N z =
        ((eqv.symm i).out : ValueGroupWithZero N) := by
    intro i
    obtain ⟨z, hz⟩ := valuation_surjective (K := N)
      ((eqv.symm i).out : ValueGroupWithZero N)
    refine ⟨z, ?_, hz⟩
    intro hz0
    exact ((eqv.symm i).out).ne_zero (by simpa [hz0] using hz.symm)
  choose z hz0 hz using hz_ex
  refine ⟨z, hz0, ?_⟩
  intro i j hij c hc hval
  have hmul :
      valuation N (algebraMap E N c * z j) =
        valuation N (algebraMap E N (1 : E) * z i) := by
    rw [map_mul, map_one, one_mul]
    exact hval.symm
  have hcoset := quotientMk_eq_of_val_mul_eq (K := E) (L := N)
    hc (one_ne_zero) (hz0 j) (hz0 i) hmul
  have hi : (Units.mk0 (valuation N (z i))
      ((valuation N).ne_zero_iff.mpr (hz0 i)) :
        valueGroupQuotient E N) = eqv.symm i := by
    rw [show Units.mk0 (valuation N (z i)) _ = (eqv.symm i).out by
      ext; simpa using hz i, QuotientGroup.out_eq']
  have hj : (Units.mk0 (valuation N (z j))
      ((valuation N).ne_zero_iff.mpr (hz0 j)) :
        valueGroupQuotient E N) = eqv.symm j := by
    rw [show Units.mk0 (valuation N (z j)) _ = (eqv.symm j).out by
      ext; simpa using hz j, QuotientGroup.out_eq']
  exact hij ((eqv.symm).injective (hi.symm.trans (hcoset.symm.trans hj)))

omit [ValuativeRel K] in
/-- A finite set of compositum elements lies in a finite approximation that
also contains a prescribed finite subfield of `E`. (Kuhlmann, Lemma 14.1) -/
theorem exists_finite_approx_containing
    (E F : IntermediateField K K̃) [FiniteDimensional K F]
    (E0 : IntermediateField K K̃) [FiniteDimensional K E0] (hE0 : E0 ≤ E)
    (s : Finset (E ⊔ F : IntermediateField K K̃)) :
    ∃ E1 : IntermediateField K K̃,
      FiniteDimensional K E1 ∧ E0 ≤ E1 ∧ E1 ≤ E ∧
        ∀ x ∈ s, (x : K̃) ∈ (E1 ⊔ F : IntermediateField K K̃) := by
  obtain ⟨E', hfin, hE'E, hs⟩ :=
    exists_finiteDimensional_le_sup_of_finset E F s
  refine ⟨E0 ⊔ E', IntermediateField.finiteDimensional_sup E0 E',
    le_sup_left, sup_le hE0 hE'E, ?_⟩
  intro x hx
  exact (sup_le_sup_right (le_sup_right : E' ≤ E0 ⊔ E') F) (hs x hx)

end ValuativeRel
