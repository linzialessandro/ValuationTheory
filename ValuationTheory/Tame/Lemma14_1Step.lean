/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusInertia
public import ValuationTheory.Tame.ValuationBasis

/-!
# One Frobenius step of Lemma 14.1

A finite subextension of `K^{1/p} / K` is defectless if and only if its
Frobenius image is defectless over `K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Defectlessness of a finite subextension of `K^{1/p} / K` is equivalent to
defectlessness of its Frobenius image over `K^p`. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_iff_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L] :
    letI := pthPowersValuativeRel K p
    IsDefectlessIn K L ↔
      IsDefectlessIn (pthPowers K p) (frobeniusImage L hL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  have : IsPurelyInseparable K L :=
    isPurelyInseparable_of_le_pthRootField L hL
  have : IsPurelyInseparable (pthPowers K p) M :=
    isPurelyInseparable_pthPowersIntermediate M
  have : FiniteDimensional (pthPowers K p) M :=
    finiteDimensional_frobeniusImage L hL
  have hdeg : Module.finrank (pthPowers K p) M = Module.finrank K L :=
    (finrank_frobeniusImage L hL).2
  have he : ramificationIdx K L = ramificationIdx (pthPowers K p) M :=
    ramificationIdx_frobeniusImage L hL
  have hf : inertiaDeg K L = inertiaDeg (pthPowers K p) M :=
    inertiaDeg_frobeniusImage L hL
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := K) (L := L),
    isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := pthPowers K p) (L := M),
    he, hf, hdeg]

/-- Defectlessness of a finite subextension of `K / K^p` is equivalent to
defectlessness of its Frobenius preimage over `K`. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_iff_frobeniusPreimageField
    (M : IntermediateField (pthPowers K p) K)
    [FiniteDimensional (pthPowers K p) M] :
    letI := pthPowersValuativeRel K p
    IsDefectlessIn (pthPowers K p) M ↔
      IsDefectlessIn K (frobeniusPreimageField M) := by
  let := pthPowersValuativeRel K p
  let L := frobeniusPreimageField (K := K) (p := p) M
  have hL : L ≤ pthRootField K :=
    frobeniusPreimageField_le_pthRootField M
  have : FiniteDimensional K L :=
    finiteDimensional_frobeniusPreimageField M
  have himg : frobeniusImage L hL = M :=
    frobeniusImage_preimageField M
  have hstep := isDefectlessIn_iff_frobeniusImage (K := K) (p := p) L hL
  rw [hstep]
  exact (isDefectlessIn_congr (IntermediateField.equivOfEq himg)).symm

end ValuativeRel
