/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Step
public import ValuationTheory.Defect.Tower

/-!
# Lemma 14.1, first equivalences

Defectlessness of every finite subextension of `K^{1/p} / K` is equivalent to
defectlessness of every finite subextension of `K / K^p`. An inseparably
defectless field satisfies both.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Every finite subextension of `K^{1/p} / K` is defectless. (Kuhlmann, Lemma 14.1) -/
def IsDefectlessInPthRootField : Prop :=
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
    L ≤ pthRootField K → IsDefectlessIn K L

/-- Every finite subextension of `K / K^p` is defectless. (Kuhlmann, Lemma 14.1) -/
def IsDefectlessOverPthPowers : Prop :=
  letI := pthPowersValuativeRel K p
  ∀ (M : IntermediateField (pthPowers K p) K)
    [FiniteDimensional (pthPowers K p) M],
    IsDefectlessIn (pthPowers K p) M

/-- Finite subextensions of `K^{1/p} / K` and of `K / K^p` are defectless
together. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessInPthRootField_iff_overPthPowers :
    IsDefectlessInPthRootField (K := K) (p := p) ↔
      IsDefectlessOverPthPowers (K := K) (p := p) := by
  constructor
  · intro h M _
    have : FiniteDimensional K (frobeniusPreimageField (K := K) (p := p) M) :=
      finiteDimensional_frobeniusPreimageField M
    have hL := h (frobeniusPreimageField M)
      (frobeniusPreimageField_le_pthRootField M)
    exact (isDefectlessIn_iff_frobeniusPreimageField M).mpr hL
  · intro h L _ hL
    have := finiteDimensional_frobeniusImage L hL
    have hM := h (frobeniusImage L hL)
    exact (isDefectlessIn_iff_frobeniusImage L hL).mpr hM

/-- An inseparably defectless field is defectless in every finite subextension
of `K^{1/p} / K`. (Kuhlmann, Lemma 14.1) -/
theorem IsInseparablyDefectless.isDefectlessInPthRootField
    (h : IsInseparablyDefectless K) :
    IsDefectlessInPthRootField (K := K) (p := p) :=
  fun L _ hL ↦ isDefectlessIn_of_le_pthRootField h L hL

/-- An inseparably defectless field is defectless in every finite subextension
of `K / K^p`. (Kuhlmann, Lemma 14.1) -/
theorem IsInseparablyDefectless.isDefectlessOverPthPowers
    (h : IsInseparablyDefectless K) :
    IsDefectlessOverPthPowers (K := K) (p := p) :=
  (isDefectlessInPthRootField_iff_overPthPowers (K := K) (p := p)).mp
    h.isDefectlessInPthRootField

end ValuativeRel
