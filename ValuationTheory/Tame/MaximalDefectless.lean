/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FiniteExtensionMaximal
public import ValuationTheory.Tame.FiniteInseparability

/-!
# Maximal and spherically complete fields are defectless

Over a spherically complete valued field, a maximal valuation-independent family
in any finite extension spans the extension and therefore forms a valuation basis.
Combined with henselianity, this implies that every spherically complete valued
field—and hence every maximal valued field—is henselian defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.4,
  Theorem 11.27 and Corollary 11.29.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

/-- Every finite extension of a spherically complete valued field admits a
valuation basis. (Kuhlmann, Theorem 11.27) -/
theorem exists_isValuationBasis_of_isSphericallyComplete
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L]
    (hK : IsSphericallyComplete (K := K)) :
    ∃ (n : ℕ) (b : Fin n → L), IsValuationBasis (K := K) b := by
  obtain ⟨n, b, hb, hmax⟩ := exists_maximal_valuationIndependentFamily (K := K) (L := L)
  have hspan := span_eq_top_of_maximal_valuationIndependent hK hb hmax
  exact ⟨n, b, hb.1, hspan, hb.2⟩

variable {K : Type u} [Field K] [ValuativeRel K]

/-- **Kuhlmann, Theorem 11.27**: every spherically complete valued field is
defectless. -/
theorem IsSphericallyComplete.isDefectless
    (hK : IsSphericallyComplete (K := K)) :
    IsDefectless K := by
  have : IsHenselian K := hK.isMaximalField.isHenselian
  refine ⟨fun L _ ↦ ?_⟩
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField L
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  obtain ⟨n, b, hb⟩ :=
    exists_isValuationBasis_of_isSphericallyComplete (K := K) (L := L) hK
  exact isDefectlessIn_of_isValuationBasis hb

/-- **Kuhlmann, Corollary 11.29**: every maximal valued field is defectless. -/
theorem IsMaximalField.isDefectless (hK : IsMaximalField K) :
    IsDefectless K :=
  hK.isSphericallyComplete.isDefectless

/-- Every maximal valued field is inseparably defectless. (Kuhlmann, Corollary 11.29) -/
theorem IsMaximalField.isInseparablyDefectless (hK : IsMaximalField K) :
    IsInseparablyDefectless K := by
  have := hK.isDefectless
  exact IsDefectless.isInseparablyDefectless

end ValuativeRel
