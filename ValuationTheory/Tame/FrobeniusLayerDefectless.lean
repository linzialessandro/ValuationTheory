/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusLayerRamification
public import ValuationTheory.Tame.ValuationBasis
public import ValuationTheory.Conjugacy

/-!
# Defectlessness under Frobenius on intermediate fields

A finite purely inseparable extension of intermediate fields is defectless if
and only if its Frobenius image is defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Frobenius preserves defectlessness of a finite purely inseparable extension
of intermediate fields. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_iff_frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    [FiniteDimensional F (IntermediateField.extendScalars hFL)]
    [IsPurelyInseparable F (IntermediateField.extendScalars hFL)]
    [IsPurelyInseparable (frobeniusImageSubfield (p := p) F)
      (frobeniusImageOver (p := p) hFL)] :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    IsDefectlessIn F (IntermediateField.extendScalars hFL) ↔
      IsDefectlessIn (frobeniusImageSubfield (p := p) F)
        (frobeniusImageOver (p := p) hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel F
  let := extendScalarsValuativeRel hFL
  have := valuativeExtension_extendScalars hFL
  let L₀ := IntermediateField.extendScalars hFL
  let Fφ := frobeniusImageSubfield (p := p) F
  let Lφ := frobeniusImageOver (p := p) hFL
  let := subfieldValuativeRel Fφ
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusImageOver hFL
  have : FiniteDimensional Fφ Lφ := (finrank_frobeniusImageOver hFL).1
  have hdeg : Module.finrank Fφ Lφ = Module.finrank F L₀ :=
    (finrank_frobeniusImageOver hFL).2
  have he : ramificationIdx F L₀ = ramificationIdx Fφ Lφ :=
    ramificationIdx_frobeniusImageOver hFL
  have hf : inertiaDeg F L₀ = inertiaDeg Fφ Lφ :=
    inertiaDeg_frobeniusImageOver hFL
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := F) (L := L₀),
    isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := Fφ) (L := Lφ),
    he, hf, hdeg]

end ValuativeRel
