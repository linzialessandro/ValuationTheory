/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningMaximal
public import ValuationTheory.Tame.ValuationBasis
public import ValuationTheory.Tame.FiniteInseparability

/-!
# Defectlessness under coarsening (Kuhlmann, §14.6)

A finite defectless extension remains defectless after coarsening: a
valuation basis for the original valuation is a valuation basis for every
coarsening.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Lemma 14.26.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [v : ValuativeRel K] [hv : IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- Helper for Kuhlmann Lemma 14.26. -/
lemma isCoarsening_intermediateField
    {w : ValuativeRel K} (h : IsCoarsening v w)
    (hw : @IsHenselian K _ w) (L : IntermediateField K K̃) :
    IsCoarsening
      (@ValuativeRel.comap L K̃ _ _
        (@absoluteValuativeRel K _ v hv) (algebraMap L K̃))
      (@ValuativeRel.comap L K̃ _ _
        (@absoluteValuativeRel K _ w hw) (algebraMap L K̃)) :=
  isCoarsening_comap_absolute (v := v) (hv := hv) h hw L

omit v hv in
/-- A valuation basis for `v` is a valuation basis for any coarsening. (Kuhlmann, Lemma 14.26) -/
theorem isValuationBasis_of_coarsening
    {L : Type u} [Field L] [Algebra K L]
    {v w : ValuativeRel K} {vL wL : ValuativeRel L}
    (hKL : @ValuativeExtension K L _ _ w wL _)
    (hcL : IsCoarsening vL wL)
    {ι : Type*} [Fintype ι] {b : ι → L}
    (hb : letI := v; letI := vL; IsValuationBasis (K := K) b) :
    letI := w; letI := wL; letI := hKL
    IsValuationBasis (K := K) b := by
  refine ⟨hb.1, hb.2.1, fun c ↦ ?_⟩
  have hvb := hb.2.2 c
  have hle : ∀ i,
      @valuation L _ wL (algebraMap K L (c i) * b i) ≤
        @valuation L _ wL (∑ j, algebraMap K L (c j) * b j) := by
    intro i
    have hterm : @valuation L _ vL (algebraMap K L (c i) * b i) ≤
        @valuation L _ vL (∑ j, algebraMap K L (c j) * b j) := by
      rw [hvb]
      exact Finset.le_sup (f := fun j ↦
        @valuation L _ vL (algebraMap K L (c j) * b j))
        (Finset.mem_univ i)
    have hvle : vL.vle (algebraMap K L (c i) * b i)
        (∑ j, algebraMap K L (c j) * b j) := by
      let := vL
      exact ((valuation L).vle_iff_le).mpr hterm
    let := wL
    exact ((valuation L).vle_iff_le).mp (hcL _ _ hvle)
  refine le_antisymm ?_ (Finset.sup_le fun i _ ↦ hle i)
  let := wL
  exact (valuation L).map_sum_le fun i _ ↦
    Finset.le_sup (f := fun j ↦
      valuation L (algebraMap K L (c j) * b j)) (Finset.mem_univ i)

/-- Finite defectless extensions remain defectless after coarsening
(Kuhlmann, §14.6, used in Lemma 14.26). -/
theorem isDefectlessIn_of_coarsening
    {w : ValuativeRel K} (h : IsCoarsening v w)
    (hw : @IsHenselian K _ w)
    (L : IntermediateField K K̃) [FiniteDimensional K L]
    (hdef :
      letI := v; letI := hv
      letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L K̃)
      IsDefectlessIn K L) :
    (letI := w; letI := hw
     letI := absoluteValuativeRel K
     letI := ValuativeRel.comap (algebraMap L K̃)
     IsDefectlessIn K L) := by
  let := v
  let := hv
  let vA := @absoluteValuativeRel K _ v hv
  let wA := @absoluteValuativeRel K _ w hw
  let vL := @ValuativeRel.comap L K̃ _ _ vA (algebraMap L K̃)
  let wL := @ValuativeRel.comap L K̃ _ _ wA (algebraMap L K̃)
  have hVL : @ValuativeExtension K L _ _ v vL _ := by
    let := v; let := hv; let := vA; let := vL
    have := absoluteValuativeExtension K
    exact valuativeExtension_of_intermediateField L
  have hWL : @ValuativeExtension K L _ _ w wL _ := by
    let := w; let := hw; let := wA; let := wL
    have := absoluteValuativeExtension K
    exact valuativeExtension_of_intermediateField L
  have hsubv : @Subsingleton (@extensions K L _ _ _ v) := by
    let := v; let := hv
    exact IsHenselian.subsingleton_extensions
  have hsubw : @Subsingleton (@extensions K L _ _ _ w) := by
    let := w; let := hw
    exact IsHenselian.subsingleton_extensions
  obtain ⟨b, hb⟩ := by
    let := v; let := hv; let := vA; let := vL; let := hVL; let := hsubv
    exact exists_isValuationBasis_of_isDefectlessIn hdef
  have hbw : letI := w; letI := wL; letI := hWL
      IsValuationBasis (K := K) b :=
    isValuationBasis_of_coarsening (v := v) (vL := vL) hWL
      (isCoarsening_intermediateField h hw L) hb
  let := w; let := hw; let := wA; let := wL; let := hWL; let := hsubw
  exact isDefectlessIn_of_isValuationBasis hbw

end ValuativeRel
