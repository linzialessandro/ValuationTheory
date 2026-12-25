/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import Examples.ArtinSchreierDefect.ResidueGeneral
import Examples.PadicSqrtP.Stage3
import ValuationTheory.Defect.Tower
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Examples of the defect and defectless extensions (Stage 6A)

Worked checks exercising Stage 6A (`ValuationTheory.Defect.Basic`, `Defectless`, and `Tower`):

* For every prime `p`, the Artin–Schreier defect extension
  `ArtinSchreierDefect.General.Extension p / ArtinSchreierDefect.Hull p` is not defectless
  (`¬ IsDefectlessIn`), its base is not a defectless field (`¬ IsDefectless`), and every embedded
  copy `φ.fieldRange` inside `AlgebraicClosure (Hull p)` has defect `d = p > 1` (reusing the
  strict-inequality computations from `Examples/ArtinSchreierDefect` and `Examples/Ostrowski.lean`).
* For every prime `p`, `ℚ_[p](√p) / ℚ_[p]` is defectless (`IsDefectlessIn`), `ℚ_[p]` is a
  defectless field (`IsDefectless`), and every embedded copy of `ℚ_[p](√p)` inside
  `AlgebraicClosure ℚ_[p]` has defect `d = 1` (reusing `Examples/PadicSqrtP`).
* Separable DVR defectlessness and Lemma 11.6 tower transitivity.
-/

-- Artin–Schreier defect family: for every prime `p`, `Hull p` is not defectless in `Extension p`,
-- hence `Hull p` is not a defectless field.
example (p : ℕ) [Fact p.Prime] :
    ¬ ValuativeRel.IsDefectlessIn (ArtinSchreierDefect.Hull p)
        (ArtinSchreierDefect.General.Extension p) ∧
      ¬ ValuativeRel.IsDefectless (ArtinSchreierDefect.Hull p) := by
  let K := ArtinSchreierDefect.Hull p
  let L := ArtinSchreierDefect.General.Extension p
  have : Subsingleton (ValuativeRel.extensions K L) :=
    ⟨fun w₁ w₂ ↦ Subtype.ext
      ((ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₁.1, w₁.2⟩).trans
        (ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₂.1, w₂.2⟩).symm)⟩
  have hnot : ¬ ValuativeRel.IsDefectlessIn K L := by
    rw [ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton,
      ArtinSchreierDefect.General.concrete_ramificationIdx p,
      ArtinSchreierDefect.General.concrete_inertiaDeg p,
      ArtinSchreierDefect.extension_degree p, one_mul]
    exact (Fact.out : p.Prime).one_lt.ne
  exact ⟨hnot, fun h ↦ hnot (h.isDefectlessIn L)⟩

-- Artin–Schreier defect family: every embedded copy `E = φ.fieldRange` inside
-- `AlgebraicClosure (Hull p)` has defect `d(E/K, v) = p`, `1 < d(E/K, v)`, and
-- `¬ IsDefectlessIn K E`.
example (p : ℕ) [Fact p.Prime]
    (φ : ArtinSchreierDefect.General.Extension p →ₐ[ArtinSchreierDefect.Hull p]
      AlgebraicClosure (ArtinSchreierDefect.Hull p))
    (v : ValuativeRel.extensions (ArtinSchreierDefect.Hull p) φ.fieldRange) :
    ValuativeRel.defect φ.fieldRange v = (p : ℚ) ∧
      1 < ValuativeRel.defect φ.fieldRange v ∧
      ¬ ValuativeRel.IsDefectlessIn (ArtinSchreierDefect.Hull p) φ.fieldRange := by
  let K := ArtinSchreierDefect.Hull p
  let L := ArtinSchreierDefect.General.Extension p
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have hsubL : Subsingleton (ValuativeRel.extensions K L) :=
    ⟨fun w₁ w₂ ↦ Subtype.ext
      ((ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₁.1, w₁.2⟩).trans
        (ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₂.1, w₂.2⟩).symm)⟩
  have : Subsingleton (ValuativeRel.extensions K E) :=
    (ValuativeRel.extensionsEquivOfAlgEquiv e).subsingleton_congr.mp hsubL
  let vL : ValuativeRel.extensions K L :=
    ⟨(inferInstance : ValuativeRel L), (inferInstance : ValuativeExtension K L)⟩
  have hv : v = ValuativeRel.extensionsEquivOfAlgEquiv e vL := Subsingleton.elim _ _
  have he_idx : ValuativeRel.extensionRamificationIdx v = 1 := by
    rw [hv, ValuativeRel.extensionRamificationIdx_extensionsEquivOfAlgEquiv]
    exact ArtinSchreierDefect.General.concrete_ramificationIdx p
  have hf_deg : ValuativeRel.extensionInertiaDeg v = 1 := by
    rw [hv, ValuativeRel.extensionInertiaDeg_extensionsEquivOfAlgEquiv]
    exact ArtinSchreierDefect.General.concrete_inertiaDeg p
  have hdeg : Module.finrank K E = p := by
    rw [← e.toLinearEquiv.finrank_eq]
    exact ArtinSchreierDefect.extension_degree p
  have hd : ValuativeRel.defect E v = (p : ℚ) := by
    rw [ValuativeRel.defect_eq_finrank_div_of_subsingleton E v, hdeg, he_idx, hf_deg]
    simp
  have hgt : (1 : ℚ) < ValuativeRel.defect E v := by
    rw [hd]
    exact_mod_cast (Fact.out : p.Prime).one_lt
  have hnot : ¬ ValuativeRel.IsDefectlessIn K E := by
    rw [ValuativeRel.isDefectlessIn_iff_defect_eq_one_of_subsingleton E v]
    exact hgt.ne'
  exact ⟨hd, hgt, hnot⟩

-- `ℚ_[p](√p) / ℚ_[p]` is defectless, `ℚ_[p]` is a defectless field, and every embedded copy of
-- `ℚ_[p](√p)` inside `AlgebraicClosure ℚ_[p]` has defect `d = 1`.
example (p : ℕ) [Fact p.Prime]
    (φ : PadicSqrtP.RootExtension p →ₐ[PadicSqrtP.Base p]
      AlgebraicClosure (PadicSqrtP.Base p))
    (v : ValuativeRel.extensions (PadicSqrtP.Base p) φ.fieldRange) :
    ValuativeRel.IsDefectlessIn (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p) ∧
      ValuativeRel.IsDefectless (PadicSqrtP.Base p) ∧
      ValuativeRel.defect φ.fieldRange v = 1 := by
  have hdef_field : ValuativeRel.IsDefectless (PadicSqrtP.Base p) :=
    ValuativeRel.IsDefectless.of_completeSpace_of_isDiscrete (PadicSqrtP.Base p)
  have hdef_ext : ValuativeRel.IsDefectlessIn (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p) :=
    hdef_field.isDefectlessIn (PadicSqrtP.RootExtension p)
  refine ⟨hdef_ext, hdef_field, ?_⟩
  let K := PadicSqrtP.Base p
  let L := PadicSqrtP.RootExtension p
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have : ValuativeRel.IsHenselian K :=
    ValuativeRel.IsHenselian.of_completeSpace_of_isDiscrete K
  have hdefE : ValuativeRel.IsDefectlessIn K E := (ValuativeRel.isDefectlessIn_congr e).mp hdef_ext
  exact (ValuativeRel.isDefectlessIn_iff_defect_eq_one_of_isHenselian E v).mp hdefE

-- General separable DVR defectlessness and Lemma 11.6 tower transitivity.
example (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [ValuativeRel K]
    [IsDiscreteValuationRing (ValuativeRel.valuation K).valuationSubring] :
    ValuativeRel.IsDefectlessIn K L ∧
      ValuativeRel.IsDefectlessIn K E ∧
      ∀ w : ValuativeRel.extensions K E, letI := w.1; ValuativeRel.IsDefectlessIn E L := by
  have hKL : ValuativeRel.IsDefectlessIn K L :=
    ValuativeRel.isDefectlessIn_of_isDiscreteValuationRing_of_isSeparable K L
  exact ⟨hKL, (ValuativeRel.isDefectlessIn_tower_iff K E L).mp hKL⟩
