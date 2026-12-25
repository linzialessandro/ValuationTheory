/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import Examples.ArtinSchreierDefect.ResidueGeneral
import Examples.PadicSqrtP
import ValuationTheory.Ramification.InertiaDegree

/-!
# Examples of ramification theory (Stage 7A)

Worked checks exercising Stage 7A (`ValuationTheory.Ramification.*`):

* For a trivial extension `K / K`, `G^i = ⊤`, `G^r = ⊤`, `T = ⊥`, and `V = ⊥`.
* For the totally ramified quadratic extension `ℚ_[p](√p) / ℚ_[p]` (for every prime `p`),
  the valuation extends uniquely (`G^d = ⊤`) and `f = 1`, so `G^i = G^d = ⊤`.
* For the Artin–Schreier defect extension `Extension p / Hull p` (for every prime `p`),
  the valuation extends uniquely (`G^d = ⊤`) and `f = 1`, so `G^i = G^d = ⊤`.
* General normal algebraic valuative extensions: normality of `𝓀[L] / 𝓀[K]` (Lemma 6.61),
  closedness of `G^i` and `G^r` (Theorem 7.2), tower inclusions `G^r ≤ G^i ≤ G^d` and
  `Z ≤ T ≤ V` (Lemma 7.6), `fixingSubgroup`, and Theorem 7.13 (`residueAutHom_surjective`).
-/

open scoped Pointwise ValuativeRel

-- Trivial extension `K / K`: all three ramification groups are `⊤` and fixed fields are `⊥`.
example (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeRel.inertiaGroup K (L := K) = ⊤ ∧
      ValuativeRel.ramificationGroup K (L := K) = ⊤ ∧
      ValuativeRel.inertiaField K (L := K) = ⊥ ∧
      ValuativeRel.ramificationField K (L := K) = ⊥ := by
  have htriv : ∀ σ : K ≃ₐ[K] K, σ = 1 := fun σ ↦ by
    ext x
    simpa using σ.commutes x
  have hi : ValuativeRel.inertiaGroup K (L := K) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [htriv σ]
    exact Subgroup.one_mem _
  have hr : ValuativeRel.ramificationGroup K (L := K) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [htriv σ]
    exact Subgroup.one_mem _
  have hT : ValuativeRel.inertiaField K (L := K) = ⊥ := by
    rw [eq_bot_iff]
    intro x _
    exact IntermediateField.mem_bot.mpr ⟨x, rfl⟩
  have hV : ValuativeRel.ramificationField K (L := K) = ⊥ := by
    rw [eq_bot_iff]
    intro x _
    exact IntermediateField.mem_bot.mpr ⟨x, rfl⟩
  exact ⟨hi, hr, hT, hV⟩

-- Totally ramified extension `ℚ_[p](√p) / ℚ_[p]`: unique extension (`G^d = ⊤`) and `f = 1`,
-- hence `G^i = G^d = ⊤`.
example (p : ℕ) [Fact p.Prime] :
    ValuationSubring.decompositionSubgroup (PadicSqrtP.Base p)
        (ValuativeRel.valuation (PadicSqrtP.RootExtension p)).valuationSubring = ⊤ ∧
      ValuativeRel.inertiaGroup (PadicSqrtP.Base p) (L := PadicSqrtP.RootExtension p) = ⊤ := by
  let K := PadicSqrtP.Base p
  let L := PadicSqrtP.RootExtension p
  have hhens : ValuativeRel.IsHenselian K := PadicSqrtP.isHenselian p
  have hsub : Subsingleton (ValuativeRel.extensions K L) := hhens.subsingleton_extensions
  let w : ValuativeRel.extensions K L :=
    ⟨inferInstance, ValuativeRel.mem_extensions.mpr inferInstance⟩
  have hGd : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [ValuativeRel.mem_decompositionSubgroup_iff]
    exact congrArg Subtype.val (Subsingleton.elim (σ⁻¹ • w) w)
  have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) :=
    (ValuativeExtension.inertiaDeg_eq_one_iff (K := K) (L := L)).mp
      (PadicSqrtP.inertiaDeg_eq_one p)
  have hGi : ValuativeRel.inertiaGroup K (L := L) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have hσ_d : σ ∈ (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K :=
      hGd ▸ Subgroup.mem_top σ
    have hker :
        (⟨σ, hσ_d⟩ :
            (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) ∈
          (ValuativeExtension.residueAutHom K L).ker := by
      rw [MonoidHom.mem_ker]
      ext ζ
      obtain ⟨c, rfl⟩ := hsurj ζ
      exact (ValuativeExtension.residueAutHom K L ⟨σ, hσ_d⟩).commutes c
    rw [ValuativeExtension.ker_residueAutHom] at hker
    exact ⟨⟨σ, hσ_d⟩, hker, rfl⟩
  exact ⟨hGd, hGi⟩

-- Artin–Schreier defect family: unique extension (`G^d = ⊤`) and `f = 1`,
-- hence `G^i = G^d = ⊤`.
example (p : ℕ) [Fact p.Prime] :
    ValuationSubring.decompositionSubgroup (ArtinSchreierDefect.Hull p)
        (ValuativeRel.valuation
          (ArtinSchreierDefect.General.Extension p)).valuationSubring = ⊤ ∧
      ValuativeRel.inertiaGroup (ArtinSchreierDefect.Hull p)
        (L := ArtinSchreierDefect.General.Extension p) = ⊤ := by
  let K := ArtinSchreierDefect.Hull p
  let L := ArtinSchreierDefect.General.Extension p
  have hsub : Subsingleton (ValuativeRel.extensions K L) :=
    ⟨fun w₁ w₂ ↦ Subtype.ext
      ((ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₁.1, w₁.2⟩).trans
        (ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₂.1, w₂.2⟩).symm)⟩
  let w : ValuativeRel.extensions K L :=
    ⟨inferInstance, ValuativeRel.mem_extensions.mpr inferInstance⟩
  have hGd : (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    rw [ValuativeRel.mem_decompositionSubgroup_iff]
    exact congrArg Subtype.val (Subsingleton.elim (σ⁻¹ • w) w)
  have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) :=
    (ValuativeExtension.inertiaDeg_eq_one_iff (K := K) (L := L)).mp
      (ArtinSchreierDefect.General.concrete_inertiaDeg p)
  have hGi : ValuativeRel.inertiaGroup K (L := L) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    have hσ_d : σ ∈ (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K :=
      hGd ▸ Subgroup.mem_top σ
    have hker :
        (⟨σ, hσ_d⟩ :
            (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K) ∈
          (ValuativeExtension.residueAutHom K L).ker := by
      rw [MonoidHom.mem_ker]
      ext ζ
      obtain ⟨c, rfl⟩ := hsurj ζ
      exact (ValuativeExtension.residueAutHom K L ⟨σ, hσ_d⟩).commutes c
    rw [ValuativeExtension.ker_residueAutHom] at hker
    exact ⟨⟨σ, hσ_d⟩, hker, rfl⟩
  exact ⟨hGd, hGi⟩

-- General normal algebraic valuative extension: Lemma 6.61, Theorem 7.2, Lemma 7.6, Theorem 7.13.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    Normal 𝓀[K] 𝓀[L] ∧
      ValuativeRel.ramificationGroup K (L := L) ≤ ValuativeRel.inertiaGroup K (L := L) ∧
      ValuativeRel.inertiaGroup K (L := L) ≤
        (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K ∧
      ValuativeRel.decompositionField K (L := L) ≤ ValuativeRel.inertiaField K (L := L) ∧
      ValuativeRel.inertiaField K (L := L) ≤ ValuativeRel.ramificationField K (L := L) ∧
      IsClosed (ValuativeRel.inertiaGroup K (L := L) : Set (L ≃ₐ[K] L)) ∧
      IsClosed (ValuativeRel.ramificationGroup K (L := L) : Set (L ≃ₐ[K] L)) ∧
      Function.Surjective (ValuativeExtension.residueAutHom K L) :=
  ⟨inferInstance,
    ValuativeRel.ramificationGroup_le_inertiaGroup,
    ValuativeRel.inertiaGroup_le_decompositionSubgroup,
    ValuativeRel.decompositionField_le_inertiaField,
    ValuativeRel.inertiaField_le_ramificationField,
    ValuativeRel.isClosed_inertiaGroup,
    ValuativeRel.isClosed_ramificationGroup,
    ValuativeExtension.residueAutHom_surjective⟩
