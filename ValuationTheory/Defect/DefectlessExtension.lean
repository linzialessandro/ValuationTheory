/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.HenselizationDefectless

/-!
# Finite extensions of defectless fields (Kuhlmann, Lemma 11.9)

`IsDefectless.of_finiteDimensional` in `Tower.lean` is the forward half of **Kuhlmann,
Lemma 11.9(a)**: a finite valued extension of a defectless field is defectless. This file adds
the converse and the full equivalences, without changing that statement.

## Main results

* `ValuativeRel.isDefectless_iff_isDefectlessIn_and_forall_isDefectless` :
  **Kuhlmann, Lemma 11.9(a)**.
* `ValuativeRel.isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton`,
  `ValuativeRel.isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal` :
  **Kuhlmann, Lemma 11.9(b)** (unique extension, and normal).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.2, Lemma 11.9.
-/

@[expose] public section

open scoped ValuativeRel

universe u v w

namespace ValuativeRel

section Extend

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω]

/-- The canonical `K`-algebra equivalence `extendScalars hEL ≃ₐ[K] L`. -/
private def extendScalarsAlgEquiv {E L : IntermediateField K Ω} (hEL : E ≤ L) :
    IntermediateField.extendScalars hEL ≃ₐ[K] L where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Extend

section Transport

variable {K : Type u} {L : Type v} {L' : Type w}
  [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] [ValuativeRel K]

/-- Valuation-preserving transport of `IsDefectless` along `extensionsEquivOfAlgEquiv`
(Kuhlmann, §11.2). -/
private theorem isDefectless_extensionsEquiv
    (e : L ≃ₐ[K] L') (w : extensions K L) :
    (letI := w.1; IsDefectless L) ↔
      (letI := (extensionsEquivOfAlgEquiv e w).1; IsDefectless L') := by
  let w' := extensionsEquivOfAlgEquiv e w
  have he : @ValuativeRel.comap L L' _ _ w'.1 e.toRingHom = w.1 := by
    rw [coe_extensionsEquivOfAlgEquiv_apply e w,
      @comap_comap L L' L _ _ _ w.1 e.symm.toRingHom e.toRingHom]
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by
      ext z
      simp
    rw [hid]
    exact @comap_id L _ w.1
  constructor
  · intro h
    exact (@isDefectless_congr_ringEquiv L L' _ _ w.1 w'.1 e.toRingEquiv he).mp h
  · intro h
    exact (@isDefectless_congr_ringEquiv L L' _ _ w.1 w'.1 e.toRingEquiv he).mpr h

end Transport

section Lemma119a

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 11.9(a)**: for a finite extension `L/K`, `(K, v)` is a defectless field if
and only if `(K, v)` is defectless in `L` and `(L, w)` is a defectless field for every extension
`w` of `v` from `K` to `L`. -/
theorem isDefectless_iff_isDefectlessIn_and_forall_isDefectless :
    IsDefectless K ↔
      IsDefectlessIn K L ∧ ∀ w : extensions K L, letI := w.1; IsDefectless L := by
  constructor
  · intro h
    refine ⟨IsDefectless.isDefectlessIn L, fun w ↦ ?_⟩
    let := w.1
    have : ValuativeExtension K L := w.2
    exact IsDefectless.of_finiteDimensional (K := K) (L := L)
  · rintro ⟨hKL, hL⟩
    refine ⟨fun M _ ↦ ?_⟩
    let φ : L →ₐ[K] K̃ := IsAlgClosed.lift
    let E : IntermediateField K K̃ := φ.fieldRange
    let eLE : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
    have : FiniteDimensional K E := eLE.toLinearEquiv.finiteDimensional
    have hKE : IsDefectlessIn K E := (isDefectlessIn_congr eLE).mp hKL
    let F : IntermediateField K K̃ := E ⊔ M
    have : FiniteDimensional K F := IntermediateField.finiteDimensional_sup E M
    let F_E : IntermediateField E K̃ :=
      IntermediateField.extendScalars (le_sup_left : E ≤ F)
    let eTop : F_E ≃ₐ[K] F := extendScalarsAlgEquiv (le_sup_left : E ≤ F)
    have : FiniteDimensional K F_E := eTop.symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional E F_E := FiniteDimensional.right K E F_E
    have hFE : IsDefectlessIn K F_E := by
      refine IsDefectlessIn.trans K E F_E hKE fun w ↦ ?_
      let wL := (extensionsEquivOfAlgEquiv eLE).symm w
      have hwL := hL wL
      have hraw := (isDefectless_extensionsEquiv eLE wL).mp hwL
      have hwE : (extensionsEquivOfAlgEquiv eLE wL).1 = w.1 :=
        congrArg Subtype.val ((extensionsEquivOfAlgEquiv eLE).apply_symm_apply w)
      have hdef : letI := (extensionsEquivOfAlgEquiv eLE wL).1; IsDefectlessIn E F_E := by
        let := (extensionsEquivOfAlgEquiv eLE wL).1
        have : IsDefectless E := hraw
        exact IsDefectless.isDefectlessIn (K := E) F_E
      rw [← hwE]
      exact hdef
    have hF : IsDefectlessIn K F := (isDefectlessIn_congr eTop).mp hFE
    let F_M : IntermediateField M K̃ :=
      IntermediateField.extendScalars (le_sup_right : M ≤ F)
    let eM : F_M ≃ₐ[K] F := extendScalarsAlgEquiv (le_sup_right : M ≤ F)
    have : FiniteDimensional K F_M := eM.symm.toLinearEquiv.finiteDimensional
    exact IsDefectlessIn.of_tower K M F_M ((isDefectlessIn_congr eM).mpr hF)

end Lemma119a

section Lemma119b

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [ValuativeRel K] [wL : ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Lemma 11.9(b)** (unique extension): if `v` extends uniquely from `K` to a finite
extension `L`, then `(K, v)` is defectless if and only if `(L, v)` is defectless and `(K, v)` is
defectless in `L`. -/
theorem isDefectless_iff_isDefectless_and_isDefectlessIn_of_subsingleton
    [Subsingleton (extensions K L)] :
    IsDefectless K ↔ IsDefectless L ∧ IsDefectlessIn K L := by
  rw [isDefectless_iff_isDefectlessIn_and_forall_isDefectless (L := L)]
  constructor
  · rintro ⟨hIn, hAll⟩
    exact ⟨hAll ⟨wL, ‹ValuativeExtension K L›⟩, hIn⟩
  · rintro ⟨hL, hIn⟩
    refine ⟨hIn, fun w ↦ ?_⟩
    have hw : w = ⟨wL, ‹ValuativeExtension K L›⟩ := Subsingleton.elim _ _
    rw [hw]
    exact hL

/-- **Kuhlmann, Lemma 11.9(b)** (normal case): if `L/K` is finite and normal, then `(K, v)` is
defectless if and only if `(L, v)` is defectless and `(K, v)` is defectless in `L`. -/
theorem isDefectless_iff_isDefectless_and_isDefectlessIn_of_normal [Normal K L] :
    IsDefectless K ↔ IsDefectless L ∧ IsDefectlessIn K L := by
  rw [isDefectless_iff_isDefectlessIn_and_forall_isDefectless (L := L)]
  constructor
  · rintro ⟨hIn, hAll⟩
    exact ⟨hAll ⟨wL, ‹ValuativeExtension K L›⟩, hIn⟩
  · rintro ⟨hL, hIn⟩
    refine ⟨hIn, fun w ↦ ?_⟩
    obtain ⟨σ, hσ⟩ :=
      exists_comap_eq_of_mem_extensions (w := wL) (w' := w.1) ‹ValuativeExtension K L› w.2
    exact (@isDefectless_congr_ringEquiv L L _ _ w.1 wL σ.toRingEquiv hσ).mpr hL

end Lemma119b

end ValuativeRel
