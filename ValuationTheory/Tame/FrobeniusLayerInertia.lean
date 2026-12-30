/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusLayerOrder
public import ValuationTheory.Ramification.AbsoluteIntersectionInertiaBasic
public import ValuationTheory

/-!
# Inertia degree under Frobenius on intermediate fields

Frobenius identifies residue fields of a finite extension of intermediate
fields with those of the image extension, so the inertia degrees agree.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Identify `L` with the same field viewed over `F`. (Kuhlmann, Lemma 14.1) -/
noncomputable def extendScalarsRingEquiv
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    L ≃+* IntermediateField.extendScalars hFL where
  toFun x := toExtendScalars hFL x
  invFun x := extendScalarsElt hFL x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Frobenius on `L`, viewed as an extension of `F`. (Kuhlmann, Lemma 14.1) -/
noncomputable def extendScalarsFrobeniusEquiv
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    IntermediateField.extendScalars hFL ≃+*
      frobeniusImageOver (p := p) hFL :=
  (extendScalarsRingEquiv hFL).symm.trans
    (frobeniusImageOverEquiv (p := p) hFL)

/-- The restricted valuation on `L` agrees with the valuation on `L` over `F`.
(Kuhlmann, Lemma 14.1) -/
theorem extendScalarsRingEquiv_vle
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    (x y : L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := extendScalarsValuativeRel hFL
    extendScalarsRingEquiv hFL x ≤ᵥ extendScalarsRingEquiv hFL y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  let := extendScalarsValuativeRel hFL
  have hx :
      extendScalarsRingEquiv hFL x ≤ᵥ extendScalarsRingEquiv hFL y ↔
        (x : AlgebraicClosure K) ≤ᵥ (y : AlgebraicClosure K) :=
    ValuativeRel.comap_vle_iff
      (algebraMap (IntermediateField.extendScalars hFL)
        (AlgebraicClosure K))
  have hy : x ≤ᵥ y ↔
      (x : AlgebraicClosure K) ≤ᵥ (y : AlgebraicClosure K) :=
    ValuativeRel.comap_vle_iff L.toSubfield.subtype
  rw [hx, hy]

/-- Frobenius preserves the valuative relation on `L` viewed over `F`. (Kuhlmann, Lemma 14.1) -/
theorem extendScalarsFrobeniusEquiv_vle
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    (x y : IntermediateField.extendScalars hFL) :
    letI := algebraicClosureValuativeRel K
    letI := extendScalarsValuativeRel hFL
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    extendScalarsFrobeniusEquiv (p := p) hFL x ≤ᵥ
        extendScalarsFrobeniusEquiv (p := p) hFL y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  let := extendScalarsValuativeRel hFL
  let := frobeniusImageOverValuativeRel (p := p) hFL
  let xL := extendScalarsElt hFL x
  let yL := extendScalarsElt hFL y
  have hx : extendScalarsRingEquiv hFL xL = x := rfl
  have hy : extendScalarsRingEquiv hFL yL = y := rfl
  have h1 := extendScalarsRingEquiv_vle hFL xL yL
  have h2 := frobeniusImageOverEquiv_vle (p := p) hFL xL yL
  rw [hx, hy] at h1
  change frobeniusImageOverEquiv (p := p) hFL xL ≤ᵥ
      frobeniusImageOverEquiv (p := p) hFL yL ↔ x ≤ᵥ y
  rw [h2, h1]

/-- Residue-field isomorphism induced by Frobenius on the base. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusLayerBaseResidueEquiv
    (F : IntermediateField K (AlgebraicClosure K)) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    𝓀[F] ≃+* 𝓀[frobeniusImageSubfield (p := p) F] :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel F
  letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
  AbsoluteIntersection.residueFieldEquivOfRingEquiv
    (frobeniusImageSubfieldEquiv (p := p) F)
    (frobeniusImageSubfieldEquiv_vle F)

/-- Residue-field isomorphism induced by Frobenius on the extension. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusLayerResidueEquiv
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := extendScalarsValuativeRel hFL
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    𝓀[IntermediateField.extendScalars hFL] ≃+*
      𝓀[frobeniusImageOver (p := p) hFL] :=
  letI := algebraicClosureValuativeRel K
  letI := extendScalarsValuativeRel hFL
  letI := frobeniusImageOverValuativeRel (p := p) hFL
  AbsoluteIntersection.residueFieldEquivOfRingEquiv
    (extendScalarsFrobeniusEquiv (p := p) hFL)
    (extendScalarsFrobeniusEquiv_vle hFL)

/-- Frobenius preserves the inertia degree of a finite extension of
intermediate fields. (Kuhlmann, Lemma 14.1) -/
theorem inertiaDeg_frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    inertiaDeg F (IntermediateField.extendScalars hFL) =
      inertiaDeg (frobeniusImageSubfield (p := p) F)
        (frobeniusImageOver (p := p) hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel F
  let := extendScalarsValuativeRel hFL
  have := valuativeExtension_extendScalars hFL
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusImageOver hFL
  have hcomm :
      (algebraMap 𝓀[frobeniusImageSubfield (p := p) F]
          𝓀[frobeniusImageOver (p := p) hFL]).comp
          (frobeniusLayerBaseResidueEquiv (p := p) F).toRingHom =
        (frobeniusLayerResidueEquiv (p := p) hFL).toRingHom.comp
          (algebraMap 𝓀[F] 𝓀[IntermediateField.extendScalars hFL]) :=
    AbsoluteIntersection.residueFieldEquivOfRingEquiv_comp
      (frobeniusImageSubfieldEquiv (p := p) F)
      (extendScalarsFrobeniusEquiv (p := p) hFL)
      (frobeniusImageSubfieldEquiv_vle F)
      (extendScalarsFrobeniusEquiv_vle hFL)
      (fun c ↦ by
        apply Subtype.ext
        rfl)
  exact Algebra.finrank_eq_of_equiv_equiv
    (frobeniusLayerBaseResidueEquiv (p := p) F)
    (frobeniusLayerResidueEquiv (p := p) hFL) hcomm

end ValuativeRel
