/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusLayerEquiv
public import ValuationTheory.Tame.FrobeniusInertia

/-!
# Valuative order under Frobenius on intermediate fields

The restricted valuations on an intermediate field and on its Frobenius image
are identified by the Frobenius ring equivalence.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Restricted valuative relation on a subfield of `AlgebraicClosure K`. (Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def subfieldValuativeRel
    (S : Subfield (AlgebraicClosure K)) :
    letI := algebraicClosureValuativeRel K
    ValuativeRel S :=
  letI := algebraicClosureValuativeRel K
  ValuativeRel.comap S.subtype

/-- Restricted valuative relation on an intermediate field viewed over `F`.
(Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def extendScalarsValuativeRel
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    ValuativeRel (IntermediateField.extendScalars hFL) :=
  letI := algebraicClosureValuativeRel K
  ValuativeRel.comap
    (algebraMap (IntermediateField.extendScalars hFL) (AlgebraicClosure K))

/-- Restricted valuative relation on a Frobenius image extension. (Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def frobeniusImageOverValuativeRel
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    ValuativeRel (frobeniusImageOver (p := p) hFL) :=
  letI := algebraicClosureValuativeRel K
  ValuativeRel.comap
    (algebraMap (frobeniusImageOver (p := p) hFL) (AlgebraicClosure K))

/-- The image base is a valuative extension of the image field of `F`. (Kuhlmann, Lemma 14.1) -/
theorem valuativeExtension_frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    ValuativeExtension (frobeniusImageSubfield (p := p) F)
      (frobeniusImageOver (p := p) hFL) := by
  let := algebraicClosureValuativeRel K
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
  let := frobeniusImageOverValuativeRel (p := p) hFL
  refine ⟨fun a b ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

/-- `L`, viewed over `F`, is a valuative extension of `F`. (Kuhlmann, Lemma 14.1) -/
theorem valuativeExtension_extendScalars
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    ValuativeExtension F (IntermediateField.extendScalars hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel F
  let := extendScalarsValuativeRel hFL
  refine ⟨fun a b ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

/-- Frobenius preserves the valuative relation on an intermediate field. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageSubfieldEquiv_vle
    (F : IntermediateField K (AlgebraicClosure K)) (x y : F) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    frobeniusImageSubfieldEquiv (p := p) F x ≤ᵥ
        frobeniusImageSubfieldEquiv (p := p) F y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel F
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
  have hx :
      frobeniusImageSubfieldEquiv (p := p) F x ≤ᵥ
          frobeniusImageSubfieldEquiv (p := p) F y ↔
        (x : AlgebraicClosure K) ^ p ≤ᵥ
          (y : AlgebraicClosure K) ^ p :=
    ValuativeRel.comap_vle_iff
      (frobeniusImageSubfield (p := p) F).subtype
  have hy : x ≤ᵥ y ↔
      (x : AlgebraicClosure K) ≤ᵥ (y : AlgebraicClosure K) :=
    ValuativeRel.comap_vle_iff F.toSubfield.subtype
  rw [hx, hy]
  exact algebraicClosureFrobeniusEquiv_vle (K := K) (p := p) x y

/-- Frobenius preserves the valuative relation on an extension. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageOverEquiv_vle
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    (x y : L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    frobeniusImageOverEquiv (p := p) hFL x ≤ᵥ
        frobeniusImageOverEquiv (p := p) hFL y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have hx :
      frobeniusImageOverEquiv (p := p) hFL x ≤ᵥ
          frobeniusImageOverEquiv (p := p) hFL y ↔
        (x : AlgebraicClosure K) ^ p ≤ᵥ
          (y : AlgebraicClosure K) ^ p :=
    ValuativeRel.comap_vle_iff
      (algebraMap (frobeniusImageOver (p := p) hFL) (AlgebraicClosure K))
  have hy : x ≤ᵥ y ↔
      (x : AlgebraicClosure K) ≤ᵥ (y : AlgebraicClosure K) :=
    ValuativeRel.comap_vle_iff L.toSubfield.subtype
  rw [hx, hy]
  exact algebraicClosureFrobeniusEquiv_vle (K := K) (p := p) x y

end ValuativeRel
