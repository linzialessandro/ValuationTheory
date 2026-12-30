/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusLayerInertia
public import ValuationTheory.Tame.FrobeniusRamification

/-!
# Ramification index under Frobenius on intermediate fields

Frobenius identifies value-group cosets of a finite extension of intermediate
fields with those of the image extension, so the ramification indices agree.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Two values differ by a base value iff the Frobenius images do. (Kuhlmann, Lemma 14.1) -/
theorem valuation_coset_iff_frobeniusLayer
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    {x y : IntermediateField.extendScalars hFL} (_hx : x ≠ 0) (_hy : y ≠ 0) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    (∃ c : F,
        valuation (IntermediateField.extendScalars hFL) x =
          mapValueGroupWithZero F (IntermediateField.extendScalars hFL)
              (valuation F c) *
            valuation (IntermediateField.extendScalars hFL) y) ↔
      ∃ d : frobeniusImageSubfield (p := p) F,
        valuation (frobeniusImageOver (p := p) hFL)
            (extendScalarsFrobeniusEquiv (p := p) hFL x) =
          mapValueGroupWithZero (frobeniusImageSubfield (p := p) F)
              (frobeniusImageOver (p := p) hFL)
              (valuation (frobeniusImageSubfield (p := p) F) d) *
            valuation (frobeniusImageOver (p := p) hFL)
              (extendScalarsFrobeniusEquiv (p := p) hFL y) := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel F
  let := extendScalarsValuativeRel hFL
  have := valuativeExtension_extendScalars hFL
  let L₀ := IntermediateField.extendScalars hFL
  let Fφ := frobeniusImageSubfield (p := p) F
  let Lφ := frobeniusImageOver (p := p) hFL
  let := subfieldValuativeRel Fφ
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusImageOver hFL
  have : ValuativeExtension L₀ (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have : ValuativeExtension Lφ (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have : ValuativeExtension F (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have : ValuativeExtension Fφ (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨frobeniusImageSubfieldEquiv (p := p) F c, ?_⟩
    have hmap := congrArg
      (mapValueGroupWithZero L₀ (AlgebraicClosure K)) hc
    rw [map_mul] at hmap
    have hxmap := mapValueGroupWithZero_valuation (A := L₀)
      (B := AlgebraicClosure K) x
    have hymap := mapValueGroupWithZero_valuation (A := L₀)
      (B := AlgebraicClosure K) y
    have hbase :
        mapValueGroupWithZero L₀ (AlgebraicClosure K)
            (mapValueGroupWithZero F L₀ (valuation F c)) =
          valuation (AlgebraicClosure K) (c : AlgebraicClosure K) := by
      have h1 := mapValueGroupWithZero_valuation (A := F) (B := L₀) c
      have h2 := mapValueGroupWithZero_valuation (A := L₀)
        (B := AlgebraicClosure K) (algebraMap F L₀ c)
      rw [h1, h2]
      rfl
    rw [hxmap, hymap, hbase] at hmap
    have hpow := congrArg (fun γ ↦ γ ^ p) hmap
    rw [mul_pow, ← map_pow, ← map_pow] at hpow
    have himg :
        valuation (AlgebraicClosure K)
            ((extendScalarsFrobeniusEquiv (p := p) hFL x :
                Lφ) : AlgebraicClosure K) =
          valuation (AlgebraicClosure K)
              ((frobeniusImageSubfieldEquiv (p := p) F c :
                  Fφ) : AlgebraicClosure K) *
            valuation (AlgebraicClosure K)
              ((extendScalarsFrobeniusEquiv (p := p) hFL y :
                  Lφ) : AlgebraicClosure K) := by
      simpa [extendScalarsFrobeniusEquiv, extendScalarsRingEquiv,
        frobeniusImageOverEquiv, frobeniusImageSubfieldEquiv,
        toExtendScalars, extendScalarsElt] using hpow
    apply (mapValueGroupWithZero_strictMono (A := Lφ)
      (B := AlgebraicClosure K)).injective
    have himgbase :
        mapValueGroupWithZero Lφ (AlgebraicClosure K)
            (mapValueGroupWithZero Fφ Lφ (valuation Fφ
              (frobeniusImageSubfieldEquiv (p := p) F c))) =
          valuation (AlgebraicClosure K)
            ((frobeniusImageSubfieldEquiv (p := p) F c :
                Fφ) : AlgebraicClosure K) := by
      have h1 := mapValueGroupWithZero_valuation (A := Fφ) (B := Lφ)
        (frobeniusImageSubfieldEquiv (p := p) F c)
      have h2 := mapValueGroupWithZero_valuation (A := Lφ)
        (B := AlgebraicClosure K)
        (algebraMap Fφ Lφ (frobeniusImageSubfieldEquiv (p := p) F c))
      rw [h1, h2]
      rfl
    have hxφ := mapValueGroupWithZero_valuation (A := Lφ)
      (B := AlgebraicClosure K)
      (extendScalarsFrobeniusEquiv (p := p) hFL x)
    have hyφ := mapValueGroupWithZero_valuation (A := Lφ)
      (B := AlgebraicClosure K)
      (extendScalarsFrobeniusEquiv (p := p) hFL y)
    rw [map_mul, hxφ, hyφ, himgbase]
    exact himg
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ :=
      (frobeniusImageSubfieldEquiv (p := p) F).surjective d
    refine ⟨c, ?_⟩
    have hmap := congrArg
      (mapValueGroupWithZero Lφ (AlgebraicClosure K)) hd
    rw [map_mul] at hmap
    have hxmap := mapValueGroupWithZero_valuation (A := Lφ)
      (B := AlgebraicClosure K)
      (extendScalarsFrobeniusEquiv (p := p) hFL x)
    have hymap := mapValueGroupWithZero_valuation (A := Lφ)
      (B := AlgebraicClosure K)
      (extendScalarsFrobeniusEquiv (p := p) hFL y)
    have hbase :
        mapValueGroupWithZero Lφ (AlgebraicClosure K)
            (mapValueGroupWithZero Fφ Lφ (valuation Fφ d)) =
          valuation (AlgebraicClosure K) (d : AlgebraicClosure K) := by
      have h1 := mapValueGroupWithZero_valuation (A := Fφ) (B := Lφ) d
      have h2 := mapValueGroupWithZero_valuation (A := Lφ)
        (B := AlgebraicClosure K) (algebraMap Fφ Lφ d)
      rw [h1, h2]
      rfl
    rw [hxmap, hymap, hbase, ← hc] at hmap
    have hpow :
        valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p =
          valuation (AlgebraicClosure K) (c : AlgebraicClosure K) ^ p *
            valuation (AlgebraicClosure K) (y : AlgebraicClosure K) ^ p := by
      simpa [extendScalarsFrobeniusEquiv, extendScalarsRingEquiv,
        frobeniusImageOverEquiv, frobeniusImageSubfieldEquiv,
        toExtendScalars, extendScalarsElt, map_pow] using hmap
    have hval :
        valuation (AlgebraicClosure K) (x : AlgebraicClosure K) =
          valuation (AlgebraicClosure K) (c : AlgebraicClosure K) *
            valuation (AlgebraicClosure K) (y : AlgebraicClosure K) := by
      have hpow' :
          valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p =
            (valuation (AlgebraicClosure K) (c : AlgebraicClosure K) *
              valuation (AlgebraicClosure K)
                (y : AlgebraicClosure K)) ^ p := by
        rwa [mul_pow]
      exact (pow_left_inj₀ zero_le zero_le
        (Nat.Prime.ne_zero (Fact.out : p.Prime))).1 hpow'
    apply (mapValueGroupWithZero_strictMono (A := L₀)
      (B := AlgebraicClosure K)).injective
    have hxmap' := mapValueGroupWithZero_valuation (A := L₀)
      (B := AlgebraicClosure K) x
    have hymap' := mapValueGroupWithZero_valuation (A := L₀)
      (B := AlgebraicClosure K) y
    have hbase' :
        mapValueGroupWithZero L₀ (AlgebraicClosure K)
            (mapValueGroupWithZero F L₀ (valuation F c)) =
          valuation (AlgebraicClosure K) (c : AlgebraicClosure K) := by
      have h1 := mapValueGroupWithZero_valuation (A := F) (B := L₀) c
      have h2 := mapValueGroupWithZero_valuation (A := L₀)
        (B := AlgebraicClosure K) (algebraMap F L₀ c)
      rw [h1, h2]
      rfl
    rw [map_mul, hxmap', hymap', hbase']
    exact hval

/-- Send a value-group class of `L / F` to the corresponding class of the
Frobenius image. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusLayerQuotientMap
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    valueGroupQuotient F (IntermediateField.extendScalars hFL) →
      valueGroupQuotient (frobeniusImageSubfield (p := p) F)
        (frobeniusImageOver (p := p) hFL) :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel F
  letI := extendScalarsValuativeRel hFL
  haveI := valuativeExtension_extendScalars hFL
  let L₀ := IntermediateField.extendScalars hFL
  let Fφ := frobeniusImageSubfield (p := p) F
  let Lφ := frobeniusImageOver (p := p) hFL
  let := subfieldValuativeRel Fφ
  let := frobeniusImageOverValuativeRel (p := p) hFL
  haveI := valuativeExtension_frobeniusImageOver hFL
  fun q ↦
    let x : L₀ := valueGroupLift (L := L₀) q.out
    have hx : x ≠ 0 := valueGroupLift_ne_zero q.out
    have hφ : extendScalarsFrobeniusEquiv (p := p) hFL x ≠ 0 := by
      intro h0
      apply hx
      have := congrArg (extendScalarsFrobeniusEquiv (p := p) hFL).symm h0
      simpa using this
    QuotientGroup.mk
      (Units.mk0
        (valuation Lφ (extendScalarsFrobeniusEquiv (p := p) hFL x))
        ((valuation Lφ).ne_zero_iff.mpr hφ))

/-- The Frobenius layer quotient map is injective. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusLayerQuotientMap_injective
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    Function.Injective (frobeniusLayerQuotientMap (p := p) hFL) := by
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
  intro q1 q2 hq
  let x1 : L₀ := valueGroupLift (L := L₀) q1.out
  let x2 : L₀ := valueGroupLift (L := L₀) q2.out
  have hx1 : x1 ≠ 0 := valueGroupLift_ne_zero q1.out
  have hx2 : x2 ≠ 0 := valueGroupLift_ne_zero q2.out
  have hφ1 : extendScalarsFrobeniusEquiv (p := p) hFL x1 ≠ 0 := by
    intro h0
    apply hx1
    have := congrArg (extendScalarsFrobeniusEquiv (p := p) hFL).symm h0
    simpa using this
  have hφ2 : extendScalarsFrobeniusEquiv (p := p) hFL x2 ≠ 0 := by
    intro h0
    apply hx2
    have := congrArg (extendScalarsFrobeniusEquiv (p := p) hFL).symm h0
    simpa using this
  have himg :
      (QuotientGroup.mk
          (Units.mk0
            (valuation Lφ (extendScalarsFrobeniusEquiv (p := p) hFL x1))
            ((valuation Lφ).ne_zero_iff.mpr hφ1)) :
            valueGroupQuotient Fφ Lφ) =
        QuotientGroup.mk
          (Units.mk0
            (valuation Lφ (extendScalarsFrobeniusEquiv (p := p) hFL x2))
            ((valuation Lφ).ne_zero_iff.mpr hφ2)) := by
    simpa [frobeniusLayerQuotientMap, x1, x2] using hq
  have hcosetφ :=
    (valueGroupQuotient_eq_iff (F := Fφ) (E := Lφ) hφ1 hφ2).mp himg
  have hcoset :=
    (valuation_coset_iff_frobeniusLayer hFL hx1 hx2).mpr hcosetφ
  have hqeq :
      (QuotientGroup.mk
          (Units.mk0 (valuation L₀ x1)
            ((valuation L₀).ne_zero_iff.mpr hx1)) :
            valueGroupQuotient F L₀) =
        QuotientGroup.mk
          (Units.mk0 (valuation L₀ x2)
            ((valuation L₀).ne_zero_iff.mpr hx2)) :=
    (valueGroupQuotient_eq_iff (F := F) (E := L₀) hx1 hx2).mpr hcoset
  have h1 : (QuotientGroup.mk q1.out : valueGroupQuotient F L₀) = q1 :=
    QuotientGroup.out_eq' q1
  have h2 : (QuotientGroup.mk q2.out : valueGroupQuotient F L₀) = q2 :=
    QuotientGroup.out_eq' q2
  have hv1 : Units.mk0 (valuation L₀ x1)
      ((valuation L₀).ne_zero_iff.mpr hx1) = q1.out := by
    apply Units.ext
    exact valuation_valueGroupLift q1.out
  have hv2 : Units.mk0 (valuation L₀ x2)
      ((valuation L₀).ne_zero_iff.mpr hx2) = q2.out := by
    apply Units.ext
    exact valuation_valueGroupLift q2.out
  rw [← h1, ← h2, ← hv1, ← hv2]
  exact hqeq

/-- The Frobenius layer quotient map is surjective. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusLayerQuotientMap_surjective
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    Function.Surjective (frobeniusLayerQuotientMap (p := p) hFL) := by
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
  intro q
  let y : Lφ := valueGroupLift (L := Lφ) q.out
  have hy : y ≠ 0 := valueGroupLift_ne_zero q.out
  let x : L₀ := (extendScalarsFrobeniusEquiv (p := p) hFL).symm y
  have hx : x ≠ 0 := by
    intro hx0
    apply hy
    have : y = extendScalarsFrobeniusEquiv (p := p) hFL x :=
      ((extendScalarsFrobeniusEquiv (p := p) hFL).apply_symm_apply y).symm
    rw [this, hx0, map_zero]
  let qx : valueGroupQuotient F L₀ :=
    QuotientGroup.mk
      (Units.mk0 (valuation L₀ x) ((valuation L₀).ne_zero_iff.mpr hx))
  refine ⟨qx, ?_⟩
  let x' : L₀ := valueGroupLift (L := L₀) qx.out
  have hx' : x' ≠ 0 := valueGroupLift_ne_zero qx.out
  have hclass :
      (QuotientGroup.mk
          (Units.mk0 (valuation L₀ x')
            ((valuation L₀).ne_zero_iff.mpr hx')) :
            valueGroupQuotient F L₀) = qx := by
    have hv : Units.mk0 (valuation L₀ x')
        ((valuation L₀).ne_zero_iff.mpr hx') = qx.out := by
      apply Units.ext
      exact valuation_valueGroupLift qx.out
    rw [hv]
    exact QuotientGroup.out_eq' qx
  have hcoset :=
    (valueGroupQuotient_eq_iff (F := F) (E := L₀) hx' hx).mp (by
      simpa [qx] using hclass)
  have hcosetφ :=
    (valuation_coset_iff_frobeniusLayer hFL hx' hx).mp hcoset
  have hφ' : extendScalarsFrobeniusEquiv (p := p) hFL x' ≠ 0 := by
    intro h0
    apply hx'
    have := congrArg (extendScalarsFrobeniusEquiv (p := p) hFL).symm h0
    simpa using this
  have hφx : extendScalarsFrobeniusEquiv (p := p) hFL x = y :=
    (extendScalarsFrobeniusEquiv (p := p) hFL).apply_symm_apply y
  have hφ : extendScalarsFrobeniusEquiv (p := p) hFL x ≠ 0 := by
    rwa [hφx]
  have himg :=
    (valueGroupQuotient_eq_iff (F := Fφ) (E := Lφ) hφ' hφ).mpr hcosetφ
  have hqy : (QuotientGroup.mk
      (Units.mk0 (valuation Lφ y) ((valuation Lφ).ne_zero_iff.mpr hy)) :
        valueGroupQuotient Fφ Lφ) = q := by
    have hv : Units.mk0 (valuation Lφ y)
        ((valuation Lφ).ne_zero_iff.mpr hy) = q.out := by
      apply Units.ext
      exact valuation_valueGroupLift q.out
    rw [hv]
    exact QuotientGroup.out_eq' q
  change frobeniusLayerQuotientMap (p := p) hFL qx = q
  simp only [frobeniusLayerQuotientMap]
  have : (QuotientGroup.mk
      (Units.mk0
        (valuation Lφ (extendScalarsFrobeniusEquiv (p := p) hFL x'))
        ((valuation Lφ).ne_zero_iff.mpr hφ')) :
          valueGroupQuotient Fφ Lφ) =
      QuotientGroup.mk
        (Units.mk0 (valuation Lφ y)
          ((valuation Lφ).ne_zero_iff.mpr hy)) := by
    rw [himg]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    simp [hφx]
  rw [this, hqy]

/-- Frobenius preserves the ramification index of a finite extension of
intermediate fields. (Kuhlmann, Lemma 14.1) -/
theorem ramificationIdx_frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    [FiniteDimensional F (IntermediateField.extendScalars hFL)] :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel F
    letI := extendScalarsValuativeRel hFL
    haveI := valuativeExtension_extendScalars hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p) F)
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    ramificationIdx F (IntermediateField.extendScalars hFL) =
      ramificationIdx (frobeniusImageSubfield (p := p) F)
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
  have : FiniteDimensional Fφ Lφ :=
    (finrank_frobeniusImageOver hFL).1
  have : Finite (valueGroupQuotient F L₀) :=
    finite_valueGroup_quotient (K := F) (L := L₀)
  have : Finite (valueGroupQuotient Fφ Lφ) :=
    finite_valueGroup_quotient (K := Fφ) (L := Lφ)
  have hbij : Function.Bijective
      (frobeniusLayerQuotientMap (p := p) hFL) :=
    ⟨frobeniusLayerQuotientMap_injective hFL,
      frobeniusLayerQuotientMap_surjective hFL⟩
  rw [ramificationIdx, ramificationIdx, Subgroup.index_eq_card,
    Subgroup.index_eq_card]
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

end ValuativeRel
