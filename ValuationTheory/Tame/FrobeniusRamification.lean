/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusDefectless

/-!
# Ramification index under Frobenius

Frobenius identifies the value-group quotient of a finite subextension of
`K^{1/p} / K` with the value-group quotient of its image over `K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- A nonzero lift of a value-group class. (Kuhlmann, Lemma 14.1) -/
noncomputable def valueGroupLift
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) : L :=
  (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem valueGroupLift_ne_zero
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) :
    valueGroupLift q ≠ 0 := by
  intro h0
  have hspec :=
    (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose_spec
  change valuation L (valueGroupLift q) = (q : ValueGroupWithZero L) at hspec
  rw [h0, map_zero] at hspec
  exact q.ne_zero hspec.symm

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem valuation_valueGroupLift
    {L : Type*} [Field L] [ValuativeRel L]
    (q : (ValueGroupWithZero L)ˣ) :
    valuation L (valueGroupLift q) = (q : ValueGroupWithZero L) :=
  (valuation_surjective (K := L) (q : ValueGroupWithZero L)).choose_spec

/-- Send a value-group class of `L / K` to the corresponding class of the
Frobenius image over `K^p`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusQuotientMap
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    valueGroupQuotient K L →
      valueGroupQuotient (pthPowers K p) (frobeniusImage L hL) :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel L
  haveI := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  letI := pthPowersValuativeRel K p
  letI := pthPowersIntermediateValuativeRel M
  haveI := valuativeExtension_pthPowersIntermediate M
  fun q ↦
    let x : L := valueGroupLift (L := L) q.out
    have hx : x ≠ 0 := valueGroupLift_ne_zero q.out
    have hφ : frobeniusImageEquiv L hL x ≠ 0 := by
      intro h0
      have : frobeniusImageElt L hL x = 0 := congrArg Subtype.val h0
      have : pthRootFieldEquiv ⟨x.1, hL x.2⟩ = 0 := this
      have hx0 : (⟨x.1, hL x.2⟩ : pthRootField K) = 0 :=
        (pthRootFieldEquiv (K := K) (p := p)).injective (by simp [this])
      exact hx (Subtype.ext
        (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hx0))
    QuotientGroup.mk
      (Units.mk0 (valuation M (frobeniusImageEquiv L hL x))
        ((valuation M).ne_zero_iff.mpr hφ))

/-- Quotient classes agree exactly when the lifted values differ by a base value.
(Kuhlmann, Lemma 14.1) -/
theorem valueGroupQuotient_eq_iff
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    (QuotientGroup.mk
        (Units.mk0 (valuation E x) ((valuation E).ne_zero_iff.mpr hx)) :
          valueGroupQuotient F E) =
      QuotientGroup.mk
        (Units.mk0 (valuation E y) ((valuation E).ne_zero_iff.mpr hy)) ↔
      ∃ c : F, valuation E x =
        mapValueGroupWithZero F E (valuation F c) * valuation E y := by
  rw [QuotientGroup.eq_iff_div_mem]
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := valuation_surjective (K := F) (u : ValueGroupWithZero F)
    refine ⟨c, ?_⟩
    have hdiv :
        valuation E x / valuation E y =
          mapValueGroupWithZero F E (valuation F c) := by
      have := congrArg Units.val hu
      simpa [Units.val_div_eq_div_val, hc] using this.symm
    have hy0 : valuation E y ≠ 0 := (valuation E).ne_zero_iff.mpr hy
    rw [div_eq_iff hy0] at hdiv
    exact hdiv
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h0
      have hx0 : valuation E x = 0 := by
        rw [hc, h0, map_zero, map_zero, zero_mul]
      exact hx ((valuation E).zero_iff.mp hx0)
    refine ⟨Units.mk0 (valuation F c) ((valuation F).ne_zero_iff.mpr hc0), ?_⟩
    apply Units.ext
    have hy0 : valuation E y ≠ 0 := (valuation E).ne_zero_iff.mpr hy
    have hmap :
        Units.val
            ((Units.map (mapValueGroupWithZero F E).toMonoidHom)
              (Units.mk0 (valuation F c)
                ((valuation F).ne_zero_iff.mpr hc0))) =
          mapValueGroupWithZero F E (valuation F c) :=
      rfl
    have hdiv :
        Units.val
            (Units.mk0 (valuation E x) ((valuation E).ne_zero_iff.mpr hx) /
              Units.mk0 (valuation E y) ((valuation E).ne_zero_iff.mpr hy)) =
          valuation E x / valuation E y :=
      rfl
    rw [hmap, hdiv, hc, mul_div_cancel_right₀ _ hy0]

/-- The Frobenius quotient map is injective. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusQuotientMap_injective
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    Function.Injective (frobeniusQuotientMap L hL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  intro q1 q2 hq
  let x1 : L := valueGroupLift (L := L) q1.out
  let x2 : L := valueGroupLift (L := L) q2.out
  have hx1 : x1 ≠ 0 := valueGroupLift_ne_zero q1.out
  have hx2 : x2 ≠ 0 := valueGroupLift_ne_zero q2.out
  have hφ1 : frobeniusImageEquiv L hL x1 ≠ 0 := by
    intro h0
    have : frobeniusImageElt L hL x1 = 0 := congrArg Subtype.val h0
    have hx0 : (⟨x1.1, hL x1.2⟩ : pthRootField K) = 0 :=
      (pthRootFieldEquiv (K := K) (p := p)).injective (by
        rw [← frobeniusImageElt_eq, this, map_zero])
    exact hx1 (Subtype.ext
      (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hx0))
  have hφ2 : frobeniusImageEquiv L hL x2 ≠ 0 := by
    intro h0
    have : frobeniusImageElt L hL x2 = 0 := congrArg Subtype.val h0
    have hx0 : (⟨x2.1, hL x2.2⟩ : pthRootField K) = 0 :=
      (pthRootFieldEquiv (K := K) (p := p)).injective (by
        rw [← frobeniusImageElt_eq, this, map_zero])
    exact hx2 (Subtype.ext
      (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hx0))
  have himg :
      (QuotientGroup.mk
          (Units.mk0 (valuation M (frobeniusImageEquiv L hL x1))
            ((valuation M).ne_zero_iff.mpr hφ1)) :
            valueGroupQuotient (pthPowers K p) M) =
        QuotientGroup.mk
          (Units.mk0 (valuation M (frobeniusImageEquiv L hL x2))
            ((valuation M).ne_zero_iff.mpr hφ2)) := by
    simpa [frobeniusQuotientMap, x1, x2] using hq
  have hcosetM :=
    (valueGroupQuotient_eq_iff (F := pthPowers K p) (E := M) hφ1 hφ2).mp himg
  have hcosetL :=
    (valuation_coset_iff_frobeniusImage L hL hx1 hx2).mpr hcosetM
  have hqeq :
      (QuotientGroup.mk
          (Units.mk0 (valuation L x1) ((valuation L).ne_zero_iff.mpr hx1)) :
            valueGroupQuotient K L) =
        QuotientGroup.mk
          (Units.mk0 (valuation L x2) ((valuation L).ne_zero_iff.mpr hx2)) :=
    (valueGroupQuotient_eq_iff (F := K) (E := L) hx1 hx2).mpr hcosetL
  have h1 : (QuotientGroup.mk q1.out : valueGroupQuotient K L) = q1 :=
    QuotientGroup.out_eq' q1
  have h2 : (QuotientGroup.mk q2.out : valueGroupQuotient K L) = q2 :=
    QuotientGroup.out_eq' q2
  have hv1 : Units.mk0 (valuation L x1) ((valuation L).ne_zero_iff.mpr hx1) =
      q1.out := by
    apply Units.ext
    exact valuation_valueGroupLift q1.out
  have hv2 : Units.mk0 (valuation L x2) ((valuation L).ne_zero_iff.mpr hx2) =
      q2.out := by
    apply Units.ext
    exact valuation_valueGroupLift q2.out
  rw [← h1, ← h2, ← hv1, ← hv2]
  exact hqeq

/-- The Frobenius quotient map is surjective. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusQuotientMap_surjective
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    Function.Surjective (frobeniusQuotientMap L hL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  intro q
  let y : M := valueGroupLift (L := M) q.out
  have hy : y ≠ 0 := valueGroupLift_ne_zero q.out
  let x : L := (frobeniusImageEquiv L hL).symm y
  have hx : x ≠ 0 := by
    intro hx0
    apply hy
    have : y = frobeniusImageEquiv L hL x :=
      ((frobeniusImageEquiv L hL).apply_symm_apply y).symm
    rw [this, hx0]
    apply Subtype.ext
    change frobeniusImageElt L hL 0 = 0
    rw [frobeniusImageElt_eq]
    exact map_zero _
  let qx : valueGroupQuotient K L :=
    QuotientGroup.mk
      (Units.mk0 (valuation L x) ((valuation L).ne_zero_iff.mpr hx))
  refine ⟨qx, ?_⟩
  -- The chosen lift of `qx` may differ from `x` by a base value; the image
  -- classes still agree because Frobenius preserves cosets.
  let x' : L := valueGroupLift (L := L) qx.out
  have hx' : x' ≠ 0 := valueGroupLift_ne_zero qx.out
  have hclass :
      (QuotientGroup.mk
          (Units.mk0 (valuation L x') ((valuation L).ne_zero_iff.mpr hx')) :
            valueGroupQuotient K L) =
        qx := by
    have hv : Units.mk0 (valuation L x') ((valuation L).ne_zero_iff.mpr hx') =
        qx.out := by
      apply Units.ext
      exact valuation_valueGroupLift qx.out
    rw [hv]
    exact QuotientGroup.out_eq' qx
  have hcosetL :=
    (valueGroupQuotient_eq_iff (F := K) (E := L) hx' hx).mp (by
      simpa [qx] using hclass)
  have hcosetM :=
    (valuation_coset_iff_frobeniusImage L hL hx' hx).mp hcosetL
  have hφ' : frobeniusImageEquiv L hL x' ≠ 0 := by
    intro h0
    have : frobeniusImageElt L hL x' = 0 := congrArg Subtype.val h0
    have hx0 : (⟨x'.1, hL x'.2⟩ : pthRootField K) = 0 :=
      (pthRootFieldEquiv (K := K) (p := p)).injective (by
        rw [← frobeniusImageElt_eq, this, map_zero])
    exact hx' (Subtype.ext
      (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hx0))
  have hφx : frobeniusImageEquiv L hL x = y :=
    (frobeniusImageEquiv L hL).apply_symm_apply y
  have hφ : frobeniusImageEquiv L hL x ≠ 0 := by
    rwa [hφx]
  have himg :=
    (valueGroupQuotient_eq_iff (F := pthPowers K p) (E := M) hφ' hφ).mpr
      hcosetM
  have hqy : (QuotientGroup.mk
      (Units.mk0 (valuation M y) ((valuation M).ne_zero_iff.mpr hy)) :
        valueGroupQuotient (pthPowers K p) M) = q := by
    have hv : Units.mk0 (valuation M y) ((valuation M).ne_zero_iff.mpr hy) =
        q.out := by
      apply Units.ext
      exact valuation_valueGroupLift q.out
    rw [hv]
    exact QuotientGroup.out_eq' q
  -- `frobeniusQuotientMap qx` is the class of the image of `x'`.
  change frobeniusQuotientMap L hL qx = q
  simp only [frobeniusQuotientMap]
  -- Reduce to the class of `y`.
  have : (QuotientGroup.mk
      (Units.mk0 (valuation M (frobeniusImageEquiv L hL x'))
        ((valuation M).ne_zero_iff.mpr hφ')) :
          valueGroupQuotient (pthPowers K p) M) =
      QuotientGroup.mk
        (Units.mk0 (valuation M y) ((valuation M).ne_zero_iff.mpr hy)) := by
    rw [himg]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    simp [hφx]
  rw [this, hqy]

/-- Frobenius preserves the ramification index of finite subextensions. (Kuhlmann, Lemma 14.1) -/
theorem ramificationIdx_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L] :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    ramificationIdx K L =
      ramificationIdx (pthPowers K p) (frobeniusImage L hL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  have : Finite (valueGroupQuotient K L) :=
    finite_valueGroup_quotient (K := K) (L := L)
  have : Finite (valueGroupQuotient (pthPowers K p) M) :=
    finite_valueGroup_quotient (K := pthPowers K p) (L := M)
  have hbij : Function.Bijective (frobeniusQuotientMap L hL) :=
    ⟨frobeniusQuotientMap_injective L hL,
      frobeniusQuotientMap_surjective L hL⟩
  rw [ramificationIdx, ramificationIdx, Subgroup.index_eq_card,
    Subgroup.index_eq_card]
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

end ValuativeRel
