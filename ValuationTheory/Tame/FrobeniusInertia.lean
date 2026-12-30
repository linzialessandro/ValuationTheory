/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusRamification
public import ValuationTheory.Ramification.AbsoluteIntersectionInertiaBasic

/-!
# Inertia degree under Frobenius

Frobenius identifies valuation rings and residue fields of a finite
subextension of `K^{1/p} / K` with those of its image over `K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- An element of `L` lies in the valuation ring iff its Frobenius image does.
(Kuhlmann, Lemma 14.1) -/
theorem valuation_le_one_iff_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x : L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    valuation L x ≤ 1 ↔
      valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL x) ≤ 1 := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersIntermediateValuativeRel M
  have : ValuativeExtension M K := ValuativeExtension.of_comap _ _
  have : ValuativeExtension L (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have h1 : frobeniusImageEquiv L hL (1 : L) = 1 := by
    apply Subtype.ext
    change frobeniusImageElt L hL 1 = 1
    rw [frobeniusImageElt_eq]
    exact map_one _
  have hcmp := frobeniusImage_valuation_le_iff L hL x 1
  -- Compare both sides with the algebraic closure and with `K`.
  have hL1 : valuation L x ≤ 1 ↔
      valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ≤ 1 := by
    have hx := mapValueGroupWithZero_valuation (A := L)
      (B := AlgebraicClosure K) x
    have h1' := mapValueGroupWithZero_valuation (A := L)
      (B := AlgebraicClosure K) (1 : L)
    have hcoe : (algebraMap L (AlgebraicClosure K) x : AlgebraicClosure K) =
        (x : AlgebraicClosure K) :=
      rfl
    have hcoe1 : (algebraMap L (AlgebraicClosure K) (1 : L) :
        AlgebraicClosure K) = 1 :=
      rfl
    have hone : valuation L (1 : L) = 1 := map_one _
    constructor
    · intro h
      have := (mapValueGroupWithZero_strictMono (A := L)
        (B := AlgebraicClosure K)).monotone h
      rw [hx, map_one, hcoe] at this
      exact this
    · intro h
      refine (mapValueGroupWithZero_strictMono (A := L)
        (B := AlgebraicClosure K)).le_iff_le.mp ?_
      rw [hx, map_one, hcoe]
      exact h
  have hM1 : valuation M (frobeniusImageEquiv L hL x) ≤ 1 ↔
      valuation K (frobeniusImageElt L hL x) ≤ 1 := by
    have hx := mapValueGroupWithZero_valuation (A := M) (B := K)
      (frobeniusImageEquiv L hL x)
    have h1' := mapValueGroupWithZero_valuation (A := M) (B := K) (1 : M)
    have hone : valuation M (1 : M) = 1 := map_one _
    constructor
    · intro h
      have := (mapValueGroupWithZero_strictMono (A := M) (B := K)).monotone h
      rw [hx, map_one] at this
      exact this
    · intro h
      refine (mapValueGroupWithZero_strictMono (A := M) (B := K)).le_iff_le.mp ?_
      rw [hx, map_one]
      exact h
  rw [hL1, hM1]
  have hφ1 : frobeniusImageElt L hL 1 = 1 := by
    rw [frobeniusImageElt_eq]
    exact map_one _
  simpa [hφ1] using hcmp

/-- Frobenius identifies `L` with its image as rings. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageRingEquiv
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    L ≃+* frobeniusImage L hL where
  toFun := frobeniusImageEquiv L hL
  invFun := (frobeniusImageEquiv L hL).symm
  left_inv := (frobeniusImageEquiv L hL).left_inv
  right_inv := (frobeniusImageEquiv L hL).right_inv
  map_mul' x y := by
    apply Subtype.ext
    change frobeniusImageElt L hL (x * y) =
      frobeniusImageElt L hL x * frobeniusImageElt L hL y
    rw [frobeniusImageElt_eq, frobeniusImageElt_eq, frobeniusImageElt_eq]
    have hxy : (⟨(x * y : L), hL (x * y).2⟩ : pthRootField K) =
        ⟨x.1, hL x.2⟩ * ⟨y.1, hL y.2⟩ :=
      rfl
    rw [hxy, map_mul]
  map_add' x y := by
    apply Subtype.ext
    change frobeniusImageElt L hL (x + y) =
      frobeniusImageElt L hL x + frobeniusImageElt L hL y
    rw [frobeniusImageElt_eq, frobeniusImageElt_eq, frobeniusImageElt_eq]
    have hxy : (⟨(x + y : L), hL (x + y).2⟩ : pthRootField K) =
        ⟨x.1, hL x.2⟩ + ⟨y.1, hL y.2⟩ :=
      rfl
    rw [hxy, map_add]

/-- Valuations on `L` compare exactly as valuations of the Frobenius images.
(Kuhlmann, Lemma 14.1) -/
theorem valuation_le_iff_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x y : L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    valuation L x ≤ valuation L y ↔
      valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL x) ≤
        valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL y) := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersIntermediateValuativeRel M
  have : ValuativeExtension M K := ValuativeExtension.of_comap _ _
  have : ValuativeExtension L (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have hLxy : valuation L x ≤ valuation L y ↔
      valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ≤
        valuation (AlgebraicClosure K) (y : AlgebraicClosure K) := by
    have hx := mapValueGroupWithZero_valuation (A := L)
      (B := AlgebraicClosure K) x
    have hy := mapValueGroupWithZero_valuation (A := L)
      (B := AlgebraicClosure K) y
    have hcoex : algebraMap L (AlgebraicClosure K) x =
        (x : AlgebraicClosure K) :=
      rfl
    have hcoey : algebraMap L (AlgebraicClosure K) y =
        (y : AlgebraicClosure K) :=
      rfl
    constructor
    · intro h
      have := (mapValueGroupWithZero_strictMono (A := L)
        (B := AlgebraicClosure K)).monotone h
      rwa [hx, hy, hcoex, hcoey] at this
    · intro h
      refine (mapValueGroupWithZero_strictMono (A := L)
        (B := AlgebraicClosure K)).le_iff_le.mp ?_
      rwa [hx, hy, hcoex, hcoey]
  have hMxy :
      valuation M (frobeniusImageEquiv L hL x) ≤
          valuation M (frobeniusImageEquiv L hL y) ↔
        valuation K (frobeniusImageElt L hL x) ≤
          valuation K (frobeniusImageElt L hL y) := by
    have hx := mapValueGroupWithZero_valuation (A := M) (B := K)
      (frobeniusImageEquiv L hL x)
    have hy := mapValueGroupWithZero_valuation (A := M) (B := K)
      (frobeniusImageEquiv L hL y)
    constructor
    · intro h
      have := (mapValueGroupWithZero_strictMono (A := M) (B := K)).monotone h
      rwa [hx, hy] at this
    · intro h
      refine (mapValueGroupWithZero_strictMono (A := M) (B := K)).le_iff_le.mp ?_
      rwa [hx, hy]
  rw [hLxy, hMxy]
  exact frobeniusImage_valuation_le_iff L hL x y

/-- Frobenius preserves the valuative relation on `L`. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageRingEquiv_vle
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x y : L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    frobeniusImageRingEquiv L hL x ≤ᵥ frobeniusImageRingEquiv L hL y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  let := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
  have hM := (valuation (frobeniusImage L hL)).vle_iff_le
    (x := frobeniusImageRingEquiv L hL x)
    (y := frobeniusImageRingEquiv L hL y)
  have hL' := (valuation L).vle_iff_le (x := x) (y := y)
  rw [hM, hL']
  exact (valuation_le_iff_frobeniusImage L hL x y).symm

/-- Frobenius on the base preserves the valuative relation. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusEquivPthPowers_vle (x y : K) :
    letI := pthPowersValuativeRel K p
    frobeniusEquivPthPowers (K := K) (p := p) x ≤ᵥ
        frobeniusEquivPthPowers (K := K) (p := p) y ↔
      x ≤ᵥ y := by
  let := pthPowersValuativeRel K p
  have : ValuativeExtension (pthPowers K p) K :=
    valuativeExtension_pthPowers (K := K) (p := p)
  have hP := (valuation (pthPowers K p)).vle_iff_le
    (x := frobeniusEquivPthPowers (K := K) (p := p) x)
    (y := frobeniusEquivPthPowers (K := K) (p := p) y)
  have hK := (valuation K).vle_iff_le (x := x) (y := y)
  rw [hP, hK]
  have hx := mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K)
    (frobeniusEquivPthPowers (K := K) (p := p) x)
  have hy := mapValueGroupWithZero_valuation (A := pthPowers K p) (B := K)
    (frobeniusEquivPthPowers (K := K) (p := p) y)
  have hpowx : valuation K
      (algebraMap (pthPowers K p) K
        (frobeniusEquivPthPowers (K := K) (p := p) x)) =
      valuation K x ^ p := by
    change valuation K
        ((frobeniusEquivPthPowers (K := K) (p := p) x : pthPowers K p) : K) =
      valuation K x ^ p
    rw [frobeniusEquivPthPowers_apply, map_pow]
  have hpowy : valuation K
      (algebraMap (pthPowers K p) K
        (frobeniusEquivPthPowers (K := K) (p := p) y)) =
      valuation K y ^ p := by
    change valuation K
        ((frobeniusEquivPthPowers (K := K) (p := p) y : pthPowers K p) : K) =
      valuation K y ^ p
    rw [frobeniusEquivPthPowers_apply, map_pow]
  constructor
  · intro h
    have := (mapValueGroupWithZero_strictMono
      (A := pthPowers K p) (B := K)).monotone h
    rw [hx, hy, hpowx, hpowy] at this
    exact (pow_le_pow_iff_of_charP (p := p)).mp this
  · intro h
    refine (mapValueGroupWithZero_strictMono
      (A := pthPowers K p) (B := K)).le_iff_le.mp ?_
    rw [hx, hy, hpowx, hpowy]
    exact (pow_le_pow_iff_of_charP (p := p)).mpr h

omit [ValuativeRel K] in
/-- Frobenius intertwines the inclusions of the base fields. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageRingEquiv_algebraMap
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (c : K) :
    frobeniusImageRingEquiv L hL (algebraMap K L c) =
      algebraMap (pthPowers K p) (frobeniusImage L hL)
        (frobeniusEquivPthPowers (K := K) (p := p) c) := by
  apply Subtype.ext
  change frobeniusImageElt L hL (algebraMap K L c) =
    ((frobeniusEquivPthPowers (K := K) (p := p) c : pthPowers K p) : K)
  rw [frobeniusImageElt_eq, frobeniusEquivPthPowers_apply]
  exact pthRootFieldEquiv_algebraMap c

/-- Residue-field isomorphism induced by Frobenius on `L`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusResidueFieldEquiv
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    𝓀[L] ≃+* 𝓀[frobeniusImage L hL] :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel L
  letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
  AbsoluteIntersection.residueFieldEquivOfRingEquiv
    (frobeniusImageRingEquiv L hL) (frobeniusImageRingEquiv_vle L hL)

/-- Residue-field isomorphism induced by Frobenius on `K`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusBaseResidueFieldEquiv :
    letI := pthPowersValuativeRel K p
    𝓀[K] ≃+* 𝓀[pthPowers K p] :=
  letI := pthPowersValuativeRel K p
  AbsoluteIntersection.residueFieldEquivOfRingEquiv
    (frobeniusEquivPthPowers (K := K) (p := p))
    (fun x y ↦ frobeniusEquivPthPowers_vle (K := K) (p := p) x y)

/-- Frobenius preserves the inertia degree of finite subextensions. (Kuhlmann, Lemma 14.1) -/
theorem inertiaDeg_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    inertiaDeg K L =
      inertiaDeg (pthPowers K p) (frobeniusImage L hL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  have hcomm :
      (algebraMap 𝓀[pthPowers K p] 𝓀[M]).comp
          (frobeniusBaseResidueFieldEquiv (K := K) (p := p)).toRingHom =
        (frobeniusResidueFieldEquiv L hL).toRingHom.comp
          (algebraMap 𝓀[K] 𝓀[L]) :=
    AbsoluteIntersection.residueFieldEquivOfRingEquiv_comp
      (frobeniusEquivPthPowers (K := K) (p := p))
      (frobeniusImageRingEquiv L hL)
      (fun x y ↦ frobeniusEquivPthPowers_vle (K := K) (p := p) x y)
      (frobeniusImageRingEquiv_vle L hL)
      (frobeniusImageRingEquiv_algebraMap L hL)
  exact Algebra.finrank_eq_of_equiv_equiv
    (frobeniusBaseResidueFieldEquiv (K := K) (p := p))
    (frobeniusResidueFieldEquiv L hL) hcomm

end ValuativeRel
