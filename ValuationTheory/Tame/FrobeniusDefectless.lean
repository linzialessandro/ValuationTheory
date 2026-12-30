/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusValuation
public import ValuationTheory.Defect.Defectless
public import ValuationTheory.Conjugacy

/-!
# Defectlessness under Frobenius (Kuhlmann, Lemma 14.1)

Finite purely inseparable extensions have a unique valuation extension, so
defectlessness is the equality `e f = [L : K]`. Frobenius identifies these
invariants for `K^{1/p} / K` and `K / K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The restricted valuative relation on a subextension of `K / K^p`. (Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def pthPowersIntermediateValuativeRel
    (M : IntermediateField (pthPowers K p) K) : ValuativeRel M :=
  ValuativeRel.comap (algebraMap M K)

/-- A subextension of `K / K^p` is a valuative extension of `K^p`. (Kuhlmann, Lemma 14.1) -/
theorem valuativeExtension_pthPowersIntermediate
    (M : IntermediateField (pthPowers K p) K) :
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel M
    ValuativeExtension (pthPowers K p) M := by
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  refine ⟨fun a b ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

omit [ValuativeRel K] in
/-- Finite subextensions of `K^{1/p} / K` are purely inseparable. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_of_le_pthRootField
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    IsPurelyInseparable K L := by
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro x
  have hx : (x : AlgebraicClosure K) ^ p ∈
      (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    mem_pthRootField.mp (hL x.2)
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
  refine ⟨1, y, ?_⟩
  apply Subtype.ext
  simpa using hy

omit [ValuativeRel K] in
/-- Finite subextensions of `K / K^p` are purely inseparable. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_pthPowersIntermediate
    (M : IntermediateField (pthPowers K p) K) :
    IsPurelyInseparable (pthPowers K p) M :=
  inferInstance

/-- The image of an element of `L` under Frobenius. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageElt
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x : L) : K :=
  ((frobeniusImageEquiv L hL x : frobeniusImage L hL) : K)

omit [ValuativeRel K] in

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobeniusImageElt_eq
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x : L) :
    frobeniusImageElt L hL x = pthRootFieldEquiv ⟨x.1, hL x.2⟩ :=
  rfl

/-- Algebraic-closure values of `x ∈ L` and of its Frobenius image. (Kuhlmann, Lemma 14.1) -/
theorem valuation_frobeniusImageElt
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x : L) :
    letI := algebraicClosureValuativeRel K
    valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (frobeniusImageElt L hL x)) =
      valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p := by
  let := algebraicClosureValuativeRel K
  rw [frobeniusImageElt_eq, valuation_pthRootFieldEquiv]

/-- Corresponding elements of `L` and its Frobenius image have comparable
valuations after transport to `K`. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImage_valuation_le_iff
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x y : L) :
    letI := algebraicClosureValuativeRel K
    valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ≤
        valuation (AlgebraicClosure K) (y : AlgebraicClosure K) ↔
      valuation K (frobeniusImageElt L hL x) ≤
        valuation K (frobeniusImageElt L hL y) := by
  simpa [frobeniusImageElt_eq] using
    pthRootFieldEquiv_valuation_le_iff
      (⟨x.1, hL x.2⟩ : pthRootField K) ⟨y.1, hL y.2⟩

/-- A value of `L` comes from `K` iff the Frobenius image value comes from `K^p`.
(Kuhlmann, Lemma 14.1) -/
theorem valuation_mem_range_iff_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) {x : L} (_hx : x ≠ 0) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    (∃ c : K, valuation L x =
        mapValueGroupWithZero K L (valuation K c)) ↔
      ∃ d : pthPowers K p,
        valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL x) =
          mapValueGroupWithZero (pthPowers K p) (frobeniusImage L hL)
            (valuation (pthPowers K p) d) := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  have := valuativeExtension_pthPowers (K := K) (p := p)
  have : ValuativeExtension L (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have : ValuativeExtension M K := ValuativeExtension.of_comap _ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨frobeniusEquivPthPowers c, ?_⟩
    have hLval : valuation (AlgebraicClosure K) (x : AlgebraicClosure K) =
        valuation (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) c) := by
      have hmap := congrArg (mapValueGroupWithZero L (AlgebraicClosure K)) hc
      simpa [mapValueGroupWithZero_valuation] using hmap
    have himg := valuation_frobeniusImageElt L hL x
    have hcimg : valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (frobeniusImageElt L hL x)) =
          valuation (AlgebraicClosure K)
            (algebraMap K (AlgebraicClosure K) (c ^ p)) := by
      rw [himg, hLval, map_pow, map_pow]
    have hK : valuation K (frobeniusImageElt L hL x) = valuation K (c ^ p) :=
      (mapValueGroupWithZero_strictMono (A := K)
        (B := AlgebraicClosure K)).injective (by
          rwa [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation])
    apply (mapValueGroupWithZero_strictMono (A := M) (B := K)).injective
    have hleft := mapValueGroupWithZero_valuation (A := M) (B := K)
      (frobeniusImageEquiv L hL x)
    have hmid := mapValueGroupWithZero_valuation (A := pthPowers K p) (B := M)
      (frobeniusEquivPthPowers c)
    have hright := mapValueGroupWithZero_valuation (A := M) (B := K)
      (algebraMap (pthPowers K p) M (frobeniusEquivPthPowers c))
    have hcomp :
        mapValueGroupWithZero M K
            (mapValueGroupWithZero (pthPowers K p) M
              (valuation (pthPowers K p) (frobeniusEquivPthPowers c))) =
          valuation K (c ^ p) := by
      rw [hmid, hright]
      rfl
    rw [hleft, hcomp]
    exact hK
  · rintro ⟨d, hd⟩
    obtain ⟨c, hc⟩ := (frobeniusEquivPthPowers (K := K) (p := p)).surjective d
    refine ⟨c, ?_⟩
    have hdK : valuation K (frobeniusImageElt L hL x) =
        valuation K ((d : pthPowers K p) : K) := by
      have hmap := congrArg (mapValueGroupWithZero M K) hd
      have hleft := mapValueGroupWithZero_valuation (A := M) (B := K)
        (frobeniusImageEquiv L hL x)
      have hmid := mapValueGroupWithZero_valuation (A := pthPowers K p) (B := M) d
      have hright := mapValueGroupWithZero_valuation (A := M) (B := K)
        (algebraMap (pthPowers K p) M d)
      have hcomp :
          mapValueGroupWithZero M K
              (mapValueGroupWithZero (pthPowers K p) M
                (valuation (pthPowers K p) d)) =
            valuation K (d : K) := by
        rw [hmid, hright]
        rfl
      rw [hleft, hcomp] at hmap
      exact hmap
    have hpow : valuation K (frobeniusImageElt L hL x) = valuation K (c ^ p) := by
      rw [hdK, ← hc]
      rfl
    have himg := valuation_frobeniusImageElt L hL x
    have hcl : valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p =
        valuation (AlgebraicClosure K)
          (algebraMap K (AlgebraicClosure K) c) ^ p := by
      have hmap := congrArg (mapValueGroupWithZero K (AlgebraicClosure K)) hpow
      rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        map_pow, map_pow] at hmap
      exact himg.symm.trans hmap
    have hLval : valuation (AlgebraicClosure K) (x : AlgebraicClosure K) =
        valuation (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) c) :=
      (pow_left_inj₀ zero_le zero_le
        (Nat.Prime.ne_zero (Fact.out : p.Prime))).1 hcl
    apply (mapValueGroupWithZero_strictMono (A := L)
      (B := AlgebraicClosure K)).injective
    simp only [mapValueGroupWithZero_valuation]
    exact hLval

/-- Values lie in the same base coset iff the Frobenius images do. (Kuhlmann, Lemma 14.1) -/
theorem valuation_coset_iff_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel L
    haveI := valuativeExtension_intermediate L
    letI := pthPowersValuativeRel K p
    letI := pthPowersIntermediateValuativeRel (frobeniusImage L hL)
    haveI := valuativeExtension_pthPowersIntermediate (frobeniusImage L hL)
    (∃ c : K, valuation L x =
        mapValueGroupWithZero K L (valuation K c) * valuation L y) ↔
      ∃ d : pthPowers K p,
        valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL x) =
          mapValueGroupWithZero (pthPowers K p) (frobeniusImage L hL)
              (valuation (pthPowers K p) d) *
            valuation (frobeniusImage L hL) (frobeniusImageEquiv L hL y) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  let M := frobeniusImage L hL
  let := pthPowersValuativeRel K p
  let := pthPowersIntermediateValuativeRel M
  have := valuativeExtension_pthPowersIntermediate M
  have hxy : x * y⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
  have hφy : frobeniusImageEquiv L hL y ≠ 0 := by
    intro h0
    apply hy
    have : frobeniusImageElt L hL y = 0 := congrArg Subtype.val h0
    have : pthRootFieldEquiv ⟨y.1, hL y.2⟩ = 0 := this
    have : (⟨y.1, hL y.2⟩ : pthRootField K) = 0 :=
      (pthRootFieldEquiv (K := K) (p := p)).injective (by simp [this])
    exact Subtype.ext (congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) this)
  have hφdiv : frobeniusImageEquiv L hL (x * y⁻¹) =
      frobeniusImageEquiv L hL x * (frobeniusImageEquiv L hL y)⁻¹ := by
    apply Subtype.ext
    change frobeniusImageElt L hL (x * y⁻¹) =
      frobeniusImageElt L hL x * (frobeniusImageElt L hL y)⁻¹
    rw [frobeniusImageElt_eq, frobeniusImageElt_eq, frobeniusImageElt_eq]
    have : (⟨(x * y⁻¹ : L), hL (x * y⁻¹).2⟩ : pthRootField K) =
        ⟨x.1, hL x.2⟩ * ⟨y.1, hL y.2⟩⁻¹ :=
      rfl
    rw [this, map_mul, map_inv₀]
  have hrange := valuation_mem_range_iff_frobeniusImage L hL hxy
  constructor
  · rintro ⟨c, hc⟩
    have hxdiv : valuation L (x * y⁻¹) =
        mapValueGroupWithZero K L (valuation K c) := by
      have hy0 : valuation L y ≠ 0 := (valuation L).ne_zero_iff.mpr hy
      rw [Valuation.map_mul, map_inv₀, hc, mul_assoc, mul_inv_cancel₀ hy0,
        mul_one]
    obtain ⟨d, hd⟩ := hrange.mp ⟨c, hxdiv⟩
    refine ⟨d, ?_⟩
    have hyM : valuation M (frobeniusImageEquiv L hL y) ≠ 0 :=
      (valuation M).ne_zero_iff.mpr hφy
    rw [hφdiv, Valuation.map_mul, map_inv₀] at hd
    have hmul := congrArg
      (fun t ↦ t * valuation M (frobeniusImageEquiv L hL y)) hd
    rw [mul_assoc, inv_mul_cancel₀ hyM, mul_one] at hmul
    exact hmul
  · rintro ⟨d, hd⟩
    have hyM : valuation M (frobeniusImageEquiv L hL y) ≠ 0 :=
      (valuation M).ne_zero_iff.mpr hφy
    have himg : valuation M (frobeniusImageEquiv L hL (x * y⁻¹)) =
        mapValueGroupWithZero (pthPowers K p) M
          (valuation (pthPowers K p) d) := by
      rw [hφdiv, Valuation.map_mul, map_inv₀, hd, mul_assoc,
        mul_inv_cancel₀ hyM, mul_one]
    obtain ⟨c, hc⟩ := hrange.mpr ⟨d, himg⟩
    refine ⟨c, ?_⟩
    have hy0 : valuation L y ≠ 0 := (valuation L).ne_zero_iff.mpr hy
    rw [Valuation.map_mul, map_inv₀] at hc
    rw [← hc, mul_assoc, inv_mul_cancel₀ hy0, mul_one]

end ValuativeRel
