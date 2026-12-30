/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningImmediate
public import ValuationTheory.Tame.ValuationIndependence
public import ValuationTheory.Henselian.UniqueExtension
public import ValuationTheory.Conjugacy
public import ValuationTheory.Tame.SeparablyTame
public import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Coarsenings of unique algebraic extensions (Kuhlmann, §14.6)

For a henselian valued field, the unique extension of a coarsening is a
coarsening of the unique extension of the original valuation. Immediate
algebraic extensions and separable-algebraic maximality therefore persist
under coarsening.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField Polynomial ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

private theorem valuation_algEquiv_absolute
    [ValuativeRel K] [IsHenselian K] (σ : K̃ ≃ₐ[K] K̃) (z : K̃) :
    letI := absoluteValuativeRel K
    valuation K̃ (σ z) = valuation K̃ z :=
  letI := absoluteValuativeRel K
  valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
    ((topEquiv.trans σ).trans topEquiv.symm) ⟨z, trivial⟩

private theorem valuation_root_eq_of_minpoly
    [ValuativeRel K] [IsHenselian K] {x y : K̃}
    (hy : aeval y (minpoly K x) = 0) :
    letI := absoluteValuativeRel K
    valuation K̃ y = valuation K̃ x := by
  let := absoluteValuativeRel K
  have hx : IsIntegral K x :=
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hmin : minpoly K y = minpoly K x :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx)
      hy (minpoly.monic hx)).symm
  obtain ⟨τ, hτ⟩ :=
    (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := K̃)).mp hmin
  rw [← hτ]
  exact valuation_algEquiv_absolute τ x

private theorem valuation_multiset_sum_le_one
    [ValuativeRel K̃] {m : Multiset K̃}
    (hm : ∀ z ∈ m, valuation K̃ z ≤ 1) :
    valuation K̃ m.sum ≤ 1 := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
      (max_le (hm a (Multiset.mem_cons_self _ _))
        (ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)))

private theorem valuation_multiset_prod_eq
    [ValuativeRel K̃] {x : K̃} {s : Multiset K̃}
    (hs : ∀ r ∈ s, valuation K̃ r = valuation K̃ x) :
    valuation K̃ s.prod = valuation K̃ x ^ s.card := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.prod_cons, map_mul, hs a (Multiset.mem_cons_self _ _),
      ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr),
      Multiset.card_cons, pow_succ']

private theorem valuation_coeff_minpoly_le_one
    [ValuativeRel K] [IsHenselian K] {x : K̃}
    (hx : letI := absoluteValuativeRel K; valuation K̃ x ≤ 1) (n : ℕ) :
    valuation K ((minpoly K x).coeff n) ≤ 1 := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let f := minpoly K x
  have hfmon : f.Monic := minpoly.monic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hsplit : (f.map (algebraMap K K̃)).Splits := IsAlgClosed.splits _
  by_cases hn : f.natDegree < n
  · rw [coeff_eq_zero_of_natDegree_lt hn, map_zero]
    exact zero_le
  · have hle : n ≤ (f.map (algebraMap K K̃)).natDegree := by
      rw [natDegree_map]
      exact Nat.le_of_not_gt hn
    have hcoeff :=
      coeff_eq_esymm_roots_of_splits hsplit hle
    have hlead : (f.map (algebraMap K K̃)).leadingCoeff = 1 :=
      (hfmon.map _).leadingCoeff
    have hroots : ∀ r ∈ (f.map (algebraMap K K̃)).roots,
        valuation K̃ r = valuation K̃ x := fun r hr ↦
      valuation_root_eq_of_minpoly (by
        have hroot := isRoot_of_mem_roots hr
        rwa [IsRoot, eval_map, ← aeval_def] at hroot)
    have hes : valuation K̃
        ((f.map (algebraMap K K̃)).roots.esymm
          ((f.map (algebraMap K K̃)).natDegree - n)) ≤ 1 := by
      unfold Multiset.esymm
      refine valuation_multiset_sum_le_one fun z hz ↦ ?_
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hz
      have hsub := (Multiset.mem_powersetCard.mp hs).1
      have hcard := (Multiset.mem_powersetCard.mp hs).2
      have hsr : ∀ r ∈ s, valuation K̃ r = valuation K̃ x := fun r hr ↦
        hroots r (Multiset.mem_of_le hsub hr)
      rw [valuation_multiset_prod_eq hsr, hcard]
      exact pow_le_one₀ zero_le hx
    have hmap : valuation K̃ (algebraMap K K̃ (f.coeff n)) ≤ 1 := by
      have : (f.map (algebraMap K K̃)).coeff n =
          algebraMap K K̃ (f.coeff n) := coeff_map _ _
      rw [← this, hcoeff, hlead, one_mul, map_mul, map_pow,
        Valuation.map_neg, map_one, one_pow, one_mul]
      exact hes
    rwa [← mapValueGroupWithZero_valuation (A := K) (B := K̃),
      ← map_one (mapValueGroupWithZero K K̃),
      (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).le_iff_le]
      at hmap

/-- An element of `K̃` of absolute value `≤ 1` is integral over `𝒪[K]`
when `(K, v)` is henselian. (Kuhlmann, Proposition 14.27) -/
theorem isIntegral_of_valuation_le_one
    [ValuativeRel K] [IsHenselian K] {x : K̃}
    (hx : letI := absoluteValuativeRel K; valuation K̃ x ≤ 1) :
    IsIntegral 𝒪[K] x := by
  let f := minpoly K x
  have hfmon : f.Monic := minpoly.monic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hcoeff : ∀ n, f.coeff n ∈ 𝒪[K] := fun n ↦
    (Valuation.mem_valuationSubring_iff _ _).mpr
      (valuation_coeff_minpoly_le_one hx n)
  have hlifts : f ∈ lifts (algebraMap 𝒪[K] K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨f.coeff n, hcoeff n⟩, rfl⟩
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_degree_eq_and_monic hlifts hfmon
  refine ⟨p, hpm, ?_⟩
  have : aeval x (p.map (algebraMap 𝒪[K] K)) = 0 := by
    rw [hp]; exact minpoly.aeval K x
  rwa [aeval_map_algebraMap] at this

/-- Helper for Kuhlmann Proposition 14.27. -/
theorem mem_absoluteValuationSubring_of_isIntegral
    [ValuativeRel K] [IsHenselian K] {x : K̃}
    (hx : IsIntegral 𝒪[K] x) :
    letI := absoluteValuativeRel K
    x ∈ (valuation K̃).valuationSubring := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  refine ValuationSubring.mem_of_isIntegral
    (A := (valuation K).valuationSubring) ?_ hx
  exact ((ValuativeExtension.iff_comap_valuationSubring_eq K K̃).mp
    inferInstance).symm.le

/-- If `v(z) ≤ 1` for the original valuation, then `w(z) ≤ 1` for any
coarsening `w`. (Kuhlmann, Proposition 14.27) -/
theorem valuation_le_one_of_isCoarsening
    [v : ValuativeRel K] [hv : IsHenselian K] {w : ValuativeRel K}
    (h : IsCoarsening v w) (hw : @IsHenselian K _ w) {z : K̃}
    (hz : @valuation K̃ _ (@absoluteValuativeRel K _ v hv) z ≤ 1) :
    @valuation K̃ _ (@absoluteValuativeRel K _ w hw) z ≤ 1 := by
  have hcoeff : ∀ n, w.vle ((minpoly K z).coeff n) 1 := by
    intro n
    have hvn : letI := v; valuation K ((minpoly K z).coeff n) ≤ 1 :=
      @valuation_coeff_minpoly_le_one K _ v hv z hz n
    refine h _ 1 ?_
    let := v
    exact ((valuation K).vle_iff_le).mpr (by simpa using hvn)
  let := w
  let := hw
  let f := minpoly K z
  have hfmon : f.Monic := minpoly.monic
    (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
  have hmem : ∀ n, f.coeff n ∈ 𝒪[K] := fun n ↦
    (Valuation.mem_valuationSubring_iff _ _).mpr
      (by simpa using ((valuation K).vle_iff_le).mp (hcoeff n))
  have hlifts : f ∈ lifts (algebraMap 𝒪[K] K) := by
    rw [lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨f.coeff n, hmem n⟩, rfl⟩
  obtain ⟨p, hp, -, hpm⟩ := lifts_and_degree_eq_and_monic hlifts hfmon
  have hint : IsIntegral 𝒪[K] z := by
    refine ⟨p, hpm, ?_⟩
    have : aeval z (p.map (algebraMap 𝒪[K] K)) = 0 := by
      rw [hp]; exact minpoly.aeval K z
    rwa [aeval_map_algebraMap] at this
  exact (Valuation.mem_valuationSubring_iff _ _).mp
    (mem_absoluteValuationSubring_of_isIntegral hint)

/-- The unique extension of a coarsening is a coarsening of the unique
extension (Kuhlmann, §14.6). -/
theorem isCoarsening_absoluteValuativeRel
    [v : ValuativeRel K] [hv : IsHenselian K] {w : ValuativeRel K}
    (h : IsCoarsening v w) (hw : @IsHenselian K _ w) :
    IsCoarsening (@absoluteValuativeRel K _ v hv)
      (@absoluteValuativeRel K _ w hw) := by
  intro x y hxy
  let := v
  let := hv
  let vA := absoluteValuativeRel K
  let wA := @absoluteValuativeRel K _ w hw
  have hxyvle : vA.vle x y := hxy
  by_cases hy0 : y = 0
  · subst hy0
    have hx0 : x = 0 := by
      let := vA
      exact (Valuation.zero_iff _).mp
        (le_antisymm (((valuation K̃).vle_iff_le).mp
          (by simpa using hxyvle)) zero_le)
    simp [hx0]
  · have hz : @valuation K̃ _ vA (x * y⁻¹) ≤ 1 := by
      let := vA
      have hxyv : valuation K̃ x ≤ valuation K̃ y :=
        ((valuation K̃).vle_iff_le).mp hxyvle
      rw [map_mul, map_inv₀]
      exact (mul_inv_le_iff₀
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy0))).mpr
        (by simpa using hxyv)
    have hwz := valuation_le_one_of_isCoarsening (v := v) (hv := hv) h hw hz
    let := wA
    have hyv : valuation K̃ y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy0
    have hxyw : valuation K̃ x ≤ valuation K̃ y := by
      have := (mul_inv_le_iff₀ (zero_lt_iff.mpr hyv)).mp
        (by simpa [map_mul, map_inv₀] using hwz)
      simpa using this
    exact ((valuation K̃).vle_iff_le).mpr hxyw

end ValuativeRel
