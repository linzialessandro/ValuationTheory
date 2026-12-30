/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MinimalPurelyWild
public import ValuationTheory.FieldTheory.Theorem12_28
public import ValuationTheory.Ramification.AbsoluteImmediate
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Additive polynomials for minimal purely wild extensions (Kuhlmann, §13.6, Theorem 13.24, Part 2)

For a minimal separable purely wild extension `L / K` of a henselian valued field `(K, v)` of
prime characteristic `p`, this file proves **Kuhlmann, §13.6, Theorem 13.24 (Part 2)**:
* `ValuativeRel.minimalPurelyWild_condition12_9` : `L / K` satisfies condition (12.9) with `K^r`.
* `ValuativeRel.theorem13_24_exists_additivePoly` : there exist a monic additive `p`-polynomial
  `A(X) ∈ 𝒪_K[X]`, `ϑ ∈ L`, and `c ∈ K` with `L = K(ϑ)`, `A(ϑ) = c`, and `minpoly K ϑ = A - C c`.
* `ValuativeRel.theorem13_24_exists_additivePoly_of_isImmediate` : if `(K | k, v)` is an immediate
  extension of henselian fields, `A(X)` may already be chosen in `𝒪_k[X]`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.6, Theorem 13.24.
-/

@[expose] public section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

section Theorem1324Part2

/-- **Kuhlmann, §13.6, Theorem 13.24**: a minimal separable purely wild extension `L / K` of a
henselian valued field of residue characteristic `p > 0` satisfies condition (12.9) with the
absolute ramification field `K^r`. -/
theorem minimalPurelyWild_condition12_9 {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] {L : IntermediateField K (AlgebraicClosure K)}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ separableClosure K (AlgebraicClosure K)) :
    FieldTheory.Condition12_9 p L (absoluteRamificationField K) := by
  obtain ⟨hgal_sup, hfin, hgal_r, hcomm, hpow⟩ :=
    minimalPurelyWild_ramification_structure (p := p) hL hsep
  exact
    { isGalois_K' := isGalois_absoluteRamificationField K
      inf_eq_bot := (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot (K := K)).mp hL.1
      isGalois_sup := hgal_sup, finiteDimensional_sup := hfin, isGalois_sup_K' := hgal_r
      comm_gal := hcomm, pow_gal := hpow }

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma theorem13_24_charP_residueField (K : Type*) [Field K] [ValuativeRel K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] : CharP 𝓀[K] p := by
  have hp0 : (p : 𝓀[K]) = 0 := by
    have hO : (p : 𝒪[K]) = 0 := Subtype.ext (by simp)
    simpa using congrArg (IsLocalRing.residue 𝒪[K]) hO
  refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨k, hk⟩ ↦ by rw [hk, Nat.cast_mul, hp0, zero_mul]⟩⟩
  by_contra hndvd
  have hcop : Nat.Coprime n p := (hp.out.coprime_iff_not_dvd.mpr hndvd).symm
  have hab : ((Nat.gcd n p : ℕ) : ℤ) = (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p :=
    Nat.gcd_eq_gcd_ab n p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hab
  have hcast := congrArg (Int.cast (R := 𝓀[K])) hab
  simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast, hn, hp0,
    zero_mul, add_zero] at hcast
  exact one_ne_zero hcast

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma mem_integer_of_algebraMap_mem {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {a : K} (ha : letI := absoluteValuativeRel K
      algebraMap K (AlgebraicClosure K) a ∈ 𝒪[AlgebraicClosure K]) : a ∈ 𝒪[K] := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  change valuation K a ≤ 1
  rw [← map_one (valuation K), ← (valuation K).vle_iff_le,
    ← ValuativeExtension.vle_iff_vle (A := K) (B := AlgebraicClosure K), map_one,
    (valuation (AlgebraicClosure K)).vle_iff_le, map_one]
  exact ha

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma exists_nonzero_mul_mem_integer {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] (x : AlgebraicClosure K) :
    letI := absoluteValuativeRel K
    ∃ c : K, c ≠ 0 ∧ algebraMap K (AlgebraicClosure K) c * x ∈ 𝒪[AlgebraicClosure K] := by
  classical
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let f := minpoly K x; let n := f.natDegree
  have hx_int : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have hn_pos : 0 < n := minpoly.natDegree_pos hx_int
  let g : ℕ → K := fun i ↦ if f.coeff i ∈ 𝒪[K] then 1 else (f.coeff i)⁻¹
  let c : K := ∏ i ∈ Finset.range n, g i
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
    dsimp only [g]; split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero fun h0 ↦ h (h0 ▸ zero_mem 𝒪[K])
  have hg_mem : ∀ i, g i ∈ 𝒪[K] := fun i ↦ by
    dsimp only [g]; split_ifs with h
    · exact one_mem 𝒪[K]
    · exact ((valuation K).valuationSubring.mem_or_inv_mem _).resolve_left h
  have hc_mem : c ∈ 𝒪[K] := prod_mem fun i _ ↦ hg_mem i
  have hcf_mem : ∀ i < n, c * f.coeff i ∈ 𝒪[K] := fun i hi ↦ by
    dsimp only [c]
    rw [← Finset.mul_prod_erase (Finset.range n) g (Finset.mem_range.mpr hi), mul_right_comm]
    refine mul_mem ?_ (prod_mem fun j _ ↦ hg_mem j)
    dsimp only [g]; split_ifs with h
    · rwa [one_mul]
    · rw [inv_mul_cancel₀ (fun h0 : f.coeff i = 0 ↦ h (h0 ▸ zero_mem 𝒪[K]))]; exact one_mem 𝒪[K]
  refine ⟨c, hc0, ?_⟩
  let y := algebraMap K (AlgebraicClosure K) c * x
  by_contra hy
  have hy_gt : (1 : ValueGroupWithZero (AlgebraicClosure K)) < valuation (AlgebraicClosure K) y :=
    not_le.mp hy
  have h0 : ∑ i ∈ Finset.range (n + 1),
      algebraMap K (AlgebraicClosure K) (f.coeff i) * x ^ i = 0 := by
    rw [← Polynomial.eval₂_eq_sum_range, ← Polynomial.aeval_def, minpoly.aeval]
  rw [Finset.sum_range_succ, (minpoly.monic hx_int).coeff_natDegree, map_one, one_mul] at h0
  have hxn : x ^ n = -∑ i ∈ Finset.range n,
      algebraMap K (AlgebraicClosure K) (f.coeff i) * x ^ i := eq_neg_of_add_eq_zero_right h0
  have hyn : y ^ n = -∑ i ∈ Finset.range n,
      algebraMap K (AlgebraicClosure K) (c ^ (n - i) * f.coeff i) * y ^ i := by
    calc y ^ n = (algebraMap K (AlgebraicClosure K) c) ^ n * x ^ n := mul_pow _ _ _
      _ = -(∑ i ∈ Finset.range n, (algebraMap K (AlgebraicClosure K) c) ^ n *
          (algebraMap K (AlgebraicClosure K) (f.coeff i) * x ^ i)) := by
          rw [hxn, mul_neg, Finset.mul_sum]
      _ = -∑ i ∈ Finset.range n,
          algebraMap K (AlgebraicClosure K) (c ^ (n - i) * f.coeff i) * y ^ i := by
          congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [map_mul, map_pow, mul_pow, mul_assoc, mul_left_comm (algebraMap K _ (f.coeff i)),
            ← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
          exact mul_assoc _ _ _
  have hsum_le : ∀ (s : Finset ℕ) (u : ℕ → AlgebraicClosure K) (B : ValueGroupWithZero _),
      (∀ i ∈ s, valuation (AlgebraicClosure K) (u i) ≤ B) →
      valuation (AlgebraicClosure K) (∑ i ∈ s, u i) ≤ B := fun s u B hB ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (hB a (Finset.mem_insert_self a s))
          (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))
  have hpow_mono : ∀ a b : ℕ, a ≤ b →
      (valuation (AlgebraicClosure K) y) ^ a ≤ (valuation (AlgebraicClosure K) y) ^ b := by
    intro a b hab; induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      calc _ ≤ (valuation (AlgebraicClosure K) y) ^ m * 1 := by simpa using ih
        _ ≤ _ := by rw [pow_succ]; exact mul_le_mul' le_rfl hy_gt.le
  have hle : (valuation (AlgebraicClosure K) y) ^ n ≤
      (valuation (AlgebraicClosure K) y) ^ (n - 1) := by
    rw [← map_pow, hyn, Valuation.map_neg]; refine hsum_le _ _ _ fun i hi ↦ ?_
    have hlt : i < n := Finset.mem_range.mp hi
    have hmem : c ^ (n - i) * f.coeff i ∈ 𝒪[K] := by
      rw [show n - i = (n - i - 1) + 1 by omega, pow_succ, mul_assoc]
      exact mul_mem (pow_mem hc_mem _) (hcf_mem i hlt)
    have hval1 : valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (c ^ (n - i) * f.coeff i)) ≤ 1 := by
      rw [← map_one (valuation (AlgebraicClosure K)),
        ← (valuation (AlgebraicClosure K)).vle_iff_le,
        ← map_one (algebraMap K (AlgebraicClosure K)),
        ValuativeExtension.vle_iff_vle (A := K) (B := AlgebraicClosure K),
        (valuation K).vle_iff_le, map_one]; exact hmem
    rw [map_mul, map_pow]
    exact le_trans
      (by simpa using mul_le_mul' hval1 (le_refl ((valuation (AlgebraicClosure K) y) ^ i)))
      (hpow_mono i (n - 1) (by omega))
  have hgn : (valuation (AlgebraicClosure K) y) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hy_gt))
  have hpow : (valuation (AlgebraicClosure K) y) ^ n =
      (valuation (AlgebraicClosure K) y) ^ (n - 1) * valuation (AlgebraicClosure K) y := by
    rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  rw [hpow] at hle
  have h2 := mul_le_mul' (le_refl ((valuation (AlgebraicClosure K) y) ^ (n - 1))⁻¹) hle
  rw [← mul_assoc, inv_mul_cancel₀ hgn, one_mul] at h2
  exact not_le_of_gt hy_gt h2

private lemma comap_vle_iff' {R S : Type*} [CommRing R] [CommRing S] [vS : ValuativeRel S]
    (f : R →+* S) (a b : R) :
    (@ValuativeRel.comap R S _ _ vS f).vle a b ↔ vS.vle (f a) (f b) := by
  let := ValuativeRel.comap f
  rw [ValuativeRel.comap_vle_iff]

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma mem_integer_algEquiv_of_isHenselian {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {K₀ : IntermediateField K (AlgebraicClosure K)} (ρ : K₀ ≃ₐ[K] K₀) {x : K₀}
    (hx : letI := absoluteValuativeRel K; (x : AlgebraicClosure K) ∈ 𝒪[AlgebraicClosure K]) :
    letI := absoluteValuativeRel K; (ρ x : AlgebraicClosure K) ∈ 𝒪[AlgebraicClosure K] := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let f : K₀ →ₐ[K] AlgebraicClosure K := K₀.val.comp ρ.toAlgHom
  let fL := f.liftNormal (AlgebraicClosure K)
  let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
    AlgEquiv.ofBijective fL (fL.normal_bijective K (AlgebraicClosure K) (AlgebraicClosure K))
  have hσx : σ x.1 = (ρ x : AlgebraicClosure K) := by
    simpa [σ, fL, f] using AlgHom.liftNormal_commutes f (AlgebraicClosure K) x
  let w : extensions K (AlgebraicClosure K) :=
    ⟨ValuativeRel.comap σ.toRingHom, by
      let := ValuativeRel.comap σ.toRingHom
      exact ⟨fun a b ↦ by
        rw [@ValuativeRel.comap_vle_iff _ _ _ _ (absoluteValuativeRel K) σ.toRingHom]
        have h1 : σ.toRingHom (algebraMap K _ a) = algebraMap K _ a := σ.commutes a
        have h2 : σ.toRingHom (algebraMap K _ b) = algebraMap K _ b := σ.commutes b
        rw [h1, h2]; exact (absoluteValuativeExtension K).vle_iff_vle a b⟩⟩
  have hcomap : @ValuativeRel.comap _ (AlgebraicClosure K) _ _
      (absoluteValuativeRel K) σ.toRingHom = absoluteValuativeRel K :=
    congrArg Subtype.val (defaultExtension_eq_of_isHenselian K w).symm
  change valuation (AlgebraicClosure K) (ρ x : AlgebraicClosure K) ≤ 1
  rw [← hσx, ← map_one (valuation (AlgebraicClosure K)),
    ← (valuation (AlgebraicClosure K)).vle_iff_le]
  change (absoluteValuativeRel K).vle (σ.toRingHom x.1) 1
  rw [← map_one σ.toRingHom, ← comap_vle_iff' σ.toRingHom, hcomap,
    (valuation (AlgebraicClosure K)).vle_iff_le, map_one]
  exact hx

/-- **Kuhlmann, §13.6, Theorem 13.24 (Part 2a)**: for a minimal separable purely wild extension
`L / K` of a henselian valued field `(K, v)` of prime characteristic `p`, there exist a monic
additive `p`-polynomial `A(X) ∈ 𝒪_K[X]`, `ϑ ∈ L`, and `c ∈ K` such that `L = K(ϑ)`,
`A(ϑ) = c`, and `minpoly K ϑ = A - C c`. -/
theorem theorem13_24_exists_additivePoly {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {L : IntermediateField K (AlgebraicClosure K)}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ separableClosure K (AlgebraicClosure K)) :
    ∃ (A : K[X]) (ϑ : L) (c : K),
      FieldTheory.IsMonicAdditivePoly p A ∧ (∀ i, A.coeff i ∈ 𝒪[K]) ∧
      IntermediateField.adjoin K {(ϑ : AlgebraicClosure K)} = L ∧
      Polynomial.aeval (ϑ : AlgebraicClosure K) A = algebraMap K (AlgebraicClosure K) c ∧
      minpoly K (ϑ : AlgebraicClosure K) = A - Polynomial.C c := by
  have : CharP 𝓀[K] p := theorem13_24_charP_residueField K p
  obtain ⟨K₀, _, hK₀_fin, h0⟩ :=
    FieldTheory.lemma12_25 (minimalPurelyWild_condition12_9 (p := p) hL hsep)
  have : FiniteDimensional K K₀ := hK₀_fin; have : IsGalois K K₀ := h0.isGalois_K'
  let b : K₀ := IsGalois.normalBasis K K₀ 1
  have hb : LinearIndependent K (fun ρ : K₀ ≃ₐ[K] K₀ ↦ ρ b) := by
    convert (IsGalois.normalBasis K K₀).linearIndependent using 1
    funext ρ; exact (IsGalois.normalBasis_apply (K := K) (L := K₀) ρ).symm
  let := absoluteValuativeRel K
  obtain ⟨d, hd0, hdb⟩ := exists_nonzero_mul_mem_integer (K := K) (b : AlgebraicClosure K)
  let b' : K₀ := d • b
  have hb' : LinearIndependent K (fun ρ : K₀ ≃ₐ[K] K₀ ↦ ρ b') := by
    rw [linearIndependent_iff'] at hb ⊢; intro s g hg i hi
    have hg' : ∑ ρ ∈ s, (g ρ * d) • ρ b = 0 := by
      rw [← hg]; exact Finset.sum_congr rfl fun ρ _ ↦ by rw [map_smul, smul_smul]
    exact mul_right_cancel₀ hd0 ((hb s (fun ρ ↦ g ρ * d) hg' i hi).trans (zero_mul d).symm)
  have hb'_int : (b' : AlgebraicClosure K) ∈ 𝒪[AlgebraicClosure K] := by
    rw [show (b' : AlgebraicClosure K) = d • (b : AlgebraicClosure K) from rfl, Algebra.smul_def]
    exact hdb
  have hsub : ∀ z ∈ Subring.closure
      (Set.range (fun ρ : K₀ ≃ₐ[K] K₀ ↦ (ρ b' : AlgebraicClosure K))),
      z ∈ 𝒪[AlgebraicClosure K] := fun z hz ↦ by
    induction hz using Subring.closure_induction with
    | mem _ h => obtain ⟨ρ, rfl⟩ := h; exact mem_integer_algEquiv_of_isHenselian ρ hb'_int
    | zero => exact zero_mem 𝒪[AlgebraicClosure K]
    | one => exact one_mem 𝒪[AlgebraicClosure K]
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | neg _ _ hx => exact neg_mem hx
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  obtain ⟨A, ϑ, c, hA, hadj, haeval, hmin, hcoeff⟩ := FieldTheory.lemma12_30_31 h0 hL.2 b' hb'
  exact ⟨A, ϑ, c, hA, fun i ↦ mem_integer_of_algebraMap_mem (hsub _ (hcoeff i)),
    hadj, haeval, hmin⟩

end Theorem1324Part2

end ValuativeRel
