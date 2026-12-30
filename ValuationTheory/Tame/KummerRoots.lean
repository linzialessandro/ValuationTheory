/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerOneUnit

/-!
# `p`-th roots of 1-units in henselian fields of mixed characteristic (Kuhlmann, §9.11)

Let `(K, v)` be a henselian field of characteristic `0` and residue characteristic `p`. In
Mathlib's multiplicative convention (additive `v(x) > γ` becomes `valuation K x < γ`):
* `ValuativeRel.kummerTransformedPoly`: the polynomial `f(Y) = Y ^ p + g(Y) - Y - b / c ^ p` of
  (9.14)–(9.15), obtained from `X ^ p - (1 + b)` (9.12) by `X = cY + 1` (9.13), for `c ∈ K` with
  `c ^ (p - 1) = -p`; its reduction is the Artin–Schreier polynomial `Y ^ p - Y - b̄ / c̄ ^ p`.
* `ValuativeRel.mem_bot_iff_forall_pow_eq_one` (Lemma 9.35): for `C ∈ K̃` with
  `C ^ (p - 1) = -p`, `C ∈ K` iff `K` contains all `p`-th roots of unity; moreover
  `[K(C) : K] ≤ p - 1` and `K(C) / K` is tame.
* `ValuativeRel.exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast`,
  `ValuativeRel.exists_pow_eq_one_add` (Lemma 9.36): additive `v(b) > p v(p) / (p - 1)` implies
  `1 + b ∈ (K×) ^ p`.
* `ValuativeRel.exists_one_add_eq_mul_pow_of_valuation_lt`,
  `ValuativeRel.exists_one_add_eq_mul_pow_of_isPow`,
  `ValuativeRel.exists_one_add_pow_add_mul_eq_pow`,
  `ValuativeRel.exists_one_add_sub_mul_eq_mul_pow` (Corollary 9.37 a)–d)).

The proofs avoid `ℚʰ`: all roots are produced by Hensel's lemma over `𝒪[K]` and counted in `K̃`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.11 (Lemmas 9.35–9.36,
  Corollary 9.37).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section KummerRoots

variable {p : ℕ} [hp : Fact p.Prime]

/-- The binomial expansion of `(x + 1) ^ p` split as in (9.14)–(9.15) (Kuhlmann, §9.11). -/
theorem add_one_pow_eq_kummer {R : Type*} [CommRing R] (x : R) :
    (x + 1) ^ p = x ^ p + p * x + ∑ i ∈ Finset.Ioo 1 p, (p.choose i : R) * x ^ i + 1 := by
  have h := add_pow_sub_pow_sub_pow (p := p) x 1
  have hI : Finset.Ioo 0 p = insert 1 (Finset.Ioo 1 p) := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_insert]; have := hp.out.one_lt; omega
  rw [hI, Finset.sum_insert (by simp)] at h
  simp only [one_pow, mul_one, Nat.choose_one_right, pow_one] at h
  linear_combination h

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem valuation_natCast_prime_pos [CharZero K] : 0 < valuation K (p : K) :=
  zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))

omit hp in

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem valuation_natCast_prime_lt_one [CharP 𝓀[K] p] : valuation K (p : K) < 1 := by
  have hpO : (p : K) ∈ 𝒪[K] := by simp
  have hres : IsLocalRing.residue 𝒪[K] ⟨(p : K), hpO⟩ = 0 := by
    rw [show (⟨(p : K), hpO⟩ : 𝒪[K]) = (p : 𝒪[K]) from Subtype.ext (by simp),
      map_natCast, CharP.cast_eq_zero]
  exact (mem_maximalIdeal_iff_valuation_lt_one ⟨(p : K), hpO⟩).mp
    ((IsLocalRing.residue_eq_zero_iff _).mp hres)

/-- Basic facts on `c` with `c ^ (p - 1) = -p` (Kuhlmann, §9.11: `C ^ p = -pC`, additive
`vC = vp / (p - 1) > 0`). -/
theorem kummer_root_facts [CharZero K] [CharP 𝓀[K] p] {c : K} (hc : c ^ (p - 1) = -(p : K)) :
    c ≠ 0 ∧ valuation K c ^ (p - 1) = valuation K (p : K) ∧ valuation K c < 1 ∧
      c ^ p = -(p : K) * c := by
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc0 : c ≠ 0 := fun h ↦ hp0 (by
    rw [h, zero_pow (by have := hp.out.two_le; omega)] at hc; exact neg_eq_zero.mp hc.symm)
  have hv : valuation K c ^ (p - 1) = valuation K (p : K) := by
    rw [← map_pow, hc, Valuation.map_neg]
  refine ⟨hc0, hv, ?_, by rw [← hc, ← pow_succ, Nat.sub_add_cancel hp.out.one_le]⟩
  by_contra h; push Not at h
  exact (one_le_pow₀ h).not_gt (hv ▸ valuation_natCast_prime_lt_one)

omit hp in

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem valuation_lt_one_of_pow_lt_one' {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x : G} {n : ℕ} (h : x ^ n < 1) : x < 1 :=
  not_le.mp fun hge ↦ not_lt_of_ge (one_le_pow₀ hge) h

/-- The terms `binom(p, i) z ^ i / d` with `v(d) = v(p) v(z)` and `1 < i < p` have value `< 1`
(Kuhlmann, §9.11, the coefficients of `g` in (9.15)). -/
theorem valuation_choose_mul_pow_div_lt_one [CharZero K] {z d : K} (hz0 : z ≠ 0)
    (hz : valuation K z < 1) (hd : valuation K d = valuation K (p : K) * valuation K z)
    {i : ℕ} (hi1 : 1 < i) (hip : i < p) :
    valuation K ((p.choose i : K) * z ^ i / d) < 1 := by
  have hpos : 0 < valuation K (p : K) * valuation K z :=
    mul_pos valuation_natCast_prime_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz0))
  rw [map_div₀, map_mul, map_pow, hd, div_lt_one₀ hpos]
  calc valuation K (p.choose i : K) * valuation K z ^ i
      ≤ valuation K (p : K) * valuation K z ^ i :=
        mul_le_mul_of_nonneg_right (valuation_choose_mul_le (by omega) hip) zero_le
    _ = valuation K (p : K) * valuation K z * valuation K z ^ (i - 1) := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
    _ < valuation K (p : K) * valuation K z * 1 :=
        mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le hz (by omega)) hpos
    _ = _ := mul_one _

/-! ### The polynomial transformation (9.12)–(9.15) -/

/-- The coefficient `binom(p, i) c ^ (i - p)` of `g` in (9.15) (Kuhlmann, §9.11). -/
noncomputable def kummerCoeff (p : ℕ) {F : Type*} [Field F] (c : F) (i : ℕ) : F :=
  (p.choose i : F) * c ^ i / c ^ p

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem valuation_kummerCoeff_lt_one [CharZero K] [CharP 𝓀[K] p] {c : K}
    (hc : c ^ (p - 1) = -(p : K)) {i : ℕ} (hi1 : 1 < i) (hip : i < p) :
    valuation K (kummerCoeff p c i) < 1 := by
  obtain ⟨hc0, -, hc1, hcp⟩ := kummer_root_facts hc
  exact valuation_choose_mul_pow_div_lt_one hc0 hc1
    (by rw [hcp, map_mul, Valuation.map_neg]) hi1 hip

/-- The polynomial `g(Y) = ∑_{i=2}^{p-1} binom(p, i) c ^ (i - p) Y ^ i ∈ 𝒪[K][Y]` of (9.15)
(Kuhlmann, §9.11). -/
noncomputable def kummerG [CharZero K] [CharP 𝓀[K] p] {c : K} (hc : c ^ (p - 1) = -(p : K)) :
    𝒪[K][X] :=
  ∑ i ∈ (Finset.Ioo 1 p).attach, Polynomial.C ⟨kummerCoeff p c i,
    (valuation_kummerCoeff_lt_one hc (Finset.mem_Ioo.mp i.2).1 (Finset.mem_Ioo.mp i.2).2).le⟩ *
      X ^ (i : ℕ)

/-- **Kuhlmann, §9.11, (9.15)**: the coefficients of `g` have value `< 1` (additive `> 0`). -/
theorem kummerG_coeff_mem [CharZero K] [CharP 𝓀[K] p] {c : K} (hc : c ^ (p - 1) = -(p : K))
    (n : ℕ) : (kummerG hc).coeff n ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
  rw [kummerG, ← Polynomial.lcoeff_apply, map_sum]
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  rw [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  split_ifs
  · exact (mem_maximalIdeal_iff_valuation_lt_one _).mpr
      (valuation_kummerCoeff_lt_one hc (Finset.mem_Ioo.mp i.2).1 (Finset.mem_Ioo.mp i.2).2)
  · exact zero_mem _

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem kummerG_map [CharZero K] [CharP 𝓀[K] p] {c : K} (hc : c ^ (p - 1) = -(p : K)) :
    (kummerG hc).map (IsLocalRing.residue 𝒪[K]) = 0 := by
  ext n
  rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff]
  exact kummerG_coeff_mem hc n

omit hp in

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem div_mem_integer_of_valuation_le {b d : K} (hb : valuation K b ≤ valuation K d) :
    b / d ∈ 𝒪[K] := by
  rw [mem_integer_iff_valuation_le_one, map_div₀]
  exact div_le_one_of_le₀ hb zero_le

/-- **Kuhlmann, §9.11, (9.14)**: `f(Y) = Y ^ p + g(Y) - Y - b / c ^ p ∈ 𝒪[K][Y]`, for `c` with
`c ^ (p - 1) = -p` and `v(b) ≤ v(c ^ p)`. -/
noncomputable def kummerTransformedPoly [CharZero K] [CharP 𝓀[K] p] {c b : K}
    (hc : c ^ (p - 1) = -(p : K)) (hb : valuation K b ≤ valuation K (c ^ p)) : 𝒪[K][X] :=
  X ^ p + (kummerG hc - X - Polynomial.C ⟨b / c ^ p, div_mem_integer_of_valuation_le hb⟩)

section TransformedPoly

variable [CharZero K] [CharP 𝓀[K] p] {c b : K} (hc : c ^ (p - 1) = -(p : K))
  (hb : valuation K b ≤ valuation K (c ^ p))

/-- Helper for Kuhlmann Lemma 9.35. -/
theorem kummerTransformedPoly_monic : (kummerTransformedPoly hc hb).Monic := by
  rw [kummerTransformedPoly]
  refine (monic_X_pow p).add_of_left ?_
  set b₀ : 𝒪[K] := ⟨b / c ^ p, div_mem_integer_of_valuation_le hb⟩
  have hle : (kummerG hc - X - Polynomial.C b₀).natDegree ≤ p - 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_))
      (by rw [natDegree_C]; exact Nat.zero_le _))
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := (Finset.mem_Ioo.mp i.2).2; omega
    · exact natDegree_X_le.trans (by have := hp.out.two_le; omega)
  rw [degree_X_pow]
  exact (degree_le_of_natDegree_le hle).trans_lt (Nat.cast_lt.mpr (Nat.sub_lt hp.out.pos one_pos))

/-- **Kuhlmann, §9.11, (9.14)**: the reduction of `f` is the Artin–Schreier polynomial
`Y ^ p - Y - (b / c ^ p)‾`. -/
theorem kummerTransformedPoly_map :
    (kummerTransformedPoly hc hb).map (IsLocalRing.residue 𝒪[K]) =
      X ^ p - X - Polynomial.C (IsLocalRing.residue 𝒪[K]
        ⟨b / c ^ p, div_mem_integer_of_valuation_le hb⟩) := by
  simp only [kummerTransformedPoly, Polynomial.map_add, Polynomial.map_sub, kummerG_map,
    Polynomial.map_pow, map_X, map_C]
  ring

/-- **Kuhlmann, §9.11, (9.13)–(9.14)**: `c ^ p f(y) = (cy + 1) ^ p - (1 + b)`. -/
theorem kummerTransformedPoly_aeval (y : K) :
    c ^ p * aeval y (kummerTransformedPoly hc hb) = (c * y + 1) ^ p - (1 + b) := by
  obtain ⟨hc0, -, -, hcp⟩ := kummer_root_facts hc
  have hS : c ^ p * ∑ i ∈ Finset.Ioo 1 p, kummerCoeff p c i * y ^ i =
      ∑ i ∈ Finset.Ioo 1 p, (p.choose i : K) * (c * y) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [kummerCoeff]; field_simp; ring
  have hb' : c ^ p * (b / c ^ p) = b := mul_div_cancel₀ _ (pow_ne_zero _ hc0)
  have hsum : aeval y (kummerG hc) = ∑ i ∈ Finset.Ioo 1 p, kummerCoeff p c i * y ^ i := by
    simp only [kummerG, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    exact Finset.sum_attach (Finset.Ioo 1 p) (fun i ↦ kummerCoeff p c i * y ^ i)
  simp only [kummerTransformedPoly, map_add, map_sub, map_pow, aeval_X, aeval_C, hsum]
  rw [add_one_pow_eq_kummer, ← hS]
  change c ^ p * (y ^ p + (_ - y - b / c ^ p)) = _
  linear_combination (-y) * hcp - hb'

/-- **Kuhlmann, §9.11, (9.13)**: roots of `f` give `p`-th roots `cy + 1` of `1 + b`. -/
theorem pow_eq_of_isRoot_kummerTransformedPoly {a : 𝒪[K]}
    (ha : (kummerTransformedPoly hc hb).IsRoot a) : (c * a + 1) ^ p = 1 + b := by
  have h := kummerTransformedPoly_aeval hc hb (a : K)
  rw [show (a : K) = algebraMap 𝒪[K] K a from rfl, aeval_algebraMap_apply, aeval_def,
    Algebra.algebraMap_self, eval₂_id, ha.eq_zero, map_zero, mul_zero] at h
  exact sub_eq_zero.mp h.symm

omit [CharZero K] [CharP 𝓀[K] p] hp in
private theorem exists_isRoot_of_residue_root [IsHenselian K] {f : 𝒪[K][X]} (hf : f.Monic)
    (r : 𝓀[K]) (hr : (f.map (IsLocalRing.residue 𝒪[K])).eval r = 0)
    (hd : (f.map (IsLocalRing.residue 𝒪[K])).derivative.eval r ≠ 0) :
    ∃ a : 𝒪[K], f.IsRoot a ∧ IsLocalRing.residue 𝒪[K] a = r := by
  have : HenselianLocalRing 𝒪[K] := IsHenselian.henselianLocalRing
  obtain ⟨a₀, rfl⟩ := IsLocalRing.residue_surjective r
  have ha₀ : f.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← eval_map_apply]; exact hr
  have hderiv : IsUnit (f.derivative.eval a₀) := by
    by_contra hnu
    have h0 : IsLocalRing.residue 𝒪[K] (f.derivative.eval a₀) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
    rw [← eval_map_apply, ← derivative_map] at h0
    exact hd h0
  obtain ⟨a, ha_root, ha_sub⟩ := HenselianLocalRing.is_henselian f hf a₀ ha₀ hderiv
  refine ⟨a, ha_root, sub_eq_zero.mp ?_⟩
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff]; exact ha_sub

/-- **Kuhlmann, §9.11, (9.14)**: Hensel lifting of simple roots of `Y ^ p - Y - (b / c ^ p)‾` to
roots of `kummerTransformedPoly hc hb` in `𝒪[K]`. -/
theorem exists_isRoot_kummerTransformedPoly_of_residue_root [IsHenselian K] (r : 𝓀[K])
    (hr : r ^ p - r = IsLocalRing.residue 𝒪[K] ⟨b / c ^ p, div_mem_integer_of_valuation_le hb⟩) :
    ∃ a : 𝒪[K], (kummerTransformedPoly hc hb).IsRoot a ∧ IsLocalRing.residue 𝒪[K] a = r := by
  refine exists_isRoot_of_residue_root (kummerTransformedPoly_monic hc hb) r ?_ ?_
  · rw [kummerTransformedPoly_map]; simp [hr]
  · rw [kummerTransformedPoly_map]
    change (derivative (artinSchreierPoly p _)).eval r ≠ 0
    rw [artinSchreierPoly_derivative]; simp

end TransformedPoly

/-! ### Lemma 9.35 and degree/tameness of `K(C) / K` -/

private theorem isSeparable_of_coprime_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    [CharP F p] [FiniteDimensional F E] (hcop : Nat.Coprime (Module.finrank F E) p) :
    Algebra.IsSeparable F E := ⟨fun x ↦ by
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hpos : 0 < (minpoly F x).natDegree := minpoly.natDegree_pos hint
  have hcop' : Nat.Coprime (minpoly F x).natDegree p := hcop.coprime_dvd_left
    ⟨Module.finrank F⟮x⟯ E, by
      rw [← IntermediateField.adjoin.finrank hint]
      exact (Module.finrank_mul_finrank F F⟮x⟯ E).symm⟩
  have hd0 : (minpoly F x).derivative ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun q : F[X] ↦ q.coeff ((minpoly F x).natDegree - 1)) h0
    rw [coeff_zero, coeff_derivative, Nat.sub_add_cancel hpos, coeff_natDegree,
      (minpoly.monic hint).leadingCoeff, one_mul, ← Nat.cast_add_one,
      Nat.sub_add_cancel hpos] at hcoeff
    exact (hp.out.coprime_iff_not_dvd.mp hcop'.symm) ((CharP.cast_eq_zero_iff F p _).mp hcoeff)
  exact (minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hdvd' ↦
    not_lt_of_ge (natDegree_le_of_dvd hdvd' hd0) (natDegree_derivative_lt hpos.ne')⟩

/-- Any finite extension `L / K` of a henselian valued field of residue characteristic `p` whose
degree is coprime to `p` is tame (Kuhlmann, §13.1, Theorem 11.16 / Corollary 11.18). -/
theorem isTame_of_coprime_finrank [IsHenselian K] [CharP 𝓀[K] p] (L : IntermediateField K K̃)
    [FiniteDimensional K L] (hcop : Nat.Coprime (Module.finrank K L) p) : IsTame K L := by
  have hexp : ringExpChar 𝓀[K] = p := by
    rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left hp.out.one_le]
  intro E hEL hfinE
  let : Algebra E L := RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hcopE : Nat.Coprime (Module.finrank K E) p :=
    hcop.coprime_dvd_left ⟨Module.finrank E L, (Module.finrank_mul_finrank K E L).symm⟩
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E K̃)
  have : ValuativeExtension K E := ValuativeExtension.valuativeExtension_of_intermediateField E
  obtain ⟨n, hn⟩ := ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := E)
  rw [hexp] at hn
  have hn0 : n = 0 := by
    by_contra hne
    refine (hp.out.coprime_iff_not_dvd.mp hcopE.symm) ⟨p ^ (n - 1) *
      ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E, ?_⟩
    rw [hn, mul_assoc, mul_assoc, ← mul_assoc p (p ^ (n - 1)), ← pow_succ',
      Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
  rw [hn0, pow_zero, one_mul] at hn
  have : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions
  have : Module.Finite 𝓀[K] 𝓀[E] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := E))
  exact ⟨by simpa [RamificationIdxCoprime, hexp] using hcopE.coprime_dvd_left ⟨_, hn⟩,
    by simpa [ResidueFieldSeparable] using isSeparable_of_coprime_finrank (p := p)
        (hcopE.coprime_dvd_left ⟨_, by rw [hn, mul_comm]; rfl⟩),
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E).mpr hn.symm⟩

omit [ValuativeRel K] in
/-- For `C ∈ K̃` with `C ^ (p - 1) = -p`, `[K(C) : K] ≤ p - 1 < p` (Kuhlmann, §9.11). -/
theorem finrank_adjoin_le_of_pow_sub_one_eq_neg_natCast {C : K̃} (hC : C ^ (p - 1) = -(p : K̃)) :
    FiniteDimensional K K⟮C⟯ ∧ Module.finrank K K⟮C⟯ ≤ p - 1 := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have haeval : aeval C (X ^ (p - 1) - Polynomial.C (-(p : K))) = 0 := by simp [hC]
  have hmonic := Polynomial.monic_X_pow_sub_C (-(p : K)) hp1
  have hint : IsIntegral K C := ⟨_, hmonic, haeval⟩
  exact ⟨IntermediateField.adjoin.finiteDimensional hint, (IntermediateField.adjoin.finrank hint) ▸
    (natDegree_le_of_dvd (minpoly.dvd K C haeval) hmonic.ne_zero).trans_eq
      (natDegree_X_pow_sub_C _)⟩

/-- For `C ∈ K̃` with `C ^ (p - 1) = -p`, `K(C) / K` is tame (Kuhlmann, §9.11 / §13.5). -/
theorem isTame_adjoin_of_pow_sub_one_eq_neg_natCast [IsHenselian K] [CharP 𝓀[K] p] {C : K̃}
    (hC : C ^ (p - 1) = -(p : K̃)) : IsTame K K⟮C⟯ := by
  obtain ⟨_, hle⟩ := finrank_adjoin_le_of_pow_sub_one_eq_neg_natCast hC
  have hlt : Module.finrank K K⟮C⟯ < p := lt_of_le_of_lt hle (Nat.sub_lt hp.out.pos one_pos)
  exact isTame_of_coprime_finrank K⟮C⟯
    ((hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Module.finrank_pos hlt)).symm)

omit hp in
private theorem mem_of_pow_eq_one_of_card {L : Type*} [Field L] {n : ℕ} (hn : n ≠ 0)
    {S : Finset L} (hcard : S.card = n) (hS : ∀ x ∈ S, x ^ n = 1) {z : L} (hz : z ^ n = 1) :
    z ∈ S := by
  classical
  by_contra hnot
  have hne0 := (Polynomial.monic_X_pow_sub_C (1 : L) hn).ne_zero
  have hsub : insert z S ⊆ (X ^ n - Polynomial.C (1 : L)).roots.toFinset := fun x hx ↦ by
    rw [Multiset.mem_toFinset, mem_roots hne0, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact sub_eq_zero.mpr hz
    · exact sub_eq_zero.mpr (hS x hxS)
  have hle := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [Finset.card_insert_of_notMem hnot, hcard, natDegree_X_pow_sub_C] at hle; omega

private theorem roots_of_unity_of_pow_sub_one_eq_neg_natCast [IsHenselian K] [CharZero K]
    [CharP 𝓀[K] p] {c : K} (hc : c ^ (p - 1) = -(p : K)) :
    ∃ a : ZMod p → 𝒪[K], a 0 = 0 ∧
      (∀ i, IsLocalRing.residue 𝒪[K] (a i) = ZMod.castHom (dvd_refl p) 𝓀[K] i) ∧
      ∀ {L : Type*} [Field L] [Algebra K L] (ζ : L), ζ ^ p = 1 →
        ∃ i : ZMod p, ζ = algebraMap K L (c * (a i : K) + 1) := by
  classical
  have hb0 : valuation K (0 : K) ≤ valuation K (c ^ p) := by simp
  have hlift : ∀ i : ZMod p, ∃ a : 𝒪[K], (i = 0 → a = 0) ∧ (c * (a : K) + 1) ^ p = 1 ∧
      IsLocalRing.residue 𝒪[K] a = ZMod.castHom (dvd_refl p) 𝓀[K] i := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; exact ⟨0, fun _ ↦ rfl, by simp, by simp⟩
    · obtain ⟨a, ha_root, ha_res⟩ := exists_isRoot_kummerTransformedPoly_of_residue_root hc hb0
        (ZMod.castHom (dvd_refl p) 𝓀[K] i)
        (by rw [show (⟨0 / c ^ p, div_mem_integer_of_valuation_le hb0⟩ : 𝒪[K]) = 0 from
              Subtype.ext (zero_div _), map_zero, ← map_pow, ← map_sub, ZMod.pow_card,
              sub_self, map_zero])
      exact ⟨a, fun h ↦ (hi h).elim,
        (pow_eq_of_isRoot_kummerTransformedPoly hc hb0 ha_root).trans (add_zero 1), ha_res⟩
  choose a ha0 ha_pow ha_res using hlift
  refine ⟨a, ha0 0 rfl, ha_res, fun {L} _ _ ζ hζ ↦ ?_⟩
  let ζL : ZMod p → L := fun i ↦ algebraMap K L (c * (a i : K) + 1)
  have hinj : Function.Injective ζL := fun i j hij ↦
    (ZMod.castHom (dvd_refl p) 𝓀[K]).injective (by
      rw [← ha_res i, ← ha_res j, Subtype.ext (mul_left_cancel₀ (kummer_root_facts hc).1
        (add_right_cancel ((algebraMap K L).injective hij)))])
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (mem_of_pow_eq_one_of_card hp.out.ne_zero
    (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card])
    (fun x hx ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; rw [← map_pow, ha_pow i, map_one])
    hζ)
  exact ⟨i, rfl⟩

omit [ValuativeRel K] in
private theorem exists_ne_one_pow_eq_one [CharZero K]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) :
    ∃ η : K, η ≠ 1 ∧ η ^ p = 1 := by
  have : CharZero K̃ :=
    ⟨fun a b h ↦ Nat.cast_injective ((algebraMap K K̃).injective (by simpa using h))⟩
  let q : K̃[X] := ∑ j ∈ Finset.range p, X ^ j
  have hmul : (X - 1) * q = X ^ p - 1 := by rw [mul_comm]; exact geom_sum_mul X p
  have hq1 : q.eval 1 = (p : K̃) := by simp [q]
  have hdeg : q.degree ≠ 0 := fun hd0 ↦ by
    have h0 := congrArg (eval 0) hmul
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_pow, zero_pow hp.out.ne_zero,
      zero_sub, neg_one_mul, neg_inj] at h0
    rw [eq_C_of_degree_eq_zero hd0, eval_C] at h0 hq1
    exact (Nat.cast_ne_one.mpr hp.out.ne_one) (hq1.symm.trans h0)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root q hdeg
  have hζ1 : ζ ≠ 1 := fun h ↦ Nat.cast_ne_zero.mpr hp.out.ne_zero (by rw [← hq1, ← h]; exact hζ)
  have hζp : ζ ^ p = 1 := sub_eq_zero.mp (by
    have := congrArg (eval ζ) hmul; simpa [eval_mul, hζ.eq_zero] using this.symm)
  obtain ⟨η, hη⟩ := IntermediateField.mem_bot.mp (hroots ζ hζp)
  exact ⟨η, fun h ↦ hζ1 (by rw [← hη, h, map_one]),
    (algebraMap K K̃).injective (by rw [map_pow, hη, hζp, map_one])⟩

private theorem exists_pow_sub_one_eq_of_residue [IsHenselian K] [CharP 𝓀[K] p] (a₀ : 𝒪[K])
    (r : 𝓀[K]) (hr0 : r ≠ 0) (hr : r ^ (p - 1) = IsLocalRing.residue 𝒪[K] a₀) :
    ∃ u : 𝒪[K], (u : K) ^ (p - 1) = a₀.1 ∧ IsLocalRing.residue 𝒪[K] u = r := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hp1_res : ((p - 1 : ℕ) : 𝓀[K]) ≠ 0 := fun h0 ↦
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hp1) (Nat.sub_lt hp.out.pos one_pos)
      ((CharP.cast_eq_zero_iff 𝓀[K] p _).mp h0)
  obtain ⟨u, hu_root, hu_res⟩ := exists_isRoot_of_residue_root
    (f := X ^ (p - 1) - Polynomial.C a₀) (Polynomial.monic_X_pow_sub_C _ hp1) r
    (by simp [Polynomial.map_sub, hr])
    (by simp [Polynomial.map_sub, derivative_sub, derivative_X_pow, hp1_res, hr0])
  exact ⟨u, Subtype.ext_iff.mp (sub_eq_zero.mp (by simpa [IsRoot.def] using hu_root)), hu_res⟩

/-- **Kuhlmann, §9.11, Lemma 9.35**: for a henselian valued field `(K, v)` of mixed characteristic
`(0, p)` and `C ∈ K̃` with `C ^ (p - 1) = -p`, `K` contains `C` if and only if `K` contains all
`p`-th roots of unity. -/
theorem mem_bot_iff_forall_pow_eq_one [IsHenselian K] [CharZero K] [CharP 𝓀[K] p] {C : K̃}
    (hC : C ^ (p - 1) = -(p : K̃)) :
    C ∈ (⊥ : IntermediateField K K̃) ↔
      ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃) := by
  classical
  constructor
  · intro hC_mem ζ hζ
    obtain ⟨c, hc_eq⟩ := IntermediateField.mem_bot.mp hC_mem
    have hc : c ^ (p - 1) = -(p : K) := (algebraMap K K̃).injective (by simp [hc_eq, hC])
    obtain ⟨a, -, -, hall⟩ := roots_of_unity_of_pow_sub_one_eq_neg_natCast hc
    obtain ⟨i, rfl⟩ := hall ζ hζ
    exact IntermediateField.algebraMap_mem ⊥ _
  · intro hroots
    have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
    obtain ⟨η, hη1, hηp⟩ := exists_ne_one_pow_eq_one hroots
    let := absoluteValuativeRel K
    have : ValuativeExtension K K̃ := absoluteValuativeExtension K
    have : IsHenselian K̃ := IsHenselian.of_algebraic (K := K) (L := K̃)
    have : CharZero K̃ :=
      ⟨fun a b h ↦ Nat.cast_injective ((algebraMap K K̃).injective (by simpa using h))⟩
    have : CharP 𝓀[K̃] p := charP_of_injective_algebraMap
      (IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K̃])).injective p
    obtain ⟨a, ha0, ha_res, hall⟩ := roots_of_unity_of_pow_sub_one_eq_neg_natCast hC
    obtain ⟨i, hi_eq⟩ := hall (L := K̃) (algebraMap K K̃ η) (by rw [← map_pow, hηp, map_one])
    change algebraMap K K̃ η = C * (a i : K̃) + 1 at hi_eq
    have hi0 : i ≠ 0 := fun h0 ↦ hη1 ((algebraMap K K̃).injective (by
      rw [hi_eq, h0, ha0, ZeroMemClass.coe_zero, mul_zero, zero_add, map_one]))
    have hi_pow : i ^ (p - 1) = 1 := mul_right_cancel₀ hi0 (by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le, ZMod.pow_card])
    have hy_eq : (a i : K̃) = algebraMap K K̃ (η - 1) / C := by
      rw [eq_div_iff (kummer_root_facts hC).1, map_sub, map_one, hi_eq, add_sub_cancel_right,
        mul_comm]
    let w : K := (η - 1) ^ (p - 1) / -(p : K)
    have hw_eq : algebraMap K K̃ w = (a i : K̃) ^ (p - 1) := by
      simp only [hy_eq, w, div_pow, hC, map_div₀, map_pow, map_neg, map_natCast]
    have hw_mem : w ∈ 𝒪[K] := by
      change valuation K w ≤ 1
      rw [← map_one (valuation K), ← (valuation K).vle_iff_le,
        ← ValuativeExtension.vle_iff_vle (A := K) (B := K̃), map_one, hw_eq,
        (valuation K̃).vle_iff_le, map_one, map_pow]
      exact pow_le_one₀ zero_le (a i).2
    obtain ⟨u, hu_pow, -⟩ := exists_pow_sub_one_eq_of_residue ⟨w, hw_mem⟩ 1 one_ne_zero (by
      rw [one_pow]
      exact ((IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K̃])).injective (by
        rw [map_one, IsLocalRing.ResidueField.map_residue,
          show algebraMap 𝒪[K] 𝒪[K̃] ⟨w, hw_mem⟩ = a i ^ (p - 1) from Subtype.ext hw_eq,
          map_pow, ha_res i, ← map_pow, hi_pow, map_one])).symm)
    let c₀ : K := (η - 1) / (u : K)
    have hc₀ : c₀ ^ (p - 1) = -(p : K) := by
      have hp0 : -(p : K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hη_pow : (η - 1) ^ (p - 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hη1)
      rw [div_pow, hu_pow]; dsimp only [w]; field_simp
    let ξ : K̃ := C / algebraMap K K̃ c₀
    have hξ : ξ ^ (p - 1) = 1 := by
      rw [div_pow, hC, ← map_pow, hc₀, map_neg, map_natCast,
        div_self (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))]
    let U : Finset (ZMod p) := Finset.univ.erase 0
    have hliftU : ∀ j : U, ∃ z : 𝒪[K], (z : K) ^ (p - 1) = 1 ∧
        IsLocalRing.residue 𝒪[K] z = ZMod.castHom (dvd_refl p) 𝓀[K] j.1 := fun j ↦ by
      have hj0 : j.1 ≠ 0 := Finset.ne_of_mem_erase j.2
      exact exists_pow_sub_one_eq_of_residue 1 (ZMod.castHom (dvd_refl p) 𝓀[K] j.1)
        ((_root_.map_ne_zero (ZMod.castHom (dvd_refl p) 𝓀[K])).mpr hj0)
        (by
          have hj1 : j.1 ^ (p - 1) = 1 := mul_right_cancel₀ hj0 (by
            rw [one_mul, ← pow_succ, Nat.sub_add_cancel hp.out.one_le, ZMod.pow_card])
          rw [← map_pow, hj1, map_one, map_one])
    choose z hz_pow hz_res using hliftU
    let ξL : U → K̃ := fun j ↦ algebraMap K K̃ (z j : K)
    have hξ_inj : Function.Injective ξL := fun j₁ j₂ hij ↦ Subtype.ext
      ((ZMod.castHom (dvd_refl p) 𝓀[K]).injective (by
        rw [← hz_res j₁, ← hz_res j₂, Subtype.ext ((algebraMap K K̃).injective hij)]))
    obtain ⟨j, -, hξ_eq⟩ := Finset.mem_image.mp (mem_of_pow_eq_one_of_card hp1
      (by rw [Finset.card_image_of_injective _ hξ_inj, Finset.card_univ, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card])
      (fun x hx ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; rw [← map_pow, hz_pow j, map_one]) hξ)
    rw [show C = algebraMap K K̃ ((z j : K) * c₀) by
      rw [map_mul, show algebraMap K K̃ (z j : K) = ξ from hξ_eq,
        div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K K̃)).mpr (kummer_root_facts hc₀).1)]]
    exact IntermediateField.algebraMap_mem ⊥ _

end KummerRoots

end ValuativeRel
