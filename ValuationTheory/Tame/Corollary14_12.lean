/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_11Laurent
public import ValuationTheory.Tame.ArtinSchreierImmediate
public import ValuationTheory.Henselian.Complete

/-!
# Immediate Artin–Schreier extension of `𝔽_p((t))^{1/p^∞}` (Kuhlmann, §14.2, Corollary 14.12)

Formalization of **Kuhlmann, *Valuation Theory*, §14.2, Corollary 14.12** (building on §11.5,
Example 11.47, and §14.2, Corollary 14.11):

* `isHenselian_laurentSeries`, `laurentSeriesPerfectHull`, `laurentSeriesPerfectHullValuativeRel`,
  `isHenselian_laurentSeriesPerfectHull`: `(k((t)), v_t)` and `𝔽_p((t))^{1/p^∞}` are henselian.
* `one_lt_valuation_sub_of_artinSchreier_inv_X`,
  `not_mem_perfectClosure_laurentSeries_of_artinSchreier_inv_X`: for `a^p - a = 1/t`,
  `1 < v(a - b)` for all `b ∈ 𝔽_p((t))^{1/p^∞}`, so `a ∉ 𝔽_p((t))^{1/p^∞}`.
* `isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier`,
  `distance_laurentSeriesPerfectHull_artinSchreier`, `corollary14_12`: `𝔽_p((t))^{1/p^∞}(a)` is
  immediate and purely wild with `distance a = LowerSet.Iic 1`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.5 (Ex. 11.47), §14.2 (Cor. 14.11–12).
-/

@[expose] public section

open scoped IntermediateField ValuativeRel WithZero LaurentSeries

namespace ValuativeRel

/-! ### Henselianity of `(k((t)), v_t)` and valued structure on `𝔽_p((t))^{1/p^∞}` -/

/-- `(k((t)), v_t)` is henselian (Kuhlmann, §14.2, Corollary 14.12). -/
theorem isHenselian_laurentSeries (k : Type*) [Field k] :
    letI := laurentSeriesValuativeRel k
    IsHenselian (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k; have := isValuativeTopology_laurentSeries k
  have := isDiscrete_laurentSeries k; have := isRankLeOne_laurentSeries k
  exact IsHenselian.of_completeSpace_of_isDiscrete (LaurentSeries k)

/-- The perfect hull `𝔽_p((t))^{1/p^∞}` inside `AlgebraicClosure (𝔽_p((t)))` (Ex. 11.47). -/
noncomputable abbrev laurentSeriesPerfectHull (p : ℕ) [Fact p.Prime] :
    IntermediateField (LaurentSeries (ZMod p))
      (AlgebraicClosure (LaurentSeries (ZMod p))) :=
  perfectClosure (LaurentSeries (ZMod p)) (AlgebraicClosure (LaurentSeries (ZMod p)))

/-- Unique extension of `v_t` to `𝔽_p((t))^{1/p^∞}` (Kuhlmann, §14.2, Corollary 14.12). -/
@[instance_reducible]
noncomputable def laurentSeriesPerfectHullValuativeRel (p : ℕ) [Fact p.Prime] :
    ValuativeRel (laurentSeriesPerfectHull p) :=
  letI := laurentSeriesValuativeRel (ZMod p)
  haveI := isHenselian_laurentSeries (ZMod p)
  letI := absoluteValuativeRel (LaurentSeries (ZMod p))
  ValuativeRel.comap
    (algebraMap (laurentSeriesPerfectHull p) (AlgebraicClosure (LaurentSeries (ZMod p))))

/-- `𝔽_p((t))^{1/p^∞}` is a valuative extension of `(𝔽_p((t)), v_t)` (Corollary 14.12). -/
theorem valuativeExtension_laurentSeriesPerfectHull (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (ZMod p)
    letI := laurentSeriesPerfectHullValuativeRel p
    ValuativeExtension (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p) := by
  let := laurentSeriesValuativeRel (ZMod p); have := isHenselian_laurentSeries (ZMod p)
  let := absoluteValuativeRel (LaurentSeries (ZMod p))
  have := absoluteValuativeExtension (LaurentSeries (ZMod p))
  exact ValuativeExtension.valuativeExtension_of_intermediateField (laurentSeriesPerfectHull p)

/-- `𝔽_p((t))^{1/p^∞}` with the extended `t`-adic valuation is henselian (Corollary 14.12). -/
theorem isHenselian_laurentSeriesPerfectHull (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesPerfectHullValuativeRel p
    IsHenselian (laurentSeriesPerfectHull p) := by
  let := laurentSeriesValuativeRel (ZMod p); have := isHenselian_laurentSeries (ZMod p)
  let := laurentSeriesPerfectHullValuativeRel p
  have := valuativeExtension_laurentSeriesPerfectHull p
  exact IsHenselian.of_algebraic (K := LaurentSeries (ZMod p)) (L := laurentSeriesPerfectHull p)

/-- `𝔽_p((t))^{1/p^∞}` has characteristic `p`. (Kuhlmann, Corollary 14.12) -/
theorem charP_laurentSeriesPerfectHull (p : ℕ) [Fact p.Prime] :
    CharP (laurentSeriesPerfectHull p) p :=
  charP_of_injective_algebraMap (algebraMap (LaurentSeries (ZMod p)) _).injective p

/-! ### Core valuation and non-membership estimates (Example 11.47) -/

private theorem valued_laurentSeries_inv_t (p : ℕ) [Fact p.Prime] :
    (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰)
      (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ = WithZero.exp (1 : ℤ) := by
  rw [map_inv₀, LaurentSeries.valuation_single_zpow, ← WithZero.exp_neg, neg_neg]

private theorem one_lt_valuation_inv_t (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (ZMod p)
    1 < valuation (LaurentSeries (ZMod p)) (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ := by
  let := laurentSeriesValuativeRel (ZMod p); have := laurentSeriesValuation_compatible (ZMod p)
  rw [← map_one (valuation (LaurentSeries (ZMod p))), ← not_le,
    ← Valuation.vle_iff_le (v := valuation (LaurentSeries (ZMod p))),
    Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰)),
    map_one (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰), valued_laurentSeries_inv_t p,
    ← WithZero.exp_zero, not_le]
  exact WithZero.exp_lt_exp.mpr (by omega : (0 : ℤ) < 1)

private theorem valuation_inv_t_le_of_one_lt (p : ℕ) [Fact p.Prime] {x : LaurentSeries (ZMod p)}
    (hx : letI := laurentSeriesValuativeRel (ZMod p)
      1 < valuation (LaurentSeries (ZMod p)) x) :
    letI := laurentSeriesValuativeRel (ZMod p)
    valuation (LaurentSeries (ZMod p)) (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ ≤
      valuation (LaurentSeries (ZMod p)) x := by
  let := laurentSeriesValuativeRel (ZMod p); have := laurentSeriesValuation_compatible (ZMod p)
  have hx1 : (1 : ℤᵐ⁰) < (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) x := by
    rw [← map_one (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰), ← not_le,
      ← Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰)),
      Valuation.vle_iff_le (v := valuation (LaurentSeries (ZMod p))), map_one, not_le]
    exact hx
  have hx0 : (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) x ≠ 0 :=
    (lt_trans zero_lt_one hx1).ne'
  have h0 : (0 : ℤ) < WithZero.log ((Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) x) := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log hx0]; exact hx1
  rw [← Valuation.vle_iff_le (v := valuation (LaurentSeries (ZMod p))),
    Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰)),
    valued_laurentSeries_inv_t p, ← WithZero.exp_log hx0]
  exact WithZero.exp_le_exp.mpr (by omega)

/-- For every `k : ℕ`, inside any perfect valued extension `Ω` of `(𝔽_p((t)), v_t)`, there exist
`r = t^{1/p^k}` and `s = ∑_{i=1}^k t^{-1/p^i} ∈ 𝔽_p((t))^{1/p^k}` with `s^p - s = t⁻¹ - r⁻¹`. -/
private theorem exists_approx_artinSchreier_inv_t (p : ℕ) [hp : Fact p.Prime] {Ω : Type*} [Field Ω]
    [Algebra (LaurentSeries (ZMod p)) Ω] [ValuativeRel Ω] [PerfectField Ω]
    (hΩ : letI := laurentSeriesValuativeRel (ZMod p)
      ValuativeExtension (LaurentSeries (ZMod p)) Ω) (k : ℕ) :
    ∃ r s : Ω,
      r ^ (p ^ k) =
        algebraMap (LaurentSeries (ZMod p)) Ω (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ∧
      s ∈ pthRootLevel (K := LaurentSeries (ZMod p)) (Ω := Ω) (p := p) k ∧
      s ^ p - s =
        algebraMap (LaurentSeries (ZMod p)) Ω (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ - r⁻¹ ∧
      1 < valuation Ω r⁻¹ ∧
      valuation Ω r⁻¹ ^ (p ^ k) = valuation Ω (algebraMap (LaurentSeries (ZMod p)) Ω
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹) := by
  let K := LaurentSeries (ZMod p); let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  let := laurentSeriesValuativeRel (ZMod p); have := hΩ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : PerfectRing Ω p := PerfectField.toPerfectRing p
  choose r hr using fun i : ℕ ↦ (bijective_iterateFrobenius Ω p i).2 (algebraMap K Ω t)
  have hr_pow (i : ℕ) : r i ^ (p ^ i) = algebraMap K Ω t := by
    simpa [iterateFrobenius_def] using hr i
  have hr0 : r 0 = algebraMap K Ω t := by simpa using hr_pow 0
  have hr_succ (i : ℕ) : r (i + 1) ^ p = r i := iterateFrobenius_inj Ω p i (by
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_succ',
      hr_pow (i + 1), hr_pow i])
  let s : ℕ → Ω := fun n ↦ ∑ i ∈ Finset.Icc 1 n, (r i)⁻¹
  have hs_mem (n : ℕ) : s n ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) n :=
    sum_mem fun i hi ↦ inv_mem (pthRootLevel_mono (Finset.mem_Icc.mp hi).2 ⟨t, (hr_pow i).symm⟩)
  have hs_as (n : ℕ) : s n ^ p - s n = algebraMap K Ω t⁻¹ - (r n)⁻¹ := by
    induction n with
    | zero =>
      simp only [s, Finset.Icc_eq_empty (by omega : ¬1 ≤ 0), Finset.sum_empty,
        zero_pow hp.out.ne_zero, sub_self, map_inv₀, hr0]
    | succ n ih =>
      have hs_succ : s (n + 1) = s n + (r (n + 1))⁻¹ := by
        simpa [s] using Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) (fun i ↦ (r i)⁻¹)
      rw [hs_succ, add_pow_char, inv_pow, hr_succ n]; linear_combination ih
  have hvt_inv : 1 < valuation Ω (algebraMap K Ω t⁻¹) := by
    rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Ω),
      ← map_one (ValuativeExtension.mapValueGroupWithZero K Ω)]
    exact ValuativeExtension.mapValueGroupWithZero_strictMono (one_lt_valuation_inv_t p)
  have hrk_pow : valuation Ω (r k)⁻¹ ^ (p ^ k) = valuation Ω (algebraMap K Ω t⁻¹) := by
    rw [← map_pow, inv_pow, hr_pow k, ← map_inv₀]
  have hvrk : 1 < valuation Ω (r k)⁻¹ := by
    by_contra hle; push Not at hle
    have hpow : valuation Ω (r k)⁻¹ ^ (p ^ k) ≤ 1 := pow_le_one₀ zero_le hle
    rw [hrk_pow] at hpow; exact not_lt_of_ge hpow hvt_inv
  exact ⟨r k, s k, hr_pow k, hs_mem k, hs_as k, hvrk, hrk_pow⟩

/-- **Kuhlmann, §11.5, Example 11.47 / §14.2, Corollary 14.12**: for any root `a` of
`X^p - X = 1/t` in a perfect valued extension `Ω` of `(𝔽_p((t)), v_t)`, `1 < v(a - b)` for all
`b ∈ 𝔽_p((t))^{1/p^∞}`. -/
theorem one_lt_valuation_sub_of_artinSchreier_inv_X (p : ℕ) [hp : Fact p.Prime]
    {Ω : Type*} [Field Ω] [Algebra (LaurentSeries (ZMod p)) Ω] [ValuativeRel Ω] [PerfectField Ω]
    (hΩ : letI := laurentSeriesValuativeRel (ZMod p)
      ValuativeExtension (LaurentSeries (ZMod p)) Ω)
    {a : Ω}
    (ha : a ^ p - a = algebraMap (LaurentSeries (ZMod p)) Ω
      (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹)
    (b : Ω) (hb : b ∈ perfectClosure (LaurentSeries (ZMod p)) Ω) :
    1 < valuation Ω (a - b) := by
  let K := LaurentSeries (ZMod p); let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  let := laurentSeriesValuativeRel (ZMod p); have := hΩ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  by_contra hle; push Not at hle
  obtain ⟨k, hk⟩ := exists_mem_pthRootLevel_of_mem_perfectClosure (K := K) (Ω := Ω) (p := p) hb
  obtain ⟨r, s, _, hs_mem, hs_as, hvr, hr_pow⟩ := exists_approx_artinSchreier_inv_t p hΩ k
  have has_eq : (a - s) ^ p - (a - s) = r⁻¹ := by rw [sub_pow_char]; linear_combination ha - hs_as
  obtain ⟨h1, hp_eq⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p)
    (by rw [has_eq]; exact hvr)
  have has_pow : valuation Ω (a - s) ^ (p ^ (k + 1)) = valuation Ω (algebraMap K Ω t⁻¹) := by
    rw [pow_succ', pow_mul, hp_eq, has_eq, hr_pow]
  obtain ⟨x, hx⟩ : b - s ∈ pthRootLevel (K := K) (Ω := Ω) (p := p) k := sub_mem hk hs_mem
  have hvc : valuation Ω (b - s) = valuation Ω (a - s) := by
    rw [show b - s = (a - s) - (a - b) by ring]
    exact Valuation.map_sub_eq_of_lt_left (valuation Ω) (lt_of_le_of_lt hle h1)
  have hxp_eq : valuation Ω (algebraMap K Ω (x ^ p)) = valuation Ω (algebraMap K Ω t⁻¹) := by
    rw [map_pow, hx, ← pow_mul, ← pow_succ, map_pow, hvc, has_pow]
  have hvalK : valuation K (x ^ p) = valuation K t⁻¹ :=
    (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := Ω)).injective (by
      simpa [ValuativeExtension.mapValueGroupWithZero_valuation] using hxp_eq)
  have hValued : (Valued.v : Valuation K ℤᵐ⁰) (x ^ p) = WithZero.exp (1 : ℤ) := by
    have := laurentSeriesValuation_compatible (ZMod p); rw [← valued_laurentSeries_inv_t p]
    exact le_antisymm
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation K ℤᵐ⁰))).mp
        ((Valuation.vle_iff_le (v := valuation K)).mpr hvalK.le))
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation K ℤᵐ⁰))).mp
        ((Valuation.vle_iff_le (v := valuation K)).mpr hvalK.ge))
  have hlog := congrArg WithZero.log hValued
  rw [map_pow, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at hlog
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hle1 : (p : ℤ) ≤ 1 :=
    Int.le_of_dvd zero_lt_one ⟨WithZero.log ((Valued.v : Valuation K ℤᵐ⁰) x), hlog.symm⟩
  omega

/-- **Kuhlmann, Ex. 11.47 / Cor. 14.12**: no root of `X^p - X = 1/t` lies in `𝔽_p((t))^{1/p^∞}`. -/
theorem not_mem_perfectClosure_laurentSeries_of_artinSchreier_inv_X (p : ℕ) [Fact p.Prime]
    {Ω : Type*} [Field Ω] [Algebra (LaurentSeries (ZMod p)) Ω] [ValuativeRel Ω] [PerfectField Ω]
    (hΩ : letI := laurentSeriesValuativeRel (ZMod p)
      ValuativeExtension (LaurentSeries (ZMod p)) Ω)
    {a : Ω}
    (ha : a ^ p - a = algebraMap (LaurentSeries (ZMod p)) Ω
      (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹) :
    a ∉ perfectClosure (LaurentSeries (ZMod p)) Ω := by
  intro hmem; have h1 := one_lt_valuation_sub_of_artinSchreier_inv_X p hΩ ha a hmem
  rw [sub_self, map_zero] at h1; exact not_lt_of_ge zero_le h1

/-! ### Main Theorem — Kuhlmann, §14.2, Corollary 14.12 -/

private theorem exists_pow_eq_algebraMap_laurentSeriesPerfectHull (p : ℕ) [Fact p.Prime]
    (b : laurentSeriesPerfectHull p) :
    ∃ (m : ℕ) (x : LaurentSeries (ZMod p)),
      b ^ (p ^ m) = algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p) x := by
  obtain ⟨m, x, hx⟩ := exists_mem_pthRootLevel_of_mem_perfectClosure
    (K := LaurentSeries (ZMod p)) (Ω := AlgebraicClosure (LaurentSeries (ZMod p))) (p := p) b.2
  exact ⟨m, x, Subtype.ext hx.symm⟩

private theorem exists_laurentSeriesPerfectHull_approx (p : ℕ) [Fact p.Prime] (k : ℕ) :
    letI := laurentSeriesPerfectHullValuativeRel p
    ∃ r s : laurentSeriesPerfectHull p,
      s ^ p - s = algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p)
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹ - r⁻¹ ∧
      1 < valuation (laurentSeriesPerfectHull p) r⁻¹ ∧
      valuation (laurentSeriesPerfectHull p) r⁻¹ ^ (p ^ k) =
        valuation (laurentSeriesPerfectHull p) (algebraMap (LaurentSeries (ZMod p))
          (laurentSeriesPerfectHull p) (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹) := by
  let K := LaurentSeries (ZMod p); let Kbar := AlgebraicClosure K
  let L := laurentSeriesPerfectHull p; let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  let := laurentSeriesValuativeRel (ZMod p); have := isHenselian_laurentSeries (ZMod p)
  let := absoluteValuativeRel K; have hK_Kbar := absoluteValuativeExtension K
  let := laurentSeriesPerfectHullValuativeRel p
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L _
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have : PerfectRing Kbar p := PerfectRing.ofSurjective Kbar p fun y ↦
    IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  have : PerfectField Kbar := PerfectRing.toPerfectField Kbar p
  obtain ⟨r, s, hr_pow, hs_mem, hs_as, hvr, hrk_pow⟩ :=
    exists_approx_artinSchreier_inv_t p hK_Kbar k
  let rL : L := ⟨r, pthRootLevel_le_perfectClosure (K := K) (Ω := Kbar) (p := p) k
    ⟨t, hr_pow.symm⟩⟩
  let sL : L := ⟨s, pthRootLevel_le_perfectClosure (K := K) (Ω := Kbar) (p := p) k hs_mem⟩
  refine ⟨rL, sL, Subtype.ext hs_as, ?_, ?_⟩
  · exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := Kbar)).lt_iff_lt.mp
      (by rw [map_one, ValuativeExtension.mapValueGroupWithZero_valuation]; exact hvr)
  · exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := Kbar)).injective
      (by rw [map_pow, ValuativeExtension.mapValueGroupWithZero_valuation,
        ValuativeExtension.mapValueGroupWithZero_valuation]; exact hrk_pow)

private theorem one_lt_valuation_sub_laurentSeriesPerfectHull (p : ℕ) [hp : Fact p.Prime]
    {a : AlgebraicClosure (laurentSeriesPerfectHull p)}
    (ha : a ^ p - a = algebraMap (laurentSeriesPerfectHull p)
      (AlgebraicClosure (laurentSeriesPerfectHull p))
      (algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p)
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹))
    (b : laurentSeriesPerfectHull p) :
    letI := laurentSeriesPerfectHullValuativeRel p
    haveI := isHenselian_laurentSeriesPerfectHull p
    letI := absoluteValuativeRel (laurentSeriesPerfectHull p)
    1 < valuation (AlgebraicClosure (laurentSeriesPerfectHull p))
      (a - algebraMap (laurentSeriesPerfectHull p)
        (AlgebraicClosure (laurentSeriesPerfectHull p)) b) := by
  let K := LaurentSeries (ZMod p); let L := laurentSeriesPerfectHull p
  let Lbar := AlgebraicClosure L
  let := laurentSeriesValuativeRel (ZMod p); let := laurentSeriesPerfectHullValuativeRel p
  have := valuativeExtension_laurentSeriesPerfectHull p
  have := isHenselian_laurentSeriesPerfectHull p; have := charP_laurentSeriesPerfectHull p
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have hK_Lbar : ValuativeExtension K Lbar := ⟨fun x y ↦ by
    rw [IsScalarTower.algebraMap_apply K L Lbar, IsScalarTower.algebraMap_apply K L Lbar,
      ValuativeExtension.vle_iff_vle (A := L), ValuativeExtension.vle_iff_vle (A := K)]⟩
  have : CharP Lbar p := charP_of_injective_algebraMap (algebraMap L Lbar).injective p
  have : PerfectRing Lbar p := PerfectRing.ofSurjective Lbar p fun y ↦
    IsAlgClosed.exists_pow_nat_eq y hp.out.pos
  have : PerfectField Lbar := PerfectRing.toPerfectField Lbar p
  obtain ⟨m, x, hx⟩ := exists_pow_eq_algebraMap_laurentSeriesPerfectHull p b
  exact one_lt_valuation_sub_of_artinSchreier_inv_X p hK_Lbar
    (by rwa [IsScalarTower.algebraMap_apply K L Lbar]) (algebraMap L Lbar b)
    (pthRootLevel_le_perfectClosure (K := K) (Ω := Lbar) (p := p) m
      ⟨x, by rw [IsScalarTower.algebraMap_apply K L Lbar, ← hx, map_pow]⟩)

/-- **Kuhlmann, §14.2, Corollary 14.12** (immediate and purely wild part; Ex. 11.47): for `a` with
`a^p - a = 1/t`, `𝔽_p((t))^{1/p^∞}(a) / 𝔽_p((t))^{1/p^∞}` is immediate and purely wild. -/
theorem isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier (p : ℕ)
    [hp : Fact p.Prime] {a : AlgebraicClosure (laurentSeriesPerfectHull p)}
    (ha : a ^ p - a = algebraMap (laurentSeriesPerfectHull p)
      (AlgebraicClosure (laurentSeriesPerfectHull p))
      (algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p)
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹)) :
    letI := laurentSeriesPerfectHullValuativeRel p
    haveI := isHenselian_laurentSeriesPerfectHull p
    letI := absoluteValuativeRel (laurentSeriesPerfectHull p)
    haveI : ValuativeExtension (laurentSeriesPerfectHull p)
        (AlgebraicClosure (laurentSeriesPerfectHull p)) := absoluteValuativeExtension _
    letI := ValuativeRel.comap (algebraMap (laurentSeriesPerfectHull p)⟮a⟯
      (AlgebraicClosure (laurentSeriesPerfectHull p)))
    haveI : ValuativeExtension (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.IsImmediate (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ ∧
      IsPurelyWild (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ := by
  let K := LaurentSeries (ZMod p); let L := laurentSeriesPerfectHull p
  let Lbar := AlgebraicClosure L
  let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p); let tInvL : L := algebraMap K L t⁻¹
  let := laurentSeriesValuativeRel (ZMod p); let := laurentSeriesPerfectHullValuativeRel p
  have := valuativeExtension_laurentSeriesPerfectHull p
  have := isHenselian_laurentSeriesPerfectHull p; have := charP_laurentSeriesPerfectHull p
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have : CharP Lbar p := charP_of_injective_algebraMap (algebraMap L Lbar).injective p
  have hmem : a ∉ (⊥ : IntermediateField L Lbar) := by
    intro h; obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp h
    have h1 := one_lt_valuation_sub_laurentSeriesPerfectHull p ha b
    rw [hb, sub_self, map_zero] at h1; exact not_lt_of_ge zero_le h1
  have hno : ¬ ∃ γ, IsLeast (artinSchreierValueSet p tInvL) γ := by
    rintro ⟨γ, hγ⟩; obtain ⟨c, rfl⟩ := hγ.1; set u : L := tInvL - (c ^ p - c)
    have h1_ac := one_lt_valuation_sub_laurentSeriesPerfectHull p ha c
    have hu_gt1 : 1 < valuation L u := by
      refine (ValuativeExtension.mapValueGroupWithZero_strictMono
        (A := L) (B := Lbar)).lt_iff_lt.mp ?_
      rw [map_one, ValuativeExtension.mapValueGroupWithZero_valuation]
      have hu_eq :
          algebraMap L Lbar u = (a - algebraMap L Lbar c) ^ p - (a - algebraMap L Lbar c) := by
        simp only [u, tInvL, map_sub, map_pow, sub_pow_char]; linear_combination -ha
      rw [hu_eq, Valuation.map_sub_eq_of_lt_left (valuation Lbar)
        (by rw [map_pow]; exact lt_self_pow₀ h1_ac hp.out.one_lt), map_pow]
      exact one_lt_pow₀ h1_ac hp.out.ne_zero
    obtain ⟨m, x, hx⟩ := exists_pow_eq_algebraMap_laurentSeriesPerfectHull p u
    have hx_gt1 : 1 < valuation K x :=
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L)).lt_iff_lt.mp (by
        rw [map_one, ValuativeExtension.mapValueGroupWithZero_valuation, ← hx, map_pow]
        exact one_lt_pow₀ hu_gt1 (pow_ne_zero m hp.out.ne_zero))
    have ht_le : valuation L tInvL ≤ valuation L u ^ (p ^ m) := by
      rw [← map_pow, hx]
      have hle := (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L)).monotone
        (valuation_inv_t_le_of_one_lt p hx_gt1)
      rw [ValuativeExtension.mapValueGroupWithZero_valuation,
        ValuativeExtension.mapValueGroupWithZero_valuation] at hle
      exact hle
    obtain ⟨r, s, hs_as, _, hr_pow⟩ := exists_laurentSeriesPerfectHull_approx p (m + 1)
    have hle_pow : valuation L u ^ (p ^ (m + 1)) ≤ valuation L u ^ (p ^ m) :=
      (pow_le_pow_left₀ zero_le
        (hγ.2 ⟨s, congrArg (valuation L) (by linear_combination -hs_as)⟩) _).trans
        (hr_pow.le.trans ht_le)
    exact not_lt_of_ge hle_pow
      (pow_lt_pow_right₀ hu_gt1 (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)))
  exact artinSchreier_case3 (p := p) ha hmem hno

/-- **Kuhlmann, §14.2, Corollary 14.12** (distance part; Ex. 11.47): for `a` with `a^p - a = 1/t`,
the distance from `a` to `𝔽_p((t))^{1/p^∞}` is `0` (`distance a = LowerSet.Iic 1`). -/
theorem distance_laurentSeriesPerfectHull_artinSchreier (p : ℕ) [hp : Fact p.Prime]
    {a : AlgebraicClosure (laurentSeriesPerfectHull p)}
    (ha : a ^ p - a = algebraMap (laurentSeriesPerfectHull p)
      (AlgebraicClosure (laurentSeriesPerfectHull p))
      (algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p)
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹)) :
    letI := laurentSeriesPerfectHullValuativeRel p
    haveI := isHenselian_laurentSeriesPerfectHull p
    letI := absoluteValuativeRel (laurentSeriesPerfectHull p)
    distance (K := laurentSeriesPerfectHull p) a = LowerSet.Iic 1 := by
  let K := LaurentSeries (ZMod p); let L := laurentSeriesPerfectHull p
  let Lbar := AlgebraicClosure L; let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  let := laurentSeriesValuativeRel (ZMod p); let := laurentSeriesPerfectHullValuativeRel p
  have := valuativeExtension_laurentSeriesPerfectHull p
  have := isHenselian_laurentSeriesPerfectHull p
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have : Algebra.IsAlgebraic K Lbar := Algebra.IsAlgebraic.trans K L Lbar
  have : ValuativeExtension K Lbar := ⟨fun x y ↦ by
    rw [IsScalarTower.algebraMap_apply K L Lbar, IsScalarTower.algebraMap_apply K L Lbar,
      ValuativeExtension.vle_iff_vle (A := L), ValuativeExtension.vle_iff_vle (A := K)]⟩
  have : CharP Lbar p := charP_of_injective_algebraMap (algebraMap L Lbar).injective p
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨b, rfl⟩; exact (one_lt_valuation_sub_laurentSeriesPerfectHull p ha b).le
  · intro γ hγ; by_contra hlt; push Not at hlt
    obtain ⟨z, rfl⟩ := valuation_surjective (K := Lbar) γ
    let E : IntermediateField K Lbar := K⟮z⟯
    have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
    let := ValuativeRel.comap (algebraMap E Lbar)
    have : ValuativeExtension K E := ValuativeExtension.valuativeExtension_of_intermediateField E
    have : ValuativeExtension E Lbar := ValuativeExtension.of_comap E _
    let zE : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
    have hzE0 : zE ≠ 0 := by
      intro h0; have hz0 : z = 0 := congrArg Subtype.val h0
      rw [hz0, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
    let u : (ValueGroupWithZero E)ˣ :=
      Units.mk0 (valuation E zE) ((Valuation.ne_zero_iff _).mpr hzE0)
    let q : ValuativeExtension.valueGroupQuotient K E := QuotientGroup.mk u
    have : Finite (ValuativeExtension.valueGroupQuotient K E) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := E)
    let n : ℕ := orderOf q; have hqn : q ^ n = 1 := pow_orderOf_eq_one q
    have hn_pos : 0 < n := orderOf_pos q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
    obtain ⟨δ, hδ⟩ := hqn; obtain ⟨x, hx⟩ := valuation_surjective (K := K) δ.1
    have hxn : valuation Lbar (algebraMap K Lbar x) = valuation Lbar z ^ n := by
      have h1 : valuation E (algebraMap K E x) = valuation E zE ^ n := by
        rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := E), hx]
        have hδ' := congrArg Units.val hδ
        rw [Units.val_pow_eq_pow_val] at hδ'
        exact hδ'
      have h2 := congrArg (ValuativeExtension.mapValueGroupWithZero E Lbar) h1
      rwa [ValuativeExtension.mapValueGroupWithZero_valuation (A := E) (B := Lbar),
        ← IsScalarTower.algebraMap_apply K E Lbar, map_pow,
        ValuativeExtension.mapValueGroupWithZero_valuation (A := E) (B := Lbar)] at h2
    have hx_gt1 : 1 < valuation K x :=
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := Lbar)).lt_iff_lt.mp (by
        rw [map_one, ValuativeExtension.mapValueGroupWithZero_valuation, hxn]
        exact one_lt_pow₀ hlt hn_pos.ne')
    have ht_le : valuation Lbar (algebraMap K Lbar t⁻¹) ≤ valuation Lbar z ^ n := by
      rw [← hxn]
      have hle :=
        (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := Lbar)).monotone
          (valuation_inv_t_le_of_one_lt p hx_gt1)
      rw [ValuativeExtension.mapValueGroupWithZero_valuation,
        ValuativeExtension.mapValueGroupWithZero_valuation] at hle
      exact hle
    obtain ⟨r, s, hs_as, hvr, hr_pow⟩ := exists_laurentSeriesPerfectHull_approx p n
    have has_eq :
        (a - algebraMap L Lbar s) ^ p - (a - algebraMap L Lbar s) = algebraMap L Lbar r⁻¹ := by
      rw [sub_pow_char]; have hs' := congrArg (algebraMap L Lbar) hs_as
      simp only [map_sub, map_pow] at hs'; linear_combination ha - hs'
    have hvr_Lbar : 1 < valuation Lbar (algebraMap L Lbar r⁻¹) := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := L) (B := Lbar),
        ← map_one (ValuativeExtension.mapValueGroupWithZero L Lbar)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono hvr
    have hp_eq :
        valuation Lbar (a - algebraMap L Lbar s) ^ p = valuation Lbar (algebraMap L Lbar r⁻¹) :=
      (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p)
        (by rw [has_eq]; exact hvr_Lbar)).2.trans (by rw [has_eq])
    have has_pow : valuation Lbar (a - algebraMap L Lbar s) ^ (p ^ (n + 1)) =
        valuation Lbar (algebraMap K Lbar t⁻¹) := by
      rw [pow_succ', pow_mul, hp_eq, ← ValuativeExtension.mapValueGroupWithZero_valuation
        (A := L) (B := Lbar), ← map_pow, hr_pow,
        ValuativeExtension.mapValueGroupWithZero_valuation, IsScalarTower.algebraMap_apply K L Lbar]
    have hle_pow : valuation Lbar z ^ (p ^ (n + 1)) ≤ valuation Lbar z ^ n :=
      (pow_le_pow_left₀ zero_le (hγ ⟨s, rfl⟩) _).trans (has_pow.le.trans ht_le)
    have hn_lt : n < p ^ (n + 1) :=
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le n)).trans
        (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self n))
    exact not_lt_of_ge hle_pow (pow_lt_pow_right₀ hlt hn_lt)

/-- **Kuhlmann, §14.2, Corollary 14.12** (combined; Ex. 11.47): for `a` with `a^p - a = 1/t`,
`𝔽_p((t))^{1/p^∞}(a)` is immediate and purely wild with `distance a = LowerSet.Iic 1`. -/
theorem corollary14_12 (p : ℕ) [Fact p.Prime]
    {a : AlgebraicClosure (laurentSeriesPerfectHull p)}
    (ha : a ^ p - a = algebraMap (laurentSeriesPerfectHull p)
      (AlgebraicClosure (laurentSeriesPerfectHull p))
      (algebraMap (LaurentSeries (ZMod p)) (laurentSeriesPerfectHull p)
        (HahnSeries.single (1 : ℤ) (1 : ZMod p))⁻¹)) :
    letI := laurentSeriesPerfectHullValuativeRel p
    haveI := isHenselian_laurentSeriesPerfectHull p
    letI := absoluteValuativeRel (laurentSeriesPerfectHull p)
    haveI : ValuativeExtension (laurentSeriesPerfectHull p)
        (AlgebraicClosure (laurentSeriesPerfectHull p)) := absoluteValuativeExtension _
    letI := ValuativeRel.comap (algebraMap (laurentSeriesPerfectHull p)⟮a⟯
      (AlgebraicClosure (laurentSeriesPerfectHull p)))
    haveI : ValuativeExtension (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ :=
      ValuativeExtension.valuativeExtension_of_intermediateField _
    ValuativeExtension.IsImmediate (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ ∧
      IsPurelyWild (laurentSeriesPerfectHull p) (laurentSeriesPerfectHull p)⟮a⟯ ∧
      distance (K := laurentSeriesPerfectHull p) a = LowerSet.Iic 1 := by
  obtain ⟨himm, hpw⟩ := isImmediate_and_isPurelyWild_laurentSeriesPerfectHull_artinSchreier p ha
  exact ⟨himm, hpw, distance_laurentSeriesPerfectHull_artinSchreier p ha⟩

end ValuativeRel
