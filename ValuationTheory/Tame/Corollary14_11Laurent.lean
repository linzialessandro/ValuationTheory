/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_11Insep
public import ValuationTheory.Tame.SeparablePerfectHull
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Degree of inseparability, valuation `p`-basis, and perfect hull for `𝔽_p((t))`

This file formalizes **Kuhlmann, §14.2, Corollary 14.11** for the Laurent series field
`(𝔽_p((t)), v_t)`:
* `1, t, …, t^{p-1}` (`laurentSeriesPBasis`) is a valuation `p`-basis of `(𝔽_p((t)), v_t)`.
* The degree of inseparability is `[𝔽_p((t)) : 𝔽_p((t))^p] = p`.
* The perfect hull is `𝔽_p((t))^{1/p^∞} = 𝔽_p((t))(t^{1/p^i} | i ∈ ℕ)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.11.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel WithZero LaurentSeries

namespace ValuativeRel

/-- `𝔽_p((t))` has characteristic `p`. -/
instance instCharPLaurentSeriesZMod (p : ℕ) [Fact p.Prime] :
    CharP (LaurentSeries (ZMod p)) p :=
  charP_of_injective_algebraMap
    (algebraMap (ZMod p) (LaurentSeries (ZMod p))).injective p

/-! ### Standard monomials `1, t, …, t^{p-1}` in `𝔽_p((t))` -/

/-- The standard monomials `1, t, …, t^{p-1}` in `𝔽_p((t))`
(Kuhlmann, §14.2, Corollary 14.11). -/
noncomputable def laurentSeriesPBasis (p : ℕ) [Fact p.Prime] (i : Fin p) :
    LaurentSeries (ZMod p) :=
  (HahnSeries.single (1 : ℤ) (1 : ZMod p)) ^ (i : ℕ)

/-- Every basis element `t^i` (`0 ≤ i < p`) is nonzero in `𝔽_p((t))`
(Kuhlmann, §14.2, Corollary 14.11). -/
theorem laurentSeriesPBasis_ne_zero (p : ℕ) [Fact p.Prime] (i : Fin p) :
    laurentSeriesPBasis p i ≠ 0 :=
  pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)

/-- The `t`-adic valuation of `t^i` in `𝔽_p((t))` is `exp (-i)`
(Kuhlmann, §14.2, Corollary 14.11). -/
theorem valued_laurentSeriesPBasis (p : ℕ) [Fact p.Prime] (i : Fin p) :
    Valued.v (laurentSeriesPBasis p i) = WithZero.exp (-(i : ℤ)) := by
  unfold laurentSeriesPBasis
  rw [map_pow, LaurentSeries.valuation_single_zpow, ← WithZero.exp_nsmul,
    smul_neg, nsmul_one]

/-! ### Spanning `𝔽_p((t))` over `𝔽_p((t))^p` -/

private theorem powerSeries_pow_char_coeff (p : ℕ) [Fact p.Prime]
    (g : PowerSeries (ZMod p)) (m : ℕ) :
    PowerSeries.coeff m (g ^ p) =
      if p ∣ m then PowerSeries.coeff (m / p) g else 0 := by
  have : CharP (Polynomial (ZMod p)) p :=
    charP_of_injective_algebraMap
      (Polynomial.C_injective : Function.Injective (algebraMap (ZMod p) _)) p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let P : Polynomial (ZMod p) := PowerSeries.trunc (m + 1) g
  have h1 := congrArg (fun q : Polynomial (ZMod p) ↦ q.coeff m)
    (PowerSeries.trunc_trunc_pow g (m + 1) p)
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
    ite_eq_left (Nat.lt_succ_self m), ite_eq_left (Nat.lt_succ_self m),
    ← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  change (P ^ p).coeff m = PowerSeries.coeff m (g ^ p) at h1
  rw [← h1]
  have hP : P ^ p = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (PowerSeries.coeff k g) * Polynomial.X ^ (k * p) := by
    have htr : P = ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (PowerSeries.coeff k g) * Polynomial.X ^ k := by
      rw [show P = PowerSeries.trunc (m + 1) g from rfl,
        PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [htr, sum_pow_char]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← Polynomial.C_pow, ZMod.pow_card, ← pow_mul]
  rw [hP, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hdiv : p ∣ m
  · rw [ite_eq_left hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hq_lt : q < p * q + 1 := by
      have : q ≤ p * q := Nat.le_mul_of_pos_left q hp_pos
      omega
    rw [Finset.sum_eq_single q]
    · simp [Nat.mul_div_cancel_left q hp_pos, mul_comm]
    · intro k _ hkq
      rw [ite_eq_right]
      intro heq
      exact hkq (mul_right_cancel₀ hp_pos.ne' (by rw [← heq, mul_comm]))
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hq_lt)).elim
  · rw [ite_eq_right hdiv]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right]
    intro heq
    exact hdiv ⟨k, by rw [heq, mul_comm]⟩

private theorem exists_powerSeries_decomp (p : ℕ) [Fact p.Prime]
    (h : PowerSeries (ZMod p)) :
    ∃ g : Fin p → PowerSeries (ZMod p),
      h = ∑ r : Fin p, (g r) ^ p * PowerSeries.X ^ (r : ℕ) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨fun r ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n + (r : ℕ)) h, ?_⟩
  ext m
  rw [map_sum]
  let r0 : Fin p := ⟨m % p, Nat.mod_lt m hp_pos⟩
  rw [Finset.sum_eq_single r0]
  · rw [PowerSeries.coeff_mul_X_pow']
    have hr0_le : (r0 : ℕ) ≤ m := Nat.mod_le m p
    rw [ite_eq_left hr0_le, powerSeries_pow_char_coeff]
    have hsub : m - (r0 : ℕ) = p * (m / p) := by
      have hdm := Nat.div_add_mod m p
      change m - m % p = p * (m / p)
      omega
    rw [ite_eq_left (by rw [hsub]; exact dvd_mul_right p (m / p)), hsub,
      Nat.mul_div_cancel_left (m / p) hp_pos, PowerSeries.coeff_mk]
    change PowerSeries.coeff m h = PowerSeries.coeff (p * (m / p) + m % p) h
    rw [Nat.div_add_mod m p]
  · intro r _ hne
    rw [PowerSeries.coeff_mul_X_pow']
    split_ifs with hle
    · rw [powerSeries_pow_char_coeff, ite_eq_right]
      intro hdvd
      apply hne
      apply Fin.ext
      change (r : ℕ) = m % p
      obtain ⟨q, hq⟩ := hdvd
      have hm : m = p * q + (r : ℕ) := by omega
      rw [hm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
    · rfl
  · intro hnot
    exact (hnot (Finset.mem_univ r0)).elim

private theorem exists_laurentSeries_decomp (p : ℕ) [Fact p.Prime]
    (f : LaurentSeries (ZMod p)) :
    ∃ g : Fin p → LaurentSeries (ZMod p),
      f = ∑ r : Fin p, (g r) ^ p * laurentSeriesPBasis p r := by
  obtain ⟨q, hpq_le⟩ : ∃ q : ℤ, (p : ℤ) * q ≤ f.order := by
    by_cases h0 : 0 ≤ f.order
    · exact ⟨0, by simpa using h0⟩
    · refine ⟨f.order, ?_⟩
      have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      calc (p : ℤ) * f.order ≤ 1 * f.order :=
            mul_le_mul_of_nonpos_right hp1 (le_of_not_ge h0)
        _ = f.order := one_mul _
  let f' : LaurentSeries (ZMod p) :=
    HahnSeries.single (-((p : ℤ) * q)) (1 : ZMod p) * f
  let h : PowerSeries (ZMod p) := PowerSeries.mk fun n ↦ f'.coeff (n : ℤ)
  have hf' : f' = (h : LaurentSeries (ZMod p)) := by
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · simp only [f', HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
      exact HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
    · have hcast : n = (n.natAbs : ℤ) := Int.eq_natAbs_of_nonneg (not_lt.mp hn)
      rw [PowerSeries.coeff_mk, ← hcast]
  obtain ⟨g, hg⟩ := exists_powerSeries_decomp p h
  have hf'_eq : f' = ∑ r : Fin p,
      ((g r : LaurentSeries (ZMod p)) ^ p) * laurentSeriesPBasis p r := by
    rw [hf']
    change HahnSeries.ofPowerSeries ℤ (ZMod p) h = _
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_X]
    rfl
  have hsingle_pow :
      (HahnSeries.single q (1 : ZMod p)) ^ p =
        HahnSeries.single ((p : ℤ) * q) (1 : ZMod p) := by
    rw [HahnSeries.single_pow, nsmul_eq_mul, one_pow]
  refine ⟨fun r ↦ HahnSeries.single q (1 : ZMod p) * (g r : LaurentSeries (ZMod p)), ?_⟩
  have hmul : HahnSeries.single ((p : ℤ) * q) (1 : ZMod p) * f' = f := by
    simp only [f', ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel, mul_one,
      HahnSeries.single_zero_one, one_mul]
  rw [← hmul, hf'_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← hsingle_pow, ← mul_assoc, ← mul_pow]

/-- **Kuhlmann, §14.2, Corollary 14.11**: the monomials `1, t, …, t^{p-1}` span `𝔽_p((t))` over
`𝔽_p((t))^p`. -/
theorem span_pthPowers_laurentSeries_zmod (p : ℕ) [Fact p.Prime] :
    Submodule.span (pthPowers (LaurentSeries (ZMod p)) p)
      (Set.range (laurentSeriesPBasis p)) = ⊤ := by
  let S : Submodule (pthPowers (LaurentSeries (ZMod p)) p) (LaurentSeries (ZMod p)) :=
    Submodule.span (pthPowers (LaurentSeries (ZMod p)) p) (Set.range (laurentSeriesPBasis p))
  refine Submodule.eq_top_iff'.mpr fun f ↦ ?_
  obtain ⟨g, hf⟩ := exists_laurentSeries_decomp p f
  rw [hf]
  refine S.sum_mem fun r _ ↦ ?_
  let c : pthPowers (LaurentSeries (ZMod p)) p :=
    ⟨(g r) ^ p, mem_pthPowers.mpr ⟨g r, rfl⟩⟩
  exact S.smul_mem c (Submodule.subset_span ⟨r, rfl⟩)

/-! ### Valuation `p`-basis and `[𝔽_p((t)) : 𝔽_p((t))^p] = p` -/

private theorem eq_of_valuation_pthPower_mul_laurentSeriesPBasis_eq (p : ℕ) [Fact p.Prime]
    {i j : Fin p} {a b : LaurentSeries (ZMod p)} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : letI := laurentSeriesValuativeRel (ZMod p)
      valuation (LaurentSeries (ZMod p)) (a ^ p * laurentSeriesPBasis p i) =
        valuation (LaurentSeries (ZMod p)) (b ^ p * laurentSeriesPBasis p j)) :
    i = j := by
  let := laurentSeriesValuativeRel (ZMod p)
  have := laurentSeriesValuation_compatible (ZMod p)
  have hle : (a ^ p * laurentSeriesPBasis p i) ≤ᵥ (b ^ p * laurentSeriesPBasis p j) :=
    (Valuation.vle_iff_le (v := valuation (LaurentSeries (ZMod p)))).mpr h.le
  have hge : (b ^ p * laurentSeriesPBasis p j) ≤ᵥ (a ^ p * laurentSeriesPBasis p i) :=
    (Valuation.vle_iff_le (v := valuation (LaurentSeries (ZMod p)))).mpr h.ge
  have hval :
      (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) (a ^ p * laurentSeriesPBasis p i) =
        (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) (b ^ p * laurentSeriesPBasis p j) :=
    le_antisymm
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰))).mp hle)
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰))).mp hge)
  have ha0 : (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) a ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ha
  have hb0 : (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) b ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hb
  have hbi : (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) (laurentSeriesPBasis p i) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (laurentSeriesPBasis_ne_zero p i)
  have hbj : (Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) (laurentSeriesPBasis p j) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (laurentSeriesPBasis_ne_zero p j)
  have hlog := congrArg WithZero.log hval
  rw [map_mul, map_mul, map_pow, map_pow, WithZero.log_mul (pow_ne_zero _ ha0) hbi,
    WithZero.log_mul (pow_ne_zero _ hb0) hbj, WithZero.log_pow, WithZero.log_pow,
    valued_laurentSeriesPBasis, valued_laurentSeriesPBasis,
    WithZero.log_exp, WithZero.log_exp] at hlog
  have hlog' :
      (p : ℤ) * WithZero.log ((Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) a) - i =
        (p : ℤ) * WithZero.log ((Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) b) - j := by
    simpa [nsmul_eq_mul, sub_eq_add_neg] using hlog
  have hdiv : (p : ℤ) ∣ ((j : ℕ) - (i : ℕ) : ℤ) := by
    refine ⟨WithZero.log ((Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) b) -
      WithZero.log ((Valued.v : Valuation (LaurentSeries (ZMod p)) ℤᵐ⁰) a), ?_⟩
    linarith
  have hi : (i : ℕ) < p := i.2
  have hj : (j : ℕ) < p := j.2
  have hdiff : ((j : ℕ) : ℤ) - i = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ?_
    have : (((j : ℕ) : ℤ) - i).natAbs < p := by omega
    simpa using this
  exact Fin.ext (by omega)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `1, t, …, t^{p-1}` is a valuation `p`-basis of
`(𝔽_p((t)), v_t)`. -/
theorem isValuationPBasis_laurentSeries_zmod (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesValuativeRel (ZMod p)
    IsValuationPBasis (K := LaurentSeries (ZMod p)) (p := p) (laurentSeriesPBasis p) := by
  let := laurentSeriesValuativeRel (ZMod p)
  refine isValuationPBasis_of_span_of_distinct_val
    (laurentSeriesPBasis_ne_zero p) (span_pthPowers_laurentSeries_zmod p) ?_
  intro i j c d hc hd heq
  obtain ⟨a, ha⟩ := mem_pthPowers.mp c.2
  obtain ⟨b, hb⟩ := mem_pthPowers.mp d.2
  have ha0 : a ≠ 0 := fun h0 ↦ hc (Subtype.ext (by
    rw [← ha, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
  have hb0 : b ≠ 0 := fun h0 ↦ hd (Subtype.ext (by
    rw [← hb, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
  exact eq_of_valuation_pthPower_mul_laurentSeriesPBasis_eq p ha0 hb0
    (by simpa [ha, hb] using heq)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `𝔽_p((t))` has finite degree of inseparability. -/
theorem finiteDimensional_pthPowers_laurentSeries_zmod (p : ℕ) [Fact p.Prime] :
    FiniteDimensional (pthPowers (LaurentSeries (ZMod p)) p) (LaurentSeries (ZMod p)) := by
  let := laurentSeriesValuativeRel (ZMod p)
  exact finiteDimensional_pthPowers_of_isValuationPBasis
    (isValuationPBasis_laurentSeries_zmod p)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `[𝔽_p((t)) : 𝔽_p((t))^p] = p`. -/
theorem finrank_pthPowers_laurentSeries_zmod (p : ℕ) [Fact p.Prime] :
    Module.finrank (pthPowers (LaurentSeries (ZMod p)) p) (LaurentSeries (ZMod p)) = p := by
  let := laurentSeriesValuativeRel (ZMod p)
  exact finrank_pthPowers_eq_of_isValuationPBasis
    (isValuationPBasis_laurentSeries_zmod p)

/-! ### Perfect hull `𝔽_p((t))^{1/p^∞} = 𝔽_p((t))(t^{1/p^i} | i ∈ ℕ)` -/

/-- **Kuhlmann, §14.2, Corollary 14.11**: inside any perfect extension `Ω` of `𝔽_p((t))`,
the perfect hull `𝔽_p((t))^{1/p^∞}` is generated over `𝔽_p((t))` by a sequence of `p^i`-th
roots `t^{1/p^i}` (`i ∈ ℕ`). -/
theorem perfectClosure_laurentSeries_zmod_eq_adjoin (p : ℕ) [Fact p.Prime]
    {Ω : Type*} [Field Ω] [Algebra (LaurentSeries (ZMod p)) Ω] [PerfectField Ω]
    (r : ℕ → Ω)
    (hr : ∀ i : ℕ, r i ^ (p ^ i) =
      algebraMap (LaurentSeries (ZMod p)) Ω (HahnSeries.single (1 : ℤ) (1 : ZMod p))) :
    perfectClosure (LaurentSeries (ZMod p)) Ω =
      IntermediateField.adjoin (LaurentSeries (ZMod p)) (Set.range r) := by
  let K := LaurentSeries (ZMod p)
  let t : K := HahnSeries.single (1 : ℤ) (1 : ZMod p)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : PerfectRing Ω p := PerfectField.toPerfectRing p
  let A : IntermediateField K Ω := IntermediateField.adjoin K (Set.range r)
  refine le_antisymm ?_ ?_
  · intro x hx
    obtain ⟨n, hxn⟩ :=
      exists_mem_pthRootLevel_of_mem_perfectClosure (K := K) (Ω := Ω) (p := p) hx
    have hlevel : ∀ i : ℕ, pthRootLevel (K := K) (Ω := Ω) (p := p) i ≤ A := by
      intro i
      induction i with
      | zero =>
        rw [pthRootLevel_zero]
        exact bot_le
      | succ i ih =>
        intro y hy
        obtain ⟨f, hf⟩ := hy
        obtain ⟨g, hg⟩ := exists_laurentSeries_decomp p f
        let u : Ω := r (i + 1) ^ (p ^ i)
        have hu : u ^ p = algebraMap K Ω t := by
          rw [← pow_mul, ← pow_succ, hr (i + 1)]
        have hy_pow : (y ^ (p ^ i)) ^ p =
            (∑ j : Fin p, algebraMap K Ω (g j) * u ^ (j : ℕ)) ^ p := by
          rw [← pow_mul, ← pow_succ, ← hf, hg, map_sum, sum_pow_char]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [laurentSeriesPBasis, map_mul, map_pow, map_pow, mul_pow,
            ← pow_mul, mul_comm (j : ℕ) p, pow_mul, hu]
        have hy_eq : y ^ (p ^ i) = ∑ j : Fin p, algebraMap K Ω (g j) * u ^ (j : ℕ) :=
          frobenius_inj Ω p (by rw [frobenius_def, frobenius_def]; exact hy_pow)
        choose z hz using fun j : Fin p ↦
          (bijective_iterateFrobenius Ω p i).2 (algebraMap K Ω (g j))
        have hz_mem : ∀ j : Fin p, z j ∈ A := fun j ↦
          ih ⟨g j, (hz j).symm⟩
        have hr_mem : r (i + 1) ∈ A :=
          IntermediateField.subset_adjoin K (Set.range r) ⟨i + 1, rfl⟩
        have hsum_eq : (∑ j : Fin p, z j * r (i + 1) ^ (j : ℕ)) ^ (p ^ i) = y ^ (p ^ i) := by
          rw [hy_eq, sum_pow_char_pow]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hzj : z j ^ (p ^ i) = algebraMap K Ω (g j) := hz j
          rw [mul_pow, hzj, ← pow_mul, mul_comm (j : ℕ) (p ^ i), pow_mul]
        have hy_sum : y = ∑ j : Fin p, z j * r (i + 1) ^ (j : ℕ) :=
          iterateFrobenius_inj Ω p i
            (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact hsum_eq.symm)
        rw [hy_sum]
        exact sum_mem fun j _ ↦ mul_mem (hz_mem j) (pow_mem hr_mem _)
    exact hlevel n hxn
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact pthRootLevel_le_perfectClosure (K := K) (Ω := Ω) (p := p) i ⟨t, (hr i).symm⟩

/-- **Kuhlmann, §14.2, Corollary 14.11**: inside `AlgebraicClosure (𝔽_p((t)))`, there exists
a sequence of `p^i`-th roots `t^{1/p^i}` generating the perfect hull `𝔽_p((t))^{1/p^∞}`
over `𝔽_p((t))`. -/
theorem exists_perfectClosure_laurentSeries_zmod_eq_adjoin (p : ℕ) [Fact p.Prime] :
    ∃ r : ℕ → AlgebraicClosure (LaurentSeries (ZMod p)),
      (∀ i : ℕ, r i ^ (p ^ i) =
        algebraMap (LaurentSeries (ZMod p)) (AlgebraicClosure (LaurentSeries (ZMod p)))
          (HahnSeries.single (1 : ℤ) (1 : ZMod p))) ∧
      perfectClosure (LaurentSeries (ZMod p)) (AlgebraicClosure (LaurentSeries (ZMod p))) =
        IntermediateField.adjoin (LaurentSeries (ZMod p)) (Set.range r) := by
  let K := LaurentSeries (ZMod p)
  let Ω := AlgebraicClosure K
  have : PerfectRing Ω p :=
    PerfectRing.ofSurjective Ω p fun y ↦
      IsAlgClosed.exists_pow_nat_eq y (Fact.out : p.Prime).pos
  have : PerfectField Ω := PerfectRing.toPerfectField Ω p
  choose r hr using fun i : ℕ ↦
    IsAlgClosed.exists_pow_nat_eq
      (algebraMap K Ω (HahnSeries.single (1 : ℤ) (1 : ZMod p)))
      (pow_pos (Fact.out : p.Prime).pos i)
  exact ⟨r, hr, perfectClosure_laurentSeries_zmod_eq_adjoin p r hr⟩

end ValuativeRel
