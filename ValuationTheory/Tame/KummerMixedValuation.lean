/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerMixed

/-!
# Mixed characteristic Kummer extensions: additivity (13.8) and valuation identity

We establish the additivity estimate (13.8) and the valuation identity
`v(ϑ - 1 - c) ^ p = v(a - c ^ p - p * c)` used in cases 2 and 3 of Kuhlmann §13.5, Lemma 13.22.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.22).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_22

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### Additivity (13.8) and valuation identity for `ϑ - 1 - c` -/

private theorem valuation_tilde_g_lt {F : Type*} [Field F] [ValuativeRel F] [CharZero F]
    [CharP 𝓀[F] p] {z : F} (hz : valuation F z ^ p < valuation F (p : F)) :
    valuation F (∑ i ∈ Finset.Ioo 1 p, (p.choose i : F) * z ^ i) ^ (p - 1) <
      valuation F (p : F) ^ p := by
  have hvp1 : valuation F (p : F) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation F (p : F) := valuation_natCast_prime_pos
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hz1 : valuation F z < 1 := valuation_lt_one_of_pow_lt_one' (hz.trans hvp1)
  have hterm : ∀ i ∈ Finset.Ioo 1 p,
      valuation F ((p.choose i : F) * z ^ i) ^ (p - 1) < valuation F (p : F) ^ p := by
    intro i hi
    rw [Finset.mem_Ioo] at hi
    have hi2 : 2 ≤ i := hi.1
    have hle1 : valuation F ((p.choose i : F) * z ^ i) ≤
        valuation F (p : F) * valuation F z ^ 2 := by
      rw [map_mul, map_pow]
      have hc := valuation_choose_mul_le (p := p) (F := F) (by omega) hi.2
      exact mul_le_mul hc (pow_le_pow_of_le_one zero_le hz1.le hi2) zero_le zero_le
    have hpow : (valuation F ((p.choose i : F) * z ^ i) ^ (p - 1)) ^ p <
        (valuation F (p : F) ^ p) ^ p := by
      calc (valuation F ((p.choose i : F) * z ^ i) ^ (p - 1)) ^ p
          ≤ ((valuation F (p : F) * valuation F z ^ 2) ^ (p - 1)) ^ p :=
            pow_le_pow_left₀ zero_le (pow_le_pow_left₀ zero_le hle1 _) p
        _ = valuation F (p : F) ^ (p * (p - 1)) * (valuation F z ^ p) ^ (2 * (p - 1)) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 1 <;> congr 1 <;> ring
        _ < valuation F (p : F) ^ (p * (p - 1)) * valuation F (p : F) ^ (2 * (p - 1)) :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hz zero_le (by omega)) (pow_pos hvp0 _)
        _ = valuation F (p : F) ^ ((p + 2) * (p - 1)) := by rw [← pow_add]; congr 1; ring
        _ ≤ valuation F (p : F) ^ (p * p) :=
            pow_le_pow_of_le_one zero_le hvp1.le (by
              have h2 := hp.out.two_le
              have h1 : 1 ≤ p := hp.out.one_le
              zify [h1]
              nlinarith)
        _ = (valuation F (p : F) ^ p) ^ p := by rw [← pow_mul]
    by_contra hge; push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge p) hpow
  by_cases hne : (Finset.Ioo 1 p).Nonempty
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.Ioo 1 p)
      (fun i ↦ valuation F ((p.choose i : F) * z ^ i)) hne
    exact (pow_le_pow_left₀ zero_le (Valuation.map_sum_le (valuation F) hmax) (p - 1)).trans_lt
      (hterm i₀ hi₀)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty, map_zero, zero_pow hp1]
    exact pow_pos hvp0 _

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem valuation_add_pow_sub_pow_sub_pow_mixed_lt {F : Type*} [Field F] [ValuativeRel F]
    [CharZero F] [CharP 𝓀[F] p] {x y : F}
    (hx : valuation F x ^ p < valuation F (p : F))
    (hy : valuation F y ^ p < valuation F (p : F)) :
    valuation F ((x + y) ^ p - x ^ p - y ^ p) ^ (p - 1) < valuation F (p : F) ^ p := by
  have hvp1 : valuation F (p : F) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation F (p : F) := valuation_natCast_prime_pos
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  set m := max (valuation F x) (valuation F y)
  have hmp : m ^ p < valuation F (p : F) := by
    dsimp only [m]
    rcases max_choice (valuation F x) (valuation F y) with hm | hm <;> rw [hm]
    · exact hx
    · exact hy
  have hle : valuation F ((x + y) ^ p - x ^ p - y ^ p) ≤ valuation F (p : F) * m ^ p := by
    rw [add_pow_sub_pow_sub_pow (p := p)]
    refine Valuation.map_sum_le (valuation F) fun i hi ↦ ?_
    rw [Finset.mem_Ioo] at hi
    rw [map_mul, map_mul, map_pow, map_pow]
    have hc := valuation_choose_mul_le (p := p) (F := F) hi.1 hi.2
    have hxi : valuation F x ^ i ≤ m ^ i := pow_le_pow_left₀ zero_le (le_max_left _ _) i
    have hyi : valuation F y ^ (p - i) ≤ m ^ (p - i) :=
      pow_le_pow_left₀ zero_le (le_max_right _ _) (p - i)
    calc valuation F (p.choose i : F) * valuation F x ^ i * valuation F y ^ (p - i)
        ≤ valuation F (p : F) * m ^ i * m ^ (p - i) :=
          mul_le_mul (mul_le_mul hc hxi zero_le zero_le) hyi zero_le zero_le
      _ = valuation F (p : F) * m ^ p := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.2.le]
  calc valuation F ((x + y) ^ p - x ^ p - y ^ p) ^ (p - 1)
      ≤ (valuation F (p : F) * m ^ p) ^ (p - 1) := pow_le_pow_left₀ zero_le hle (p - 1)
    _ = valuation F (p : F) ^ (p - 1) * (m ^ p) ^ (p - 1) := mul_pow _ _ _
    _ < valuation F (p : F) ^ (p - 1) * valuation F (p : F) ^ (p - 1) :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hmp zero_le hp1) (pow_pos hvp0 _)
    _ = valuation F (p : F) ^ (2 * (p - 1)) := by rw [← pow_add, two_mul]
    _ ≤ valuation F (p : F) ^ p :=
        pow_le_pow_of_le_one zero_le hvp1.le (by have := hp.out.two_le; omega)

private theorem valuation_mixed_sub_one_pow_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero K] [CharP 𝓀[K] p]
    {a : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a))
    (ha : valuation K a < valuation K (p : K)) :
    valuation L (ϑ - 1) ^ p < valuation L (p : L) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharP 𝓀[L] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective p
  have haL : valuation L (algebraMap K L a) < valuation L (p : L) := by
    have h := ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L) ha
    simpa only [ValuativeExtension.mapValueGroupWithZero_valuation, map_natCast] using h
  have hvp1 : valuation L (p : L) < 1 := valuation_natCast_prime_lt_one
  have hz1 : valuation L (ϑ - 1) < 1 := by
    have hϑ1 : valuation L ϑ = 1 := valuation_eq_of_pow_eq (p := p) (by
      rw [← map_pow, one_pow, hϑ, map_add, map_one, add_comm,
        Valuation.map_add_eq_of_lt_right (valuation L) (by simpa using haL.trans hvp1), map_one])
    let ϑO : 𝒪[L] := ⟨ϑ, mem_integer_iff_valuation_le_one.mpr hϑ1.le⟩
    have hres : (IsLocalRing.residue 𝒪[L] (ϑO - 1)) ^ p = 0 := by
      rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, ← map_one (IsLocalRing.residue 𝒪[L]),
        ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
      change valuation L (ϑ ^ p - 1) < 1
      rw [hϑ, map_add, map_one, add_sub_cancel_left]; exact haL.trans hvp1
    exact (mem_maximalIdeal_iff_valuation_lt_one (ϑO - 1)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hres))
  by_contra hge; push Not at hge
  set z : L := ϑ - 1
  have hge' : valuation L (p : L) ≤ valuation L (z ^ p) := by rwa [map_pow]
  have hpz : valuation L ((p : L) * z) < valuation L (z ^ p) :=
    valuation_mul_lt_pow_of_prime_le hge'
  have hg : valuation L (∑ i ∈ Finset.Ioo 1 p, (p.choose i : L) * z ^ i) < valuation L (z ^ p) := by
    refine Valuation.map_sum_lt (valuation L)
      (lt_of_lt_of_le (valuation_natCast_prime_pos (K := L) (p := p)) hge').ne' fun i hi ↦ ?_
    rw [Finset.mem_Ioo] at hi
    rw [map_mul, map_pow]
    have hc := valuation_choose_mul_le (p := p) (F := L) (by omega) hi.2
    have hzi : valuation L z ^ i ≤ valuation L z :=
      pow_le_of_le_one zero_le hz1.le (by omega)
    exact (mul_le_mul hc hzi zero_le zero_le).trans_lt (by rwa [← map_mul])
  have heq : algebraMap K L a =
      z ^ p + ((∑ i ∈ Finset.Ioo 1 p, (p.choose i : L) * z ^ i) + (p : L) * z) := by
    have h := add_one_pow_eq_kummer (p := p) z
    rw [show z + 1 = ϑ by simp [z], hϑ, map_add, map_one] at h
    linear_combination h
  have hval : valuation L (algebraMap K L a) = valuation L (z ^ p) := by
    rw [heq]
    exact Valuation.map_add_eq_of_lt_left (valuation L)
      (Valuation.map_add_lt (valuation L) hg hpz)
  exact not_lt_of_ge (hval ▸ hge') haL

/-- Key valuation estimate for Kuhlmann §13.5, Lemma 13.22 (via additivity (13.8)):
when `v(p) ^ p < v(a - c ^ p - p * c) ^ (p - 1)`, we have
`v((ϑ - 1 - c) ^ p - (a - c ^ p - p * c)) < v(a - c ^ p - p * c)`. -/
theorem valuation_mixed_sub_one_sub_pow_sub_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero K] [CharP 𝓀[K] p]
    {a c : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a))
    (ha : valuation K a < valuation K (p : K))
    (hlt : valuation K (p : K) ^ p < valuation K (a - c ^ p - (p : K) * c) ^ (p - 1)) :
    valuation L ((ϑ - 1 - algebraMap K L c) ^ p -
        algebraMap K L (a - c ^ p - (p : K) * c)) <
      valuation L (algebraMap K L (a - c ^ p - (p : K) * c)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharP 𝓀[L] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[L]).injective p
  have hvp1 : valuation L (p : L) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation L (p : L) := valuation_natCast_prime_pos
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  set z : L := ϑ - 1
  set cL : L := algebraMap K L c
  set bL : L := algebraMap K L (a - c ^ p - (p : K) * c)
  have hz_lt : valuation L z ^ p < valuation L (p : L) := valuation_mixed_sub_one_pow_lt hϑ ha
  have haL : valuation L (algebraMap K L a) < valuation L (p : L) := by
    have h := ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L) ha
    simpa only [ValuativeExtension.mapValueGroupWithZero_valuation, map_natCast] using h
  have hbL_gt : valuation L (p : L) ^ p < valuation L bL ^ (p - 1) := by
    have h := ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := L) hlt
    simpa only [map_pow, ValuativeExtension.mapValueGroupWithZero_valuation, map_natCast] using h
  have hbL_pos : 0 < valuation L bL := by
    by_contra h0
    have h' : valuation L bL = 0 := le_antisymm (not_lt.mp h0) zero_le
    rw [h', zero_pow hp1] at hbL_gt
    exact not_lt_of_ge zero_le ((pow_pos hvp0 p).trans hbL_gt)
  rcases lt_or_ge (valuation L (cL ^ p)) (valuation L (p : L)) with hc_lt | hc_ge
  · -- Case `v(c) ^ p < v(p)`: use additivity (13.8) for `f(Y) = (Y + 1) ^ p - 1`.
    have hc_lt' : valuation L cL ^ p < valuation L (p : L) := by rwa [map_pow] at hc_lt
    have hzc_lt : valuation L (z - cL) ^ p < valuation L (p : L) := by
      refine (pow_le_pow_left₀ zero_le ((valuation L).map_sub _ _) p).trans_lt ?_
      rcases max_choice (valuation L z) (valuation L cL) with h | h <;> rw [h]
      · exact hz_lt
      · exact hc_lt'
    have hlt_b : ∀ x : L, valuation L x ^ (p - 1) < valuation L (p : L) ^ p →
        valuation L x < valuation L bL := fun x hx ↦ by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge (p - 1)) (hx.trans hbL_gt)
    set gz : L := ∑ i ∈ Finset.Ioo 1 p, (p.choose i : L) * z ^ i
    set δ : L := ((z - cL) + cL) ^ p - (z - cL) ^ p - cL ^ p
    have hgz : valuation L gz < valuation L bL := hlt_b _ (valuation_tilde_g_lt hz_lt)
    have hδ : valuation L δ < valuation L bL :=
      hlt_b _ (valuation_add_pow_sub_pow_sub_pow_mixed_lt hzc_lt hc_lt')
    have h_id : ((z - cL) ^ p + (p : L) * (z - cL)) - bL = -(gz + δ) := by
      have h1 := add_one_pow_eq_kummer (p := p) z
      rw [show z + 1 = ϑ by simp [z], hϑ, map_add, map_one] at h1
      have h2 : ((z - cL) + cL) ^ p = z ^ p := by rw [sub_add_cancel]
      have hb_eq : bL = algebraMap K L a - cL ^ p - (p : L) * cL := by
        simp only [bL, cL, map_sub, map_pow, map_mul, map_natCast]
      dsimp only [gz, δ]
      linear_combination -h1 - h2 - hb_eq
    have hdiff_lt : valuation L (((z - cL) ^ p + (p : L) * (z - cL)) - bL) < valuation L bL := by
      rw [h_id, Valuation.map_neg]
      exact Valuation.map_add_lt (valuation L) hgz hδ
    have hsum_eq : valuation L ((z - cL) ^ p + (p : L) * (z - cL)) = valuation L bL := by
      rw [show (z - cL) ^ p + (p : L) * (z - cL) =
        bL + (((z - cL) ^ p + (p : L) * (z - cL)) - bL) by ring]
      exact Valuation.map_add_eq_of_lt_left (valuation L) hdiff_lt
    have hpzc_lt : valuation L ((p : L) * (z - cL)) < valuation L ((z - cL) ^ p) := by
      by_contra hge; push Not at hge
      have hle_b : valuation L bL ≤ valuation L ((p : L) * (z - cL)) := by
        rw [← hsum_eq]
        exact ((valuation L).map_add _ _).trans (max_le hge le_rfl)
      have hzc_pos : 0 < valuation L (z - cL) := by
        by_contra h0
        have h' : valuation L (z - cL) = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [map_mul, h', mul_zero] at hle_b
        exact not_lt_of_ge hle_b hbL_pos
      have hzc_le : valuation L (z - cL) ^ (p - 1) ≤ valuation L (p : L) := by
        rw [map_mul, map_pow, show valuation L (z - cL) ^ p =
          valuation L (z - cL) ^ (p - 1) * valuation L (z - cL) by
            rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]] at hge
        exact le_of_mul_le_mul_right hge hzc_pos
      have hpzc_pow : valuation L ((p : L) * (z - cL)) ^ (p - 1) ≤ valuation L (p : L) ^ p := by
        rw [map_mul, mul_pow]
        calc valuation L (p : L) ^ (p - 1) * valuation L (z - cL) ^ (p - 1)
            ≤ valuation L (p : L) ^ (p - 1) * valuation L (p : L) :=
              mul_le_mul_of_nonneg_left hzc_le zero_le
          _ = valuation L (p : L) ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      exact not_lt_of_ge ((pow_le_pow_left₀ zero_le hle_b (p - 1)).trans hpzc_pow) hbL_gt
    have hpzc_lt_b : valuation L ((p : L) * (z - cL)) < valuation L bL := by
      rwa [← hsum_eq, Valuation.map_add_eq_of_lt_left (valuation L) hpzc_lt]
    rw [show (z - cL) ^ p - bL = (((z - cL) ^ p + (p : L) * (z - cL)) - bL) - (p : L) * (z - cL)
      by ring]
    exact Valuation.map_sub_lt (valuation L) hdiff_lt hpzc_lt_b
  · -- Case `v(p) ≤ v(c) ^ p`: `v(z) < v(c)` and `v(b) = v(c ^ p)`.
    have hpc : valuation L ((p : L) * cL) < valuation L (cL ^ p) :=
      valuation_mul_lt_pow_of_prime_le hc_ge
    have ha_lt_c : valuation L (algebraMap K L a) < valuation L (cL ^ p) := haL.trans_le hc_ge
    have hb_eq : valuation L bL = valuation L (cL ^ p) := by
      rw [show bL = -(cL ^ p) + (algebraMap K L a - (p : L) * cL) by
        simp only [bL, cL, map_sub, map_pow, map_mul, map_natCast]; ring]
      rw [Valuation.map_add_eq_of_lt_left (valuation L) (by
        rw [Valuation.map_neg]
        exact Valuation.map_sub_lt (valuation L) ha_lt_c hpc), Valuation.map_neg]
    have hzc : valuation L z < valuation L cL := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (hc_ge.trans (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hge p)) hz_lt
    have hcross : valuation L ((z + (-cL)) ^ p - z ^ p - (-cL) ^ p) < valuation L (cL ^ p) := by
      rw [add_pow_sub_pow_sub_pow (p := p)]
      refine Valuation.map_sum_lt (valuation L) (hb_eq ▸ hbL_pos).ne' fun i hi ↦ ?_
      rw [Finset.mem_Ioo] at hi
      rw [map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]
      have hc := valuation_choose_mul_le (p := p) (F := L) hi.1 hi.2
      have hle1 : valuation L (p.choose i : L) ≤ 1 := hc.trans hvp1.le
      have hzi : valuation L z ^ i < valuation L cL ^ i := pow_lt_pow_left₀ hzc zero_le (by omega)
      have hcpos : 0 < valuation L cL := lt_of_le_of_lt zero_le hzc
      calc valuation L (p.choose i : L) * valuation L z ^ i * valuation L cL ^ (p - i)
          ≤ 1 * valuation L z ^ i * valuation L cL ^ (p - i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle1 zero_le) zero_le
        _ < valuation L cL ^ i * valuation L cL ^ (p - i) := by
            rw [one_mul]; exact mul_lt_mul_of_pos_right hzi (pow_pos hcpos _)
        _ = valuation L (cL ^ p) := by rw [← pow_add, Nat.add_sub_of_le hi.2.le, map_pow]
    have hneg : valuation L ((-cL) ^ p + cL ^ p) < valuation L (cL ^ p) := by
      rcases hp.out.eq_two_or_odd with rfl | hodd
      · rw [neg_sq, ← two_mul, map_mul]
        exact (mul_lt_mul_of_pos_right (by simpa using hvp1) (hb_eq ▸ hbL_pos)).trans_eq (one_mul _)
      · rw [(Nat.odd_iff.mpr hodd).neg_pow, neg_add_cancel, map_zero]; exact hb_eq ▸ hbL_pos
    rw [hb_eq, show (z - cL) ^ p - bL =
      (((z + (-cL)) ^ p - z ^ p - (-cL) ^ p) + z ^ p + ((-cL) ^ p + cL ^ p)) -
        (algebraMap K L a - (p : L) * cL) by
      simp only [bL, cL, map_sub, map_pow, map_mul, map_natCast]; ring]
    exact Valuation.map_sub_lt (valuation L)
      (Valuation.map_add_lt (valuation L)
        (Valuation.map_add_lt (valuation L) hcross (by rw [map_pow]; exact hz_lt.trans_le hc_ge))
        hneg)
      (Valuation.map_sub_lt (valuation L) ha_lt_c hpc)

/-- Corollary of `valuation_mixed_sub_one_sub_pow_sub_lt`:
`v(ϑ - 1 - c) ^ p = v(a - c ^ p - p * c)` whenever `v(p) ^ p < v(a - c ^ p - p * c) ^ (p - 1)`.
(Kuhlmann, Lemma 13.22) -/
theorem valuation_mixed_sub_one_sub_pow_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero K] [CharP 𝓀[K] p]
    {a c : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a))
    (ha : valuation K a < valuation K (p : K))
    (hlt : valuation K (p : K) ^ p < valuation K (a - c ^ p - (p : K) * c) ^ (p - 1)) :
    valuation L (ϑ - 1 - algebraMap K L c) ^ p =
      ValuativeExtension.mapValueGroupWithZero K L
        (valuation K (a - c ^ p - (p : K) * c)) := by
  have hlt' := valuation_mixed_sub_one_sub_pow_sub_lt (p := p) hϑ ha hlt
  rw [← map_pow, ValuativeExtension.mapValueGroupWithZero_valuation,
    show (ϑ - 1 - algebraMap K L c) ^ p = algebraMap K L (a - c ^ p - (p : K) * c) +
      ((ϑ - 1 - algebraMap K L c) ^ p - algebraMap K L (a - c ^ p - (p : K) * c)) by ring]
  exact Valuation.map_add_eq_of_lt_left (valuation L) hlt'

/-! ### Case 2: least element strictly above the bound -/

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem ne_zero_of_prime_pow_lt {F : Type*} [Field F] [ValuativeRel F] [CharZero F]
    {x : F} (hlt : valuation F (p : F) ^ p < valuation F x ^ (p - 1)) : x ≠ 0 := by
  intro h0
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  rw [h0, map_zero, zero_pow hp1] at hlt
  exact not_lt_of_ge zero_le ((pow_pos (valuation_natCast_prime_pos (K := F) (p := p)) p).trans hlt)


end Lemma13_22

end ValuativeRel
