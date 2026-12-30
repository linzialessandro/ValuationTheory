/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerValuation
public import ValuationTheory.Tame.ArtinSchreierImmediate

/-!
# Kummer extensions by roots of 1-units (Kuhlmann, §13.5, Lemma 13.21)

For a valued field `(K, v)` of residue characteristic `p > 0` and an element `ϑ` with
`ϑ ^ p = 1 + a` (`v(a) < 1`, additive `v(a) > 0`), we formalize Kuhlmann's Lemma 13.21 in
Mathlib's multiplicative valuation convention:
* `ValuativeRel.kummerValueSet`: `{ v(a - c ^ p) | c ∈ K }` (additive maximal elements correspond
  to multiplicative least elements `IsLeast`).
* `ValuativeRel.kummerOneUnit_case2`: if `v(a - c ^ p) < v(p)` (additive `> v(p)`), then
  `v(1 + c) = 1` and `v((1 + a) / (1 + c) ^ p - 1) < v(p)`.
* `ValuativeRel.kummerOneUnit_max_dichotomy`: a multiplicative least element `v(a - c ^ p) ≥ v(p)`
  either is not a `p`-th power in the value group or has residue of `(a - c ^ p) / d ^ p` not a
  `p`-th power in `𝓀[K]`.
* `ValuativeRel.kummerOneUnit_case1_1`: for henselian `K`, if `v(p) ≤ v(a - c ^ p)` for all `c`
  and `v(a - K ^ p)` has a least element, then `K(ϑ) / K` is defectless and purely wild.
* `ValuativeRel.kummerOneUnit_case1_2`: for henselian `K`, if `v(p) ≤ v(a - c ^ p)` for all `c`
  and `v(a - K ^ p)` has no least element, then `K(ϑ) / K` is immediate and purely wild.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.21).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_21

variable {p : ℕ} [hp : Fact p.Prime]

/-- The set `{ v(a - c ^ p) | c ∈ K }` (Kuhlmann, §13.5, `v(a - K ^ p)`; additive maximal
elements correspond to multiplicative least elements `IsLeast`). -/
def kummerValueSet (p : ℕ) {F : Type*} [Field F] [ValuativeRel F] (a : F) :
    Set (ValueGroupWithZero F) :=
  Set.range fun c : F ↦ valuation F (a - c ^ p)

omit hp in
private theorem valuation_prime_lt_one {F : Type*} [Field F] [ValuativeRel F] [CharP 𝓀[F] p] :
    valuation F (p : F) < 1 := by
  have hpO : (p : F) ∈ 𝒪[F] := by simp
  have hres : IsLocalRing.residue 𝒪[F] ⟨(p : F), hpO⟩ = 0 := by
    rw [show (⟨(p : F), hpO⟩ : 𝒪[F]) = (p : 𝒪[F]) from Subtype.ext (by simp),
      map_natCast, CharP.cast_eq_zero]
  exact (mem_maximalIdeal_iff_valuation_lt_one ⟨(p : F), hpO⟩).mp
    ((IsLocalRing.residue_eq_zero_iff _).mp hres)

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem add_pow_sub_pow_sub_pow {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ p - x ^ p - y ^ p =
      ∑ k ∈ Finset.Ioo 0 p, (p.choose k : R) * x ^ k * y ^ (p - k) := by
  rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self,
    pow_zero, mul_one, add_sub_cancel_right, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hp.out.pos, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_zero, one_mul, Nat.sub_zero, add_sub_cancel_left]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem valuation_choose_mul_le {F : Type*} [Field F] [ValuativeRel F]
    {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    valuation F (p.choose k : F) ≤ valuation F (p : F) := by
  have hnot_fac : ∀ n < p, ¬ p ∣ n.factorial := fun n hn ↦ by
    induction n with
    | zero => exact hp.out.not_dvd_one
    | succ n ih =>
      intro hd; rcases hp.out.dvd_mul.mp (Nat.factorial_succ n ▸ hd) with h1 | h2
      · exact not_le_of_gt hn (Nat.le_of_dvd (Nat.succ_pos n) h1)
      · exact ih (Nat.lt_of_succ_lt hn) h2
  have hdvd : p ∣ p.choose k := by
    have h1 : p ∣ k.factorial * (p - k).factorial * p.choose k := by
      rw [mul_comm, ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkp.le]
      exact Nat.dvd_factorial hp.out.pos le_rfl
    refine (hp.out.dvd_mul.mp h1).resolve_left fun h2 ↦ ?_
    rcases hp.out.dvd_mul.mp h2 with h3 | h3
    · exact hnot_fac k hkp h3
    · exact hnot_fac (p - k) (Nat.sub_lt hp.out.pos hk0) h3
  obtain ⟨m, hm⟩ := hdvd; rw [hm, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right zero_le (by simp [← mem_integer_iff_valuation_le_one])

private theorem valuation_add_pow_sub_pow_sub_pow_lt {F : Type*} [Field F] [ValuativeRel F]
    {x y : F} {γ : ValueGroupWithZero F} (hx : valuation F x < 1) (hy : valuation F y ≤ 1)
    (hγ0 : 0 < γ) (hpγ : valuation F (p : F) ≤ γ) :
    valuation F ((x + y) ^ p - x ^ p - y ^ p) < γ := by
  rw [add_pow_sub_pow_sub_pow (p := p)]
  refine Valuation.map_sum_lt (valuation F) hγ0.ne' fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk; rw [map_mul, map_mul, map_pow, map_pow]
  have hxy : valuation F x ^ k * valuation F y ^ (p - k) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hy))
      (pow_lt_one₀ zero_le hx hk.1.ne')
  rcases eq_or_lt_of_le (zero_le (a := valuation F (p : F))) with hp0 | hp_pos
  · have hc0 : valuation F (p.choose k : F) = 0 :=
      le_antisymm ((valuation_choose_mul_le hk.1 hk.2).trans hp0.symm.le) zero_le
    simpa [hc0] using hγ0
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (valuation_choose_mul_le hk.1 hk.2) zero_le) zero_le) ?_
    rw [mul_assoc]; exact lt_of_lt_of_le ((mul_lt_mul_of_pos_left hxy hp_pos).trans_eq (mul_one _))
      hpγ

omit hp in
private theorem valuation_lt_one_of_pow_lt_one {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x : G} (h : x ^ p < 1) : x < 1 :=
  not_le.mp fun hge ↦ not_lt_of_ge (one_le_pow₀ hge) h

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem valuation_eq_of_pow_eq {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x y : G} (h : x ^ p = y ^ p) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact ((pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).ne h).elim
  · exact heq
  · exact ((pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero).ne' h).elim

omit hp in

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem map_val_lt_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] {x : K}
    (hx : valuation K x < 1) : valuation L (algebraMap K L x) < 1 := by
  rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := L),
    ← map_one (ValuativeExtension.mapValueGroupWithZero K L)]
  exact ValuativeExtension.mapValueGroupWithZero_strictMono hx

omit hp in

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem div_pow_mem_int_of_ne_zero {K : Type*} [Field K] [ValuativeRel K] {b d : K}
    (hb : b ≠ 0) (hd : valuation K (d ^ p) = valuation K b) : b / d ^ p ∈ 𝒪[K] :=
  mem_integer_iff_valuation_le_one.mpr
    (by rw [map_div₀, hd, div_self ((Valuation.ne_zero_iff _).mpr hb)])

/-- **Kuhlmann, §13.5, Lemma 13.21 (case 2)**: for any valued field `(K, v)` of residue
characteristic `p > 0`, if `v(a) < 1` (additive `v(a) > 0`) and `v(a - c ^ p) < v(p)`
(additive `v(a - c ^ p) > v(p)`), then `v(1 + c) = 1` (additive `0`) and
`v((1 + a) / (1 + c) ^ p - 1) < v(p)` (additive `(1 + a)(1 + c)^(-p) ≡ 1 mod p M_K`).
Stated with `1 + c`, as in the proof's computation. -/
theorem kummerOneUnit_case2 {K : Type*} [Field K] [ValuativeRel K] [CharP 𝓀[K] p]
    {a c : K} (ha : valuation K a < 1) (hc : valuation K (a - c ^ p) < valuation K (p : K)) :
    valuation K (1 + c) = 1 ∧ valuation K ((1 + a) / (1 + c) ^ p - 1) < valuation K (p : K) := by
  have hp_pos : 0 < valuation K (p : K) := lt_of_le_of_lt zero_le hc
  have hc_lt : valuation K c < 1 := valuation_lt_one_of_pow_lt_one (p := p) (by
    rw [← map_pow, show c ^ p = a - (a - c ^ p) by ring]
    exact Valuation.map_sub_lt (valuation K) ha (hc.trans (valuation_prime_lt_one (p := p))))
  have h1c : valuation K (1 + c) = 1 := by
    rw [add_comm, Valuation.map_add_eq_of_lt_right (valuation K) (by simpa using hc_lt), map_one]
  have h1c0 : (1 + c) ^ p ≠ 0 :=
    pow_ne_zero p ((Valuation.ne_zero_iff _).mp (h1c.symm ▸ one_ne_zero))
  refine ⟨h1c, ?_⟩
  rw [div_sub_one h1c0, map_div₀, map_pow, h1c, one_pow, div_one,
    show 1 + a - (1 + c) ^ p = (a - c ^ p) - ((c + 1) ^ p - c ^ p - 1 ^ p) by
      rw [one_pow, add_comm c 1]; ring]
  exact Valuation.map_sub_lt (valuation K) hc
    (valuation_add_pow_sub_pow_sub_pow_lt (p := p) hc_lt (by simp) hp_pos le_rfl)

/-- **Kuhlmann, §13.5, Lemma 13.21 (maximal-element dichotomy)**: for any valued field `(K, v)`
of residue characteristic `p > 0`, if `v(a) < 1` (additive `> 0`) and `v(a - c ^ p)` is a
multiplicative least element of `v(a - K ^ p)` (additive: maximal element) with
`v(p) ≤ v(a - c ^ p)` (additive `≤ v(p)`) and `a - c ^ p ≠ 0`, then either
`v(a - c ^ p) ∉ p vK`, or there exists `d ∈ K` with `v(d ^ p) = v(a - c ^ p)` and the residue
of `(a - c ^ p) / d ^ p` is not a `p`-th power in `𝓀[K]`. -/
theorem kummerOneUnit_max_dichotomy {K : Type*} [Field K] [ValuativeRel K] [CharP 𝓀[K] p]
    {a c : K} (ha : valuation K a < 1)
    (hleast : IsLeast (kummerValueSet p a) (valuation K (a - c ^ p)))
    (hle : valuation K (p : K) ≤ valuation K (a - c ^ p)) (hne : a - c ^ p ≠ 0) :
    (¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - c ^ p)) ∨
      ∃ (d : K) (hd : valuation K (d ^ p) = valuation K (a - c ^ p)),
        ¬ ∃ y : 𝓀[K], y ^ p =
          IsLocalRing.residue 𝒪[K] ⟨(a - c ^ p) / d ^ p, div_pow_mem_int_of_ne_zero hne hd⟩ := by
  by_cases h1 : ∃ d : K, valuation K (d ^ p) = valuation K (a - c ^ p)
  · obtain ⟨d, hd⟩ := h1; refine Or.inr ⟨d, hd, fun ⟨y, hy⟩ ↦ ?_⟩
    obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) y
    set c₁ : K := u.1 * d
    have hpos : 0 < valuation K (a - c ^ p) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)
    have hdp0 : d ^ p ≠ 0 := (Valuation.ne_zero_iff _).mp (hd.symm ▸ hpos.ne')
    have hdiff_lt : valuation K ((a - c ^ p) / d ^ p - u.1 ^ p) < 1 := by
      let bO : 𝒪[K] := ⟨(a - c ^ p) / d ^ p, div_pow_mem_int_of_ne_zero hne hd⟩
      exact (mem_maximalIdeal_iff_valuation_lt_one (bO - u ^ p)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, map_pow, hu, ← hy, sub_self]))
    have hsub_lt : valuation K (a - c ^ p - c₁ ^ p) < valuation K (a - c ^ p) := by
      have heq : a - c ^ p - c₁ ^ p = d ^ p * ((a - c ^ p) / d ^ p - u.1 ^ p) := by
        simp only [c₁, mul_pow]; field_simp [hdp0]
      rw [heq, map_mul, hd]; exact (mul_lt_mul_of_pos_left hdiff_lt hpos).trans_eq (mul_one _)
    have hle_a : valuation K (a - c ^ p) ≤ valuation K a := by
      simpa [zero_pow hp.out.ne_zero] using hleast.2 ⟨0, rfl⟩
    have hc_lt : valuation K c < 1 := valuation_lt_one_of_pow_lt_one (p := p) (by
      rw [← map_pow, show c ^ p = a - (a - c ^ p) by ring]
      exact Valuation.map_sub_lt (valuation K) ha (lt_of_le_of_lt hle_a ha))
    have hc₁_lt : valuation K c₁ < 1 := valuation_lt_one_of_pow_lt_one (p := p) (by
      rw [← map_pow, show c₁ ^ p = (a - c ^ p) - (a - c ^ p - c₁ ^ p) by ring]
      exact Valuation.map_sub_lt (valuation K) (lt_of_le_of_lt hle_a ha)
        (hsub_lt.trans (lt_of_le_of_lt hle_a ha)))
    refine not_lt_of_ge (hleast.2 ⟨c + c₁, rfl⟩) ?_
    change valuation K (a - (c + c₁) ^ p) < valuation K (a - c ^ p)
    rw [show a - (c + c₁) ^ p = (a - c ^ p - c₁ ^ p) - ((c + c₁) ^ p - c ^ p - c₁ ^ p) by ring]
    exact Valuation.map_sub_lt (valuation K) hsub_lt
      (valuation_add_pow_sub_pow_sub_pow_lt (p := p) hc_lt hc₁_lt.le hpos hle)
  · exact Or.inl h1

private theorem valuation_sub_one_lt_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharP 𝓀[K] p]
    {a : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a)) (ha : valuation K a < 1) :
    valuation L (ϑ - 1) < 1 := by
  have haL : valuation L (algebraMap K L a) < 1 := map_val_lt_one ha
  have hvϑ : valuation L ϑ = 1 := valuation_eq_of_pow_eq (p := p) (by
    rw [← map_pow, one_pow, hϑ, map_add, map_one, add_comm,
      Valuation.map_add_eq_of_lt_right (valuation L) (by simpa using haL), map_one])
  have hz_le : valuation L (ϑ - 1) ≤ 1 := Valuation.map_sub_le (valuation L) hvϑ.le (by simp)
  have hpL : valuation L (p : L) < 1 := by
    rw [show (p : L) = algebraMap K L (p : K) by simp]
    exact map_val_lt_one (valuation_prime_lt_one (p := p))
  refine valuation_lt_one_of_pow_lt_one (p := p) ?_
  rw [← map_pow, show (ϑ - 1) ^ p = algebraMap K L a - (((ϑ - 1) + 1) ^ p - (ϑ - 1) ^ p - 1 ^ p) by
    rw [sub_add_cancel, hϑ, map_add, map_one, one_pow]; ring]
  refine Valuation.map_sub_lt (valuation L) haL ?_
  rw [add_pow_sub_pow_sub_pow (p := p)]
  refine Valuation.map_sum_lt (valuation L) one_ne_zero fun k hk ↦ ?_
  rw [Finset.mem_Ioo] at hk; rw [map_mul, map_mul, map_pow, map_pow, map_one, one_pow, mul_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hz_le))
    ((valuation_choose_mul_le hk.1 hk.2).trans_lt hpL)

private theorem valuation_sub_one_sub_pow_sub_lt {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharP 𝓀[K] p]
    {a c : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a)) (ha : valuation K a < 1)
    (hle : valuation K (p : K) ≤ valuation K (a - c ^ p)) (hne : a - c ^ p ≠ 0) :
    valuation L ((ϑ - 1 - algebraMap K L c) ^ p - algebraMap K L (a - c ^ p)) <
      valuation L (algebraMap K L (a - c ^ p)) := by
  set z : L := ϑ - 1
  have hz : valuation L z < 1 := valuation_sub_one_lt_one (p := p) hϑ ha
  have hpos : 0 < valuation L (algebraMap K L (a - c ^ p)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K L)).mpr hne))
  have hp_le : valuation L (p : L) ≤ valuation L (algebraMap K L (a - c ^ p)) := by
    rw [show (p : L) = algebraMap K L (p : K) by simp,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := L),
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := L)]
    exact ValuativeExtension.mapValueGroupWithZero_strictMono.monotone hle
  have hpL : valuation L (p : L) < 1 := by
    rw [show (p : L) = algebraMap K L (p : K) by simp]
    exact map_val_lt_one (valuation_prime_lt_one (p := p))
  have hid : (z - algebraMap K L c) ^ p - algebraMap K L (a - c ^ p) =
      -((z + 1) ^ p - z ^ p - 1 ^ p) - (((z - algebraMap K L c) + algebraMap K L c) ^ p -
        (z - algebraMap K L c) ^ p - algebraMap K L c ^ p) := by
    have hz1 : (z + 1) ^ p = 1 + algebraMap K L a := by
      simp only [z, sub_add_cancel, hϑ, map_add, map_one]
    rw [hz1, sub_add_cancel, map_sub, map_pow, one_pow]; ring
  rw [hid]
  refine Valuation.map_sub_lt (valuation L)
    (by rw [Valuation.map_neg]
        exact valuation_add_pow_sub_pow_sub_pow_lt (p := p) hz (by simp) hpos hp_le) ?_
  rcases lt_or_ge (valuation K c) 1 with hc_lt | hc_ge
  · have hcL : valuation L (algebraMap K L c) < 1 := map_val_lt_one hc_lt
    exact valuation_add_pow_sub_pow_sub_pow_lt (p := p)
      (Valuation.map_sub_lt (valuation L) hz hcL) hcL.le hpos hp_le
  · have hcL : 1 ≤ valuation L (algebraMap K L c) := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := L),
        ← map_one (ValuativeExtension.mapValueGroupWithZero K L)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono.monotone hc_ge
    have hac : valuation L (algebraMap K L (a - c ^ p)) = valuation L (algebraMap K L c) ^ p := by
      rw [map_sub, map_pow, Valuation.map_sub_eq_of_lt_right (valuation L)
        (lt_of_lt_of_le (map_val_lt_one ha) (by rw [map_pow]; exact one_le_pow₀ hcL)), map_pow]
    have hzc : valuation L (z - algebraMap K L c) = valuation L (algebraMap K L c) :=
      Valuation.map_sub_eq_of_lt_right (valuation L) (lt_of_lt_of_le hz hcL)
    rw [add_pow_sub_pow_sub_pow (p := p)]
    refine Valuation.map_sum_lt (valuation L) hpos.ne' fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    rw [map_mul, map_mul, map_pow, map_pow, hzc, mul_assoc, ← pow_add,
      Nat.add_sub_of_le hk.2.le, hac]
    exact (mul_lt_mul_of_pos_right ((valuation_choose_mul_le hk.1 hk.2).trans_lt hpL)
      (hac ▸ hpos)).trans_eq (one_mul _)

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem valuation_sub_one_sub_pow_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharP 𝓀[K] p]
    {a c : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L (1 + a)) (ha : valuation K a < 1)
    (hle : valuation K (p : K) ≤ valuation K (a - c ^ p)) (hne : a - c ^ p ≠ 0) :
    valuation L (ϑ - 1 - algebraMap K L c) ^ p =
      ValuativeExtension.mapValueGroupWithZero K L (valuation K (a - c ^ p)) := by
  have hlt := valuation_sub_one_sub_pow_sub_lt (p := p) hϑ ha hle hne
  rw [← map_pow, ValuativeExtension.mapValueGroupWithZero_valuation,
    show (ϑ - 1 - algebraMap K L c) ^ p = algebraMap K L (a - c ^ p) +
      ((ϑ - 1 - algebraMap K L c) ^ p - algebraMap K L (a - c ^ p)) by ring]
  exact Valuation.map_add_eq_of_lt_left (valuation L) hlt

/-- Helper for Kuhlmann Lemma 13.21. -/
theorem ne_zero_and_not_pow_of_case1 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [CharP 𝓀[K] p] {a : K} {ϑ : L}
    (hϑ : ϑ ^ p = algebraMap K L (1 + a)) (hmem : ϑ ∉ (⊥ : IntermediateField K L))
    (ha : valuation K a < 1) (hcase1 : ∀ c : K, valuation K (p : K) ≤ valuation K (a - c ^ p)) :
    (∀ c : K, a - c ^ p ≠ 0) ∧ ¬ ∃ d : K, d ^ p = 1 + a := by
  have hne : ∀ c : K, a - c ^ p ≠ 0 := fun c hc0 ↦ by
    have hpK : (p : K) = 0 :=
      (Valuation.zero_iff _).mp (le_antisymm ((hcase1 c).trans (by rw [hc0, map_zero])) zero_le)
    have : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpK
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hpow0 : (ϑ - algebraMap K L (1 + c)) ^ p = 0 := by
      rw [sub_pow_char, hϑ, map_add, map_one, ← map_pow, add_pow_char, one_pow, map_add, map_one,
        show a = c ^ p from sub_eq_zero.mp hc0]; ring
    exact hmem (IntermediateField.mem_bot.mpr
      ⟨1 + c, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)).symm⟩)
  refine ⟨hne, fun ⟨d, hd⟩ ↦ ?_⟩
  have hvd : valuation K d = 1 := valuation_eq_of_pow_eq (p := p) (by
    rw [← map_pow, one_pow, hd, add_comm,
      Valuation.map_add_eq_of_lt_right (valuation K) (by simpa using ha), map_one])
  have hc_lt : valuation K (d - 1) < 1 := by
    let dO : 𝒪[K] := ⟨d, mem_integer_iff_valuation_le_one.mpr hvd.le⟩
    have hres : (IsLocalRing.residue 𝒪[K] (dO - 1)) ^ p = 0 := by
      rw [map_sub, map_one, sub_pow_char, one_pow, ← map_pow, ← map_one (IsLocalRing.residue 𝒪[K]),
        ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
      change valuation K (d ^ p - 1) < 1; simpa [hd] using ha
    exact (mem_maximalIdeal_iff_valuation_lt_one (dO - 1)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp (eq_zero_of_pow_eq_zero hres))
  have hpos : 0 < valuation K (a - (d - 1) ^ p) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hne (d - 1)))
  have heq : a - (d - 1) ^ p = (d - 1 + 1) ^ p - (d - 1) ^ p - 1 ^ p := by
    rw [sub_add_cancel, hd, one_pow]; ring
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg (valuation K) heq)
    (valuation_add_pow_sub_pow_sub_pow_lt (p := p) hc_lt (by simp) hpos (hcase1 (d - 1))))

private theorem isPurelyInseparable_of_finrank_eq_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] (hf : Module.finrank F E = 1) : IsPurelyInseparable F E := by
  rw [isPurelyInseparable_iff_pow_mem F p]
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hrange : LinearMap.range (Algebra.linearMap F E) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, Module.finrank_self, hf])
  intro x; obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top : x ∈ _)
  exact ⟨0, y, by simpa using hy⟩

private theorem isPurelyInseparable_of_adjoin_pow {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] {r : E} {α : F} (hr : r ^ p = algebraMap F E α)
    (hrf : Module.finrank F F⟮r⟯ = p) (hf : Module.finrank F E = p) :
    IsPurelyInseparable F E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hf ▸ hp.out.pos)
  let M : IntermediateField F E :=
    { carrier := { x : E | x ^ p ∈ (⊥ : IntermediateField F E) }
      mul_mem' := fun hx hy ↦ by
        change (_ * _) ^ p ∈ (⊥ : IntermediateField F E); rw [mul_pow]; exact mul_mem hx hy
      add_mem' := fun hx hy ↦ by
        change (_ + _) ^ p ∈ (⊥ : IntermediateField F E); rw [add_pow_char]; exact add_mem hx hy
      inv_mem' := fun _ hx ↦ by
        change _⁻¹ ^ p ∈ (⊥ : IntermediateField F E); rw [inv_pow]; exact inv_mem hx
      algebraMap_mem' := fun y ↦ by
        change algebraMap F E y ^ p ∈ (⊥ : IntermediateField F E)
        rw [← map_pow]; exact ⟨y ^ p, rfl⟩ }
  have hle : F⟮r⟯ ≤ M := adjoin_simple_le_iff.mpr (by
    change r ^ p ∈ (⊥ : IntermediateField F E); rw [hr]; exact ⟨_, rfl⟩)
  have htop : F⟮r⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [hrf, ← hf]
    exact (LinearEquiv.finrank_eq
      (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv).symm)
  rw [isPurelyInseparable_iff_pow_mem F p]
  intro x; obtain ⟨y, hy⟩ := hle (htop ▸ trivial : x ∈ F⟮r⟯)
  exact ⟨1, y, by simpa [pow_one] using hy⟩

section Henselian

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] [CharP 𝓀[K] p]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, §13.5, Lemma 13.21 (case 1.1)**: for a henselian valued field `(K, v)` of residue
characteristic `p > 0` and `ϑ ∈ K̃ \ K` with `ϑ ^ p = 1 + a`, `v(a) < 1` (additive `v(a) > 0`),
if `v(p) ≤ v(a - c ^ p)` for all `c ∈ K` (additive `v(a - K ^ p) ≤ v(p)`) and `v(a - K ^ p)` has
a multiplicative least element (additive: maximal element), then `(K(ϑ)|K, v)` is defectless and
purely wild. -/
theorem kummerOneUnit_case1_1 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (ha : valuation K a < 1) (hcase1 : ∀ c : K, valuation K (p : K) ≤ valuation K (a - c ^ p))
    (hmax : ∃ γ, IsLeast (kummerValueSet p a) γ) :
    IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  obtain ⟨hne, hnp⟩ := ne_zero_and_not_pow_of_case1 (p := p) hϑ hmem ha hcase1
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_kummer (p := p) hϑ hnp).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  obtain ⟨_, hγ⟩ := hmax; obtain ⟨c, rfl⟩ := hγ.1
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c
  have hϑK : (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) ^ p = algebraMap K K⟮ϑ⟯ (1 + a) :=
    Subtype.ext hϑ
  have hvϑp : valuation K⟮ϑ⟯ ϑ' ^ p =
      ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ (valuation K (a - c ^ p)) :=
    valuation_sub_one_sub_pow_eq (p := p) hϑK ha (hcase1 c) (hne c)
  have hpos : 0 < valuation K (a - c ^ p) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hne c))
  have hϑ'0 : valuation K⟮ϑ⟯ ϑ' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.out.ne_zero] at hvϑp
    exact hpos.ne' ((ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective (hvϑp.symm.trans (map_zero _).symm))
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hringExp : ringExpChar 𝓀[K] = p := by
    rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left hp.out.one_le]
  have hfi : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ ≤ p :=
    hdeg ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  rcases kummerOneUnit_max_dichotomy (p := p) ha hγ (hcase1 c) (hne c) with h1 | ⟨d, hd, h21⟩
  · let u : (ValueGroupWithZero K⟮ϑ⟯)ˣ := Units.mk0 (valuation K⟮ϑ⟯ ϑ') hϑ'0
    let q : ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯ := QuotientGroup.mk u
    have hq_ne : q ≠ 1 := fun hq1 ↦ by
      obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
      obtain ⟨d, hd⟩ := valuation_surjective (K := K) v.1
      refine h1 ⟨d, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
        (B := K⟮ϑ⟯)).injective ?_⟩
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow, map_pow,
        ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
        show ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
        show u.1 = valuation K⟮ϑ⟯ ϑ' from rfl, hvϑp]
    have hqp : q ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      refine ⟨Units.mk0 (valuation K (a - c ^ p)) hpos.ne', Units.ext ?_⟩
      exact hvϑp.symm
    have hord : orderOf q = p := (hp.out.eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one hqp)).resolve_left fun hq1 ↦ hq_ne (orderOf_eq_one_iff.mp hq1)
    have hdvd : p ∣ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := by
      have : Finite (ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯) :=
        ValuativeExtension.finite_valueGroup_quotient (K := K) (L := K⟮ϑ⟯)
      rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card, ← hord]
      exact orderOf_dvd_natCard q
    have he_ge : p ≤ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))) hdvd
    have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = 1 := le_antisymm
      (Nat.le_of_mul_le_mul_left
        ((Nat.mul_le_mul_right _ he_ge).trans hfi |>.trans (by rw [mul_one])) hp.out.pos)
      (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
    have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p :=
      le_antisymm (by simpa [hf] using hfi) he_ge
    have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
        ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 1 := by
      rw [pow_one, ← Subgroup.index_eq_card]; exact he
    exact ⟨(isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K
      K⟮ϑ⟯).mpr (by rw [he, hf, mul_one, hdeg]), ⟨by rw [hringExp]; exact IsPGroup.of_card hcard,
        isPurelyInseparable_of_finrank_eq_one (p := p) hf⟩⟩
  · have hvd : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ d) = valuation K⟮ϑ⟯ ϑ' :=
      valuation_eq_of_pow_eq (p := p) (by
        rw [← map_pow, ← map_pow,
          ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd, hvϑp])
    let uL : K⟮ϑ⟯ := ϑ' / algebraMap K K⟮ϑ⟯ d
    have hvuL : valuation K⟮ϑ⟯ uL = 1 := by rw [map_div₀, hvd, div_self hϑ'0]
    let uO : 𝒪[K⟮ϑ⟯] := ⟨uL, mem_integer_iff_valuation_le_one.mpr hvuL.le⟩
    let bdO : 𝒪[K] := ⟨(a - c ^ p) / d ^ p, div_pow_mem_int_of_ne_zero (hne c) hd⟩
    have hdiff_lt : valuation K⟮ϑ⟯ (uL ^ p - algebraMap K K⟮ϑ⟯ ((a - c ^ p) / d ^ p)) < 1 := by
      have heq : uL ^ p - algebraMap K K⟮ϑ⟯ ((a - c ^ p) / d ^ p) =
          (ϑ' ^ p - algebraMap K K⟮ϑ⟯ (a - c ^ p)) / algebraMap K K⟮ϑ⟯ (d ^ p) := by
        rw [show uL = ϑ' / algebraMap K K⟮ϑ⟯ d from rfl, div_pow, map_div₀, map_pow, ← sub_div]
      have hdp_eq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (d ^ p)) =
          valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (a - c ^ p)) := by
        rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
          ValuativeExtension.mapValueGroupWithZero_valuation]
      have hposL : 0 < valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (a - c ^ p)) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((map_ne_zero (algebraMap K K⟮ϑ⟯)).mpr
          (hne c)))
      rw [heq, map_div₀, hdp_eq, div_eq_mul_inv]
      exact (mul_lt_mul_of_pos_right (valuation_sub_one_sub_pow_sub_lt (p := p) hϑK ha
        (hcase1 c) (hne c)) (inv_pos.mpr hposL)).trans_eq (mul_inv_cancel₀ hposL.ne')
    let r : 𝓀[K⟮ϑ⟯] := IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO
    have hr : r ^ p = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] bdO) := by
      rw [← sub_eq_zero]
      change IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO ^ p -
        IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯]) (IsLocalRing.residue 𝒪[K] bdO) = 0
      rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
      exact hdiff_lt
    have hrf : Module.finrank 𝓀[K] 𝓀[K]⟮r⟯ = p :=
      (finrank_adjoin_eq_prime_of_kummer (p := p) hr h21).1
    have : FiniteDimensional 𝓀[K] 𝓀[K⟮ϑ⟯] :=
      Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
    have hf_ge : p ≤ ValuativeExtension.inertiaDeg K K⟮ϑ⟯ := by
      rw [← hrf]; exact Submodule.finrank_le 𝓀[K]⟮r⟯.toSubalgebra.toSubmodule
    have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = 1 := le_antisymm
      (Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hf_ge).trans hfi |>.trans (by rw [one_mul])) hp.out.pos)
      (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯)))
    have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p :=
      le_antisymm (by simpa [he] using hfi) hf_ge
    have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
        ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 0 := by
      rw [pow_zero, ← Subgroup.index_eq_card]; exact he
    exact ⟨(isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K
      K⟮ϑ⟯).mpr (by rw [he, one_mul, hf, hdeg]), ⟨by rw [hringExp]; exact IsPGroup.of_card hcard,
        isPurelyInseparable_of_adjoin_pow (p := p) hr hrf hf⟩⟩


end Henselian

end Lemma13_21

end ValuativeRel
