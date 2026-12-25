/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierCases
public import ValuationTheory.Tame.ArtinSchreierImmediate
public import ValuationTheory.Tame.AlgebraicallyMaximal
public import ValuationTheory.Tame.FieldComplements

/-!
# Purely wild Artin–Schreier extensions and density (Kuhlmann, §13.1, Lemma 13.6)

For a henselian valued field `(K, v)` of characteristic `p > 0` that admits no purely wild
Artin–Schreier extensions, we prove Kuhlmann's Lemma 13.6:
* the value group `vK` is `p`-divisible;
* if `v` is nontrivial, the residue field `𝓀[K]` is perfect;
* if `v` is nontrivial, `(K, v)` is dense in its perfect hull `(K^{1/p^∞}, v)`.

Note: the nontriviality hypothesis `[Nontrivial (ValueGroupWithZero K)ˣ]` is required for the
residue-field perfectness and density conclusions (for a trivially valued imperfect field of
characteristic `p`, every Artin–Schreier extension is unramified and hence not purely wild).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Lemma 13.6 (pp. 322–323).
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-- A henselian valued field `(K, v)` of characteristic `p > 0` is **closed under purely wild
Artin–Schreier extensions** if every Artin–Schreier extension `K(ϑ) / K` (with
`ϑ ^ p - ϑ = a ∈ K`) that is purely wild is trivial (**Kuhlmann, §13.1, Lemma 13.6** and
**§13.10, Lemma 13.44**). -/
def IsClosedUnderPurelyWildArtinSchreier (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ (a : K) (ϑ : AlgebraicClosure K),
    ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) a → IsPurelyWild K K⟮ϑ⟯ →
      ϑ ∈ (⊥ : IntermediateField K (AlgebraicClosure K))

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [ValuativeRel K] [IsHenselian K] [CharP K p] in
private theorem exists_artinSchreier_root (a : K) :
    ∃ ϑ : K̃, ϑ ^ p - ϑ = algebraMap K K̃ a := by
  have hp : p.Prime := Fact.out
  have hdeg : (artinSchreierPoly p (algebraMap K K̃ a)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero,
      artinSchreierPoly_natDegree]
    exact_mod_cast hp.ne_zero
  obtain ⟨ϑ, hϑ⟩ := IsAlgClosed.exists_root (artinSchreierPoly p (algebraMap K K̃ a)) hdeg
  simp only [Polynomial.IsRoot.def, artinSchreierPoly, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C] at hϑ
  exact ⟨ϑ, sub_eq_zero.mp hϑ⟩

omit [IsHenselian K] in
private theorem exists_one_lt_unit [Nontrivial (ValueGroupWithZero K)ˣ] :
    ∃ γ : (ValueGroupWithZero K)ˣ, 1 < (γ : ValueGroupWithZero K) := by
  obtain ⟨γ, hγ⟩ := exists_ne (1 : (ValueGroupWithZero K)ˣ)
  rcases lt_or_gt_of_ne (show (γ : ValueGroupWithZero K) ≠ 1 from fun h1 ↦ hγ (Units.ext h1))
    with hlt | hgt
  · refine ⟨γ⁻¹, ?_⟩
    have hpos : (0 : ValueGroupWithZero K) < γ.1 := zero_lt_iff.mpr γ.ne_zero
    rw [Units.val_inv_eq_inv_val]
    simpa [mul_inv_cancel₀ γ.ne_zero] using mul_lt_mul_of_pos_right hlt (inv_pos.mpr hpos)
  · exact ⟨γ, hgt⟩

/-- **Kuhlmann, Lemma 13.6** (value-group `p`-divisibility): if a henselian valued field `(K, v)`
of characteristic `p > 0` admits no purely wild Artin–Schreier extensions, then its value group
is `p`-divisible. -/
theorem IsClosedUnderPurelyWildArtinSchreier.exists_pow_eq
    (h : IsClosedUnderPurelyWildArtinSchreier K p) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ p = γ := by
  have hp : p.Prime := Fact.out
  by_contra hno
  push Not at hno
  have hγ1 : γ ≠ 1 := fun h1 ↦ hno 1 (by rw [one_pow, h1])
  obtain ⟨γ', hγ'1, hno'⟩ : ∃ γ' : (ValueGroupWithZero K)ˣ,
      1 < (γ' : ValueGroupWithZero K) ∧ ∀ δ : (ValueGroupWithZero K)ˣ, δ ^ p ≠ γ' := by
    rcases lt_or_gt_of_ne (show (γ : ValueGroupWithZero K) ≠ 1 from fun h1 ↦ hγ1 (Units.ext h1))
      with hlt | hgt
    · have hpos : (0 : ValueGroupWithZero K) < γ.1 := zero_lt_iff.mpr γ.ne_zero
      refine ⟨γ⁻¹, ?_, fun δ hδ ↦ hno δ⁻¹ (by rw [inv_pow, hδ, inv_inv])⟩
      rw [Units.val_inv_eq_inv_val]
      simpa [mul_inv_cancel₀ γ.ne_zero] using mul_lt_mul_of_pos_right hlt (inv_pos.mpr hpos)
    · exact ⟨γ, hgt, hno⟩
  obtain ⟨a, ha⟩ := valuation_surjective (K := K) (γ' : ValueGroupWithZero K)
  obtain ⟨ϑ, hϑ⟩ := exists_artinSchreier_root (p := p) a
  have hmem : ϑ ∉ (⊥ : IntermediateField K K̃) := by
    intro hbot
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have hca : c ^ p - c = a := (algebraMap K K̃).injective (by rw [map_sub, map_pow, hc, hϑ])
    obtain ⟨hc1, hcp⟩ :=
      one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := c) (by rw [hca, ha]; exact hγ'1)
    refine hno' (Units.mk0 (valuation K c) (lt_trans zero_lt_one hc1).ne') (Units.ext ?_)
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hcp, hca, ha]
  have h21 : ¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - ((0 : K) ^ p - 0)) := by
    rintro ⟨d, hd⟩
    rw [zero_pow hp.ne_zero, sub_self, sub_zero, ha, map_pow] at hd
    have hd0 : valuation K d ≠ 0 := fun h0 ↦ γ'.ne_zero (by rw [← hd, h0, zero_pow hp.ne_zero])
    exact hno' (Units.mk0 (valuation K d) hd0) (Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, hd]))
  exact hmem (h a ϑ hϑ (artinSchreier_case2_1 hϑ hmem (c := 0) h21).2.2.2.1)

/-- **Kuhlmann, Lemma 13.6** (residue-field perfectness): if a nontrivially valued henselian field
`(K, v)` of characteristic `p > 0` admits no purely wild Artin–Schreier extensions, then its
residue field `𝓀[K]` is perfect. -/
theorem IsClosedUnderPurelyWildArtinSchreier.perfectField_residueField
    [Nontrivial (ValueGroupWithZero K)ˣ]
    (h : IsClosedUnderPurelyWildArtinSchreier K p) :
    PerfectField 𝓀[K] := by
  have hp : p.Prime := Fact.out
  have : CharP 𝓀[K] p := charP_residueField
  have : ExpChar 𝓀[K] p := .prime hp
  have : PerfectRing 𝓀[K] p := PerfectRing.ofSurjective 𝓀[K] p fun y ↦ by
    by_contra hno
    push Not at hno
    have hno' : ∀ r : 𝓀[K], r ^ p ≠ y := fun r ↦ by simpa [frobenius_def] using hno r
    obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective y
    have hu_val : valuation K (u : K) = 1 := le_antisymm u.2 <| not_lt.mp fun hlt ↦ hno' 0 <| by
      rw [zero_pow hp.ne_zero, ← hu]
      exact ((IsLocalRing.residue_eq_zero_iff u).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one u).mpr hlt)).symm
    obtain ⟨γ, hγ1⟩ := exists_one_lt_unit (K := K)
    obtain ⟨d, hd_val⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
    have hd1 : 1 < valuation K d := hd_val.symm ▸ hγ1
    have hd0 : d ≠ 0 := fun h0 ↦ (lt_trans zero_lt_one hd1).ne' (by rw [h0, map_zero])
    let a : K := (u : K) * d ^ p
    have ha_val : valuation K a = valuation K (d ^ p) := by simp only [a, map_mul, hu_val, one_mul]
    have ha0 : a - ((0 : K) ^ p - 0) = a := by rw [zero_pow hp.ne_zero, sub_self, sub_zero]
    have hb1 : 1 < valuation K (a - ((0 : K) ^ p - 0)) := by
      rw [ha0, ha_val, map_pow]
      exact one_lt_pow₀ hd1 hp.ne_zero
    have hd_eq : valuation K (d ^ p) = valuation K (a - ((0 : K) ^ p - 0)) := by rw [ha0, ha_val]
    obtain ⟨ϑ, hϑ⟩ := exists_artinSchreier_root (p := p) a
    have hmem : ϑ ∉ (⊥ : IntermediateField K K̃) := by
      intro hbot
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
      have hca : c ^ p - c = a := (algebraMap K K̃).injective (by rw [map_sub, map_pow, hc, hϑ])
      obtain ⟨_, hcp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := c)
        (by rw [hca, ← ha0]; exact hb1)
      have hcd_pow : valuation K c ^ p = valuation K d ^ p := by rw [hcp, hca, ha_val, map_pow]
      have hcd : valuation K c = valuation K d := by
        rcases lt_trichotomy (valuation K c) (valuation K d) with hlt | heq | hgt
        · exact ((pow_lt_pow_left₀ hlt zero_le hp.ne_zero).ne hcd_pow).elim
        · exact heq
        · exact ((pow_lt_pow_left₀ hgt zero_le hp.ne_zero).ne' hcd_pow).elim
      have hcd1 : valuation K (c / d) = 1 := by
        rw [map_div₀, hcd, div_self (lt_trans zero_lt_one hd1).ne']
      have hsub_lt : valuation K ((c / d) ^ p - (u : K)) < 1 := by
        have heq : (c / d) ^ p - (u : K) = c / d ^ p := by
          rw [div_pow, show (u : K) = a / d ^ p from
            (mul_div_cancel_right₀ (u : K) (pow_ne_zero p hd0)).symm, ← sub_div,
            show c ^ p - a = c by linear_combination hca]
        rw [heq, map_div₀, map_pow, hcd, div_eq_mul_inv]
        have hpos : 0 < valuation K d ^ p := lt_trans zero_lt_one (one_lt_pow₀ hd1 hp.ne_zero)
        exact (mul_lt_mul_of_pos_right (lt_self_pow₀ hd1 hp.one_lt) (inv_pos.mpr hpos)).trans_eq
          (mul_inv_cancel₀ hpos.ne')
      let cdO : 𝒪[K] := ⟨c / d, mem_integer_iff_valuation_le_one.mpr hcd1.le⟩
      refine hno' (IsLocalRing.residue 𝒪[K] cdO) (sub_eq_zero.mp ?_)
      rw [← hu, ← map_pow, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_iff_valuation_lt_one]
      exact hsub_lt
    have h22 : ¬ ∃ r : 𝓀[K], r ^ p =
        IsLocalRing.residue 𝒪[K]
          ⟨(a - ((0 : K) ^ p - 0)) / d ^ p, div_pow_mem_int hb1 hd_eq⟩ := by
      rintro ⟨r, hr⟩
      have hsub : (⟨(a - ((0 : K) ^ p - 0)) / d ^ p, div_pow_mem_int hb1 hd_eq⟩ : 𝒪[K]) = u := by
        apply Subtype.ext
        change (a - ((0 : K) ^ p - 0)) / d ^ p = (u : K)
        rw [ha0, mul_div_cancel_right₀ (u : K) (pow_ne_zero p hd0)]
      rw [hsub, hu] at hr
      exact hno' r hr
    exact hmem (h a ϑ hϑ (artinSchreier_case2_2 hϑ hmem hb1 hd_eq h22).2.2.1)
  exact PerfectRing.toPerfectField 𝓀[K] p

/-- **Kuhlmann, Lemma 13.6** (density base step): if a nontrivially valued henselian field
`(K, v)` of characteristic `p > 0` admits no purely wild Artin–Schreier extensions, then every
`p`-th root `η ∈ K̃` of an element of `K` can be approximated arbitrarily closely by elements
of `K`. -/
theorem IsClosedUnderPurelyWildArtinSchreier.exists_valuation_sub_lt_of_pow_mem
    [Nontrivial (ValueGroupWithZero K)ˣ]
    (h : IsClosedUnderPurelyWildArtinSchreier K p) {η : K̃}
    (hη : η ^ p ∈ (⊥ : IntermediateField K K̃)) (γ : (ValueGroupWithZero K)ˣ) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∃ c : K, valuation K̃ (η - algebraMap K K̃ c) <
      mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have hp : p.Prime := Fact.out
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  by_cases hη_bot : η ∈ (⊥ : IntermediateField K K̃)
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hη_bot
    refine ⟨c, ?_⟩
    simpa [hc] using mapValueGroupWithZero_strictMono (A := K) (B := K̃)
      (zero_lt_iff.mpr γ.ne_zero)
  obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hη
  have hη0 : η ≠ 0 := fun h0 ↦ hη_bot (h0 ▸ zero_mem _)
  have hd0 : d ≠ 0 := fun h0 ↦ pow_ne_zero p hη0 (by rw [← hd, h0, map_zero])
  let γd : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K d) ((Valuation.ne_zero_iff _).mpr hd0)
  by_contra hno
  push Not at hno
  obtain ⟨t₀, ht₀⟩ := exists_one_lt_unit (K := K)
  let t : (ValueGroupWithZero K)ˣ := t₀⁻¹
  have ht : (t : ValueGroupWithZero K) < 1 := by
    have hpos : (0 : ValueGroupWithZero K) < t₀.1 := lt_trans zero_lt_one ht₀
    rw [Units.val_inv_eq_inv_val]
    simpa [mul_inv_cancel₀ hpos.ne'] using mul_lt_mul_of_pos_right ht₀ (inv_pos.mpr hpos)
  let u₁ : (ValueGroupWithZero K)ˣ := if (1 : ValueGroupWithZero K) ≤ γ.1 then 1 else γ
  let u₂ : (ValueGroupWithZero K)ˣ := γ ^ (p * p) * γd⁻¹
  let u : (ValueGroupWithZero K)ˣ := if u₁.1 ≤ u₂.1 then u₁ else u₂
  let β : (ValueGroupWithZero K)ˣ := u * t
  have hu₁_le_one : u₁.1 ≤ 1 := by
    dsimp only [u₁]; split_ifs with h1 <;> [exact le_rfl; exact le_of_not_ge h1]
  have hu₁_le_γ : u₁.1 ≤ γ.1 := by
    dsimp only [u₁]; split_ifs with h1 <;> [exact h1; exact le_rfl]
  have hu_le_u₁ : u.1 ≤ u₁.1 := by
    dsimp only [u]; split_ifs with h1 <;> [exact le_rfl; exact le_of_not_ge h1]
  have hu_le_u₂ : u.1 ≤ u₂.1 := by
    dsimp only [u]; split_ifs with h1 <;> [exact h1; exact le_rfl]
  have hβ_lt_u : β.1 < u.1 := by
    change u.1 * t.1 < u.1
    simpa [mul_one] using mul_lt_mul_of_pos_left ht (zero_lt_iff.mpr u.ne_zero)
  have hβ_lt_one : β.1 < 1 := hβ_lt_u.trans_le (hu_le_u₁.trans hu₁_le_one)
  have hβ_lt_γ : β.1 < γ.1 := hβ_lt_u.trans_le (hu_le_u₁.trans hu₁_le_γ)
  have hβ_lt_u₂ : β.1 < u₂.1 := hβ_lt_u.trans_le hu_le_u₂
  have hβ_bound : γd.1 * β.1 ^ (p * (p - 1)) < γ.1 ^ (p * p) := by
    have hpow_le : β.1 ^ (p * (p - 1)) ≤ β.1 := by
      have h1 : 1 ≤ p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h1
      rw [hm, pow_add, pow_one]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hβ_lt_one.le)
    calc γd.1 * β.1 ^ (p * (p - 1))
        ≤ γd.1 * β.1 := mul_le_mul_of_nonneg_left hpow_le zero_le
      _ < γd.1 * u₂.1 := mul_lt_mul_of_pos_left hβ_lt_u₂ (zero_lt_iff.mpr γd.ne_zero)
      _ = γ.1 ^ (p * p) := by
        simp only [u₂, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
        rw [mul_left_comm, mul_inv_cancel₀ γd.ne_zero, mul_one]
  obtain ⟨b, hb_val⟩ := valuation_surjective (K := K) β.1
  have hb0 : b ≠ 0 := fun h0 ↦ β.ne_zero (by rw [← hb_val, h0, map_zero])
  let a : K := d / b ^ p
  obtain ⟨ϑ, hϑ⟩ := exists_artinSchreier_root (p := p) a
  let η' : K̃ := η / algebraMap K K̃ b
  have hη'_pow : η' ^ p = algebraMap K K̃ a := by
    simp only [η', a, div_pow, ← hd, map_div₀, map_pow]
  have hvb : valuation K̃ (algebraMap K K̃ b) = mapValueGroupWithZero K K̃ β.1 := by
    rw [← mapValueGroupWithZero_valuation, hb_val]
  have hvb_pos : 0 < mapValueGroupWithZero K K̃ β.1 := by
    rw [← map_zero (mapValueGroupWithZero K K̃)]
    exact mapValueGroupWithZero_strictMono (zero_lt_iff.mpr β.ne_zero)
  let M : ValueGroupWithZero K̃ := mapValueGroupWithZero K K̃ γ.1 / mapValueGroupWithZero K K̃ β.1
  have hM1 : 1 < M := by
    rw [show (1 : ValueGroupWithZero K̃) =
        mapValueGroupWithZero K K̃ β.1 / mapValueGroupWithZero K K̃ β.1 from
      (div_self hvb_pos.ne').symm]
    simp only [M, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mapValueGroupWithZero_strictMono hβ_lt_γ) (inv_pos.mpr hvb_pos)
  have ha_lt : valuation K a < γ.1 ^ (p * p) / β.1 ^ (p * p) := by
    have hpp : p + p * (p - 1) = p * p := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.add_sub_cancel' (Nat.le_mul_self p)]
    have hβpp_pos : (0 : ValueGroupWithZero K) < β.1 ^ (p * p) :=
      pow_pos (zero_lt_iff.mpr β.ne_zero) (p * p)
    have h1 := mul_lt_mul_of_pos_right hβ_bound (inv_pos.mpr hβpp_pos)
    rw [← div_eq_mul_inv, ← div_eq_mul_inv] at h1
    refine lt_of_eq_of_lt ?_ h1
    rw [show valuation K a = γd.1 / β.1 ^ p by simp [a, γd, hb_val], ← hpp, pow_add,
      mul_div_mul_right _ _ (pow_ne_zero _ β.ne_zero)]
  have hη'_lt : valuation K̃ η' < M ^ p := by
    by_contra hge
    push Not at hge
    have hpow := pow_le_pow_left₀ zero_le hge p
    have hlhs : (M ^ p) ^ p = mapValueGroupWithZero K K̃ (γ.1 ^ (p * p) / β.1 ^ (p * p)) := by
      simp only [M, div_pow, ← pow_mul, map_div₀, map_pow]
    have hrhs : valuation K̃ η' ^ p = mapValueGroupWithZero K K̃ (valuation K a) := by
      rw [← map_pow, hη'_pow, ← mapValueGroupWithZero_valuation]
    rw [hlhs, hrhs] at hpow
    exact not_lt_of_ge hpow (mapValueGroupWithZero_strictMono ha_lt)
  have hgt1 : ∀ c : K, 1 < valuation K (a - (c ^ p - c)) := fun c ↦ by
    have hM_le : M ≤ valuation K̃ (η' - algebraMap K K̃ c) := by
      have hbc := hno (b * c)
      have hdiv : η' - algebraMap K K̃ c =
          (η - algebraMap K K̃ (b * c)) / algebraMap K K̃ b := by
        simp only [η', map_mul, sub_div,
          mul_div_cancel_left₀ _ (show algebraMap K K̃ b ≠ 0 by simpa using hb0)]
      rw [hdiv, map_div₀, hvb]
      simp only [M, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hbc zero_le
    have hc_lt :
        valuation K̃ (algebraMap K K̃ c) < valuation K̃ ((η' - algebraMap K K̃ c) ^ p) := by
      rcases le_or_gt (valuation K̃ (algebraMap K K̃ c)) (valuation K̃ η') with hle | hgt
      · rw [map_pow]
        exact (hle.trans_lt hη'_lt).trans_le (pow_le_pow_left₀ zero_le hM_le p)
      · have heq : valuation K̃ (η' - algebraMap K K̃ c) = valuation K̃ (algebraMap K K̃ c) :=
          Valuation.map_sub_eq_of_lt_right (valuation K̃) hgt
        rw [map_pow, heq]
        exact lt_self_pow₀ (hM1.trans_le (heq ▸ hM_le)) hp.one_lt
    have halg : algebraMap K K̃ (a - (c ^ p - c)) =
        (η' - algebraMap K K̃ c) ^ p + algebraMap K K̃ c := by
      rw [sub_pow_char, hη'_pow, map_sub, map_sub, map_pow]; ring
    have hval_eq : valuation K̃ (algebraMap K K̃ (a - (c ^ p - c))) =
        valuation K̃ ((η' - algebraMap K K̃ c) ^ p) := by
      rw [halg, show (η' - algebraMap K K̃ c) ^ p + algebraMap K K̃ c =
          (η' - algebraMap K K̃ c) ^ p - (-algebraMap K K̃ c) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation K̃) (by rwa [Valuation.map_neg])
    have h1_lt : 1 < valuation K̃ (algebraMap K K̃ (a - (c ^ p - c))) := by
      rw [hval_eq, map_pow]
      exact (one_lt_pow₀ hM1 hp.ne_zero).trans_le (pow_le_pow_left₀ zero_le hM_le p)
    exact (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt.mp
      (by rwa [map_one, mapValueGroupWithZero_valuation])
  have hmem : ϑ ∉ (⊥ : IntermediateField K K̃) := by
    intro hbot
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have h0 : a - (c ^ p - c) = 0 := (algebraMap K K̃).injective (by
      rw [map_sub, map_sub, map_pow, hc, hϑ, sub_self, map_zero])
    have h1 := hgt1 c
    rw [h0, map_zero] at h1
    exact not_lt_of_ge zero_le_one h1
  have hpw : IsPurelyWild K K⟮ϑ⟯ := by
    by_cases hleast : ∃ g, IsLeast (artinSchreierValueSet p a) g
    · obtain ⟨g, hg⟩ := hleast
      obtain ⟨c, rfl⟩ := hg.1
      exact (artinSchreier_case2 hϑ hmem ⟨_, hg, hgt1 c⟩).2
    · exact (artinSchreier_case3 hϑ hmem hleast).2
  exact hmem (h a ϑ hϑ hpw)

/-- **Kuhlmann, Lemma 13.6** (density in the perfect hull): if a nontrivially valued henselian
field `(K, v)` of characteristic `p > 0` admits no purely wild Artin–Schreier extensions, then
`(K, v)` is dense in its perfect hull `(K^{1/p^∞}, v)`. -/
theorem IsClosedUnderPurelyWildArtinSchreier.dense_in_perfectHull
    [Nontrivial (ValueGroupWithZero K)ˣ]
    (h : IsClosedUnderPurelyWildArtinSchreier K p) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∀ x ∈ perfectHull (⊥ : IntermediateField K K̃), ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ c : K, valuation K̃ (x - algebraMap K K̃ c) <
        mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  have hp : p.Prime := Fact.out
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : ExpChar K p := .prime hp
  have hq : ringExpChar K = p := ringExpChar.eq K p
  intro x hx γ
  obtain ⟨n, hn⟩ := mem_perfectHull_iff.mp hx
  rw [hq] at hn
  clear hx
  induction n generalizing x γ with
  | zero =>
    rw [pow_zero, pow_one] at hn
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hn
    refine ⟨c, ?_⟩
    simpa [hc] using mapValueGroupWithZero_strictMono (A := K) (B := K̃)
      (zero_lt_iff.mpr γ.ne_zero)
  | succ n ih =>
    have hxp : (x ^ p) ^ p ^ n ∈ (⊥ : IntermediateField K K̃) := by
      rwa [← pow_mul, ← pow_succ']
    obtain ⟨d, hd⟩ := ih (x ^ p) (γ ^ p) hxp
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ d) hp.pos
    have hxη : valuation K̃ (x - η) < mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
      by_contra hge
      push Not at hge
      have hpow := pow_le_pow_left₀ zero_le hge p
      rw [← map_pow, ← map_pow, sub_pow_char, hη] at hpow
      rw [Units.val_pow_eq_pow_val] at hd
      exact not_lt_of_ge hpow hd
    obtain ⟨c, hc⟩ :=
      h.exists_valuation_sub_lt_of_pow_mem (IntermediateField.mem_bot.mpr ⟨d, hη.symm⟩) γ
    refine ⟨c, ?_⟩
    rw [show x - algebraMap K K̃ c = (x - η) + (η - algebraMap K K̃ c) by ring]
    exact lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K̃) _ _) (max_lt hxη hc)

end ValuativeRel
