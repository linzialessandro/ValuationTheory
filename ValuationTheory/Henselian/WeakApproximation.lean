/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.CoarseningOrder

/-!
# Weak Approximation for two independent valuations

Proves the Weak Approximation Theorem for two non-trivial independent valuations on a field
`K` of arbitrary rank and characteristic (used in Kuhlmann, §9.13, Theorem 9.44).

## Main results

* `ValuativeRel.exists_val_lt_and_one_lt_of_isIndependent`: given two non-trivial independent
  valuations `v₁, v₂` and `γ₁ > 0` in the value group of `v₁`, there exists `x : K` with
  `v₁ x < γ₁` and `1 < v₂ x`.
* `ValuativeRel.exists_val_sub_lt_of_isIndependent`: weak approximation for two non-trivial
  independent valuations `v₁, v₂`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.13, Theorem 9.44.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

private lemma exists_ne_zero_val_lt_one {v : ValuativeRel K} (hv : ¬ IsTrivial v) :
    ∃ c : K, c ≠ 0 ∧ (letI := v; valuation K c < 1) := by
  have hne : (letI := v; 𝒪[K]) ≠ ⊤ := mt (isTrivial_iff_integer_eq_top v).mpr hv
  let := v
  have hex : ∃ y : K, y ∉ 𝒪[K] := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun y _ ↦ h y)
  obtain ⟨y, hy⟩ := hex
  have hgt : 1 < valuation K y :=
    lt_of_not_ge fun hle ↦ hy ((Valuation.mem_integer_iff _ _).mpr hle)
  have hy0 : y ≠ 0 := (valuation K).ne_zero_iff.mp (zero_lt_one.trans hgt).ne'
  refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
  rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans hgt)]
  exact hgt

private lemma vle_one_pow {v : ValuativeRel K} {x : K} (hx : v.vle x 1) (n : ℕ) :
    v.vle (x ^ n) 1 := by
  let := v
  exact (valuation K).vle_one_iff.mpr (by
    rw [map_pow]
    exact pow_le_one₀ zero_le ((valuation K).vle_one_iff.mp hx))

/-- Given two non-trivial independent valuations `v₁, v₂` on `K` and `γ₁ > 0` in the value group
of `v₁`, there exists `x : K` with `v₁ x < γ₁` and `1 < v₂ x`. (Kuhlmann, Theorem 9.44) -/
theorem exists_val_lt_and_one_lt_of_isIndependent {v₁ v₂ : ValuativeRel K}
    (h₁ : ¬ IsTrivial v₁) (h₂ : ¬ IsTrivial v₂) (hind : IsIndependent v₁ v₂)
    (γ₁ : (letI := v₁; ValueGroupWithZero K)) (hγ₁ : 0 < γ₁) :
    ∃ x : K, (letI := v₁; valuation K x < γ₁) ∧ (letI := v₂; 1 < valuation K x) := by
  by_contra h
  have hle : ∀ x : K,
      (letI := v₁; valuation K x < γ₁) → (letI := v₂; valuation K x ≤ 1) := by
    intro x hx
    exact le_of_not_gt fun hgt ↦ h ⟨x, hx, hgt⟩
  have hex_a : ∃ a : K, a ≠ 0 ∧ (letI := v₁; valuation K a < γ₁) := by
    obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_val_lt_one h₁
    let := v₁
    obtain ⟨d, hd⟩ := valuation_surjective (K := K) γ₁
    have hd0 : d ≠ 0 := (valuation K).ne_zero_iff.mp (hd ▸ hγ₁.ne')
    refine ⟨d * c, mul_ne_zero hd0 hc0, ?_⟩
    rw [map_mul, hd]
    have hlt := mul_lt_mul_of_pos_left hc1 hγ₁
    rwa [mul_one] at hlt
  obtain ⟨a, ha0, hva₁⟩ := hex_a
  have hv₂_mul (x : K) (hx : v₁.vle x 1) : (letI := v₂; valuation K (a * x) ≤ 1) := by
    apply hle (a * x)
    let := v₁
    have hxle : valuation K x ≤ 1 := (valuation K).vle_one_iff.mp hx
    calc valuation K (a * x) = valuation K a * valuation K x := map_mul _ _ _
      _ ≤ valuation K a * 1 := mul_le_mul_of_nonneg_left hxle zero_le
      _ = valuation K a := mul_one _
      _ < γ₁ := hva₁
  have hva₂_le : (letI := v₂; valuation K a ≤ 1) := by
    let := v₂
    have hmul := hv₂_mul 1 (v₁.vle_refl 1)
    rwa [mul_one] at hmul
  have hva₂_ne : (letI := v₂; valuation K a ≠ 1) := by
    intro h1
    have h12 : IsCoarsening v₁ v₂ := (isCoarsening_iff_vle_one v₁ v₂).mpr fun x hx ↦ by
      have hmul := hv₂_mul x hx
      let := v₂
      rw [map_mul, h1, one_mul] at hmul
      exact (valuation K).vle_one_iff.mpr hmul
    exact h₂ (hind v₂ h12 (isCoarsening_refl v₂))
  let := v₂
  have hva₂_lt : valuation K a < 1 := lt_of_le_of_ne hva₂_le hva₂_ne
  let u : (ValueGroupWithZero K)ˣ :=
    Units.mk0 (valuation K a⁻¹) ((valuation K).ne_zero_iff.mpr (inv_ne_zero ha0))
  have hu_gt_one : (1 : ValueGroupWithZero K) < u.1 := by
    have hpos : 0 < valuation K a⁻¹ :=
      zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr (inv_ne_zero ha0))
    have hmul : valuation K a * valuation K a⁻¹ < 1 * valuation K a⁻¹ :=
      mul_lt_mul_of_pos_right hva₂_lt hpos
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul] at hmul
    exact hmul
  let C : Subgroup (ValueGroupWithZero K)ˣ :=
    { carrier := { g | ∀ n : ℕ, g.1 ^ n < u.1 ∧ (g⁻¹).1 ^ n < u.1 }
      one_mem' := fun n ↦ by
        rw [inv_one, Units.val_one, one_pow]
        exact ⟨hu_gt_one, hu_gt_one⟩
      inv_mem' := fun {g} hg n ↦ ⟨(hg n).2, by rw [inv_inv]; exact (hg n).1⟩
      mul_mem' := fun {g h} hg hh n ↦ by
        let m : ValueGroupWithZero K := max (max g.1 (g⁻¹).1) (max h.1 (h⁻¹).1)
        have hm_lt (k : ℕ) : m ^ k < u.1 := by
          rcases le_total (max g.1 (g⁻¹).1) (max h.1 (h⁻¹).1) with hgh | hgh
          · rw [show m = max h.1 (h⁻¹).1 from max_eq_right hgh]
            rcases le_total h.1 (h⁻¹).1 with hh' | hh'
            · rw [max_eq_right hh']; exact (hh k).2
            · rw [max_eq_left hh']; exact (hh k).1
          · rw [show m = max g.1 (g⁻¹).1 from max_eq_left hgh]
            rcases le_total g.1 (g⁻¹).1 with hg' | hg'
            · rw [max_eq_right hg']; exact (hg k).2
            · rw [max_eq_left hg']; exact (hg k).1
        have hmul_le {x y : ValueGroupWithZero K} (hx : x ≤ m) (hy : y ≤ m) :
            (x * y) ^ n < u.1 := by
          have hxy : x * y ≤ m * m :=
            (mul_le_mul_of_nonneg_right hx zero_le).trans
              (mul_le_mul_of_nonneg_left hy zero_le)
          calc (x * y) ^ n ≤ (m * m) ^ n := pow_le_pow_left₀ zero_le hxy n
            _ = (m ^ 2) ^ n := by rw [sq]
            _ = m ^ (2 * n) := (pow_mul m 2 n).symm
            _ < u.1 := hm_lt (2 * n)
        refine ⟨?_, ?_⟩
        · rw [Units.val_mul]
          exact hmul_le ((le_max_left _ _).trans (le_max_left _ _))
            ((le_max_left _ _).trans (le_max_right _ _))
        · rw [mul_inv_rev, Units.val_mul]
          exact hmul_le ((le_max_right _ _).trans (le_max_right _ _))
            ((le_max_right _ _).trans (le_max_left _ _)) }
  have h₂w : IsCoarsening v₂ (coarseningByConvexSubgroup C) :=
    isCoarsening_coarseningByConvexSubgroup C
  have hnw : ¬ IsTrivial (coarseningByConvexSubgroup C) := by
    intro htriv
    have hw_vle : (coarseningByConvexSubgroup C).vle a⁻¹ 1 :=
      (mem_integer_iff_vle_one (coarseningByConvexSubgroup C) a⁻¹).mp
        ((isTrivial_iff_integer_eq_top (coarseningByConvexSubgroup C)).mp htriv ▸
          Subring.mem_top a⁻¹)
    rcases hw_vle with h0 | ⟨_, h, hh, hle⟩
    · exact inv_ne_zero ha0 h0
    · rw [map_one, one_mul] at hle
      have h1 := (hh 1).1
      rw [pow_one] at h1
      exact not_lt_of_ge hle h1
  have h₁w : IsCoarsening v₁ (coarseningByConvexSubgroup C) :=
    (isCoarsening_iff_vle_one v₁ (coarseningByConvexSubgroup C)).mpr fun x hx ↦ by
      by_cases hx₂ : valuation K x ≤ 1
      · exact h₂w x 1 ((valuation K).vle_one_iff.mpr hx₂)
      · have hx₂_gt : 1 < valuation K x := lt_of_not_ge hx₂
        have hx0 : x ≠ 0 := (valuation K).ne_zero_iff.mp (zero_lt_one.trans hx₂_gt).ne'
        let g : (ValueGroupWithZero K)ˣ :=
          Units.mk0 (valuation K x) ((valuation K).ne_zero_iff.mpr hx0)
        have hg : g ∈ C := fun n ↦ by
          refine ⟨?_, ?_⟩
          · have hpow_le : valuation K x ^ (n + 1) ≤ u.1 := by
              have hmul := hv₂_mul (x ^ (n + 1)) (vle_one_pow hx (n + 1))
              calc valuation K x ^ (n + 1)
                  = valuation K (a⁻¹ * (a * x ^ (n + 1))) := by
                    rw [inv_mul_cancel_left₀ ha0, map_pow]
                _ = valuation K a⁻¹ * valuation K (a * x ^ (n + 1)) := map_mul _ _ _
                _ ≤ valuation K a⁻¹ * 1 := mul_le_mul_of_nonneg_left hmul zero_le
                _ = u.1 := mul_one _
            have hpow_lt : valuation K x ^ n < valuation K x ^ (n + 1) := by
              rw [pow_succ]
              have hpos : 0 < valuation K x ^ n :=
                zero_lt_iff.mpr (pow_ne_zero n ((valuation K).ne_zero_iff.mpr hx0))
              have hlt := mul_lt_mul_of_pos_left hx₂_gt hpos
              rwa [mul_one] at hlt
            exact hpow_lt.trans_le hpow_le
          · have hginv_le : (g⁻¹).1 ≤ 1 := by
              have hpos : 0 < (g⁻¹).1 := zero_lt_iff.mpr g⁻¹.ne_zero
              have hmul : 1 * (g⁻¹).1 < g.1 * (g⁻¹).1 :=
                mul_lt_mul_of_pos_right hx₂_gt hpos
              rw [one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at hmul
              exact hmul.le
            exact (pow_le_one₀ zero_le hginv_le).trans_lt hu_gt_one
        exact Or.inr ⟨one_ne_zero, g, hg, by rw [map_one, one_mul]; exact le_rfl⟩
  exact hnw (hind (coarseningByConvexSubgroup C) h₁w h₂w)

private def boundRadius (v : ValuativeRel K) (a₁ a₂ : K)
    (γ : (letI := v; ValueGroupWithZero K)) :
    (letI := v; ValueGroupWithZero K) :=
  letI := v
  min 1 (γ * (max 1 (max (valuation K a₁) (valuation K a₂)))⁻¹)

private lemma boundRadius_pos (v : ValuativeRel K) (a₁ a₂ : K)
    {γ : (letI := v; ValueGroupWithZero K)} (hγ : 0 < γ) :
    0 < boundRadius v a₁ a₂ γ := by
  let := v
  have hM_pos : 0 < max (1 : ValueGroupWithZero K) (max (valuation K a₁) (valuation K a₂)) :=
    zero_lt_one.trans_le (le_max_left _ _)
  exact lt_min zero_lt_one (zero_lt_iff.mpr (mul_ne_zero hγ.ne' (inv_ne_zero hM_pos.ne')))

private lemma boundRadius_le_one (v : ValuativeRel K) (a₁ a₂ : K)
    (γ : (letI := v; ValueGroupWithZero K)) :
    boundRadius v a₁ a₂ γ ≤ 1 := by
  let := v
  exact min_le_left _ _

private lemma mul_boundRadius_le (v : ValuativeRel K) (a₁ a₂ : K)
    {γ : (letI := v; ValueGroupWithZero K)} {t : (letI := v; ValueGroupWithZero K)}
    (ht : t < boundRadius v a₁ a₂ γ) :
    (letI := v; valuation K a₁ * t < γ ∧ valuation K a₂ * t < γ) := by
  let := v
  let M : ValueGroupWithZero K := max 1 (max (valuation K a₁) (valuation K a₂))
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hMδ : M * boundRadius v a₁ a₂ γ ≤ γ := by
    calc M * boundRadius v a₁ a₂ γ
        ≤ M * (γ * M⁻¹) := mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le
      _ = γ * (M * M⁻¹) := mul_left_comm _ _ _
      _ = γ := by rw [mul_inv_cancel₀ hM_pos.ne', mul_one]
  have hbound {a : K} (ha : valuation K a ≤ M) : valuation K a * t < γ := by
    calc valuation K a * t
        ≤ M * t := mul_le_mul_of_nonneg_right ha zero_le
      _ < M * boundRadius v a₁ a₂ γ := mul_lt_mul_of_pos_left ht hM_pos
      _ ≤ γ := hMδ
  exact ⟨hbound ((le_max_left _ _).trans (le_max_right _ _)),
    hbound ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- **Weak Approximation** for two non-trivial independent valuations on a field `K`
(used in Kuhlmann, §9.13, Theorem 9.44). -/
theorem exists_val_sub_lt_of_isIndependent {v₁ v₂ : ValuativeRel K}
    (h₁ : ¬ IsTrivial v₁) (h₂ : ¬ IsTrivial v₂) (hind : IsIndependent v₁ v₂)
    (a₁ a₂ : K)
    (γ₁ : (letI := v₁; ValueGroupWithZero K)) (hγ₁ : 0 < γ₁)
    (γ₂ : (letI := v₂; ValueGroupWithZero K)) (hγ₂ : 0 < γ₂) :
    ∃ x : K, (letI := v₁; valuation K (x - a₁) < γ₁) ∧
      (letI := v₂; valuation K (x - a₂) < γ₂) := by
  have hind' : IsIndependent v₂ v₁ := fun w h₂w h₁w ↦ hind w h₁w h₂w
  obtain ⟨x₁, hx₁₁, hx₁₂⟩ := exists_val_lt_and_one_lt_of_isIndependent h₁ h₂ hind
    (boundRadius v₁ a₁ a₂ γ₁) (boundRadius_pos v₁ a₁ a₂ hγ₁)
  obtain ⟨x₂, hx₂₂, hx₂₁⟩ := exists_val_lt_and_one_lt_of_isIndependent h₂ h₁ hind'
    (boundRadius v₂ a₁ a₂ γ₂) (boundRadius_pos v₂ a₁ a₂ hγ₂)
  have hx₁0 : x₁ ≠ 0 := by
    let := v₂
    exact (valuation K).ne_zero_iff.mp (zero_lt_one.trans hx₁₂).ne'
  have hx₂0 : x₂ ≠ 0 := by
    let := v₁
    exact (valuation K).ne_zero_iff.mp (zero_lt_one.trans hx₂₁).ne'
  let z : K := x₁ / x₂
  have hz0 : z ≠ 0 := div_ne_zero hx₁0 hx₂0
  have hz₁ : (letI := v₁; valuation K z < boundRadius v₁ a₁ a₂ γ₁) := by
    let := v₁
    have hinv : (valuation K x₂)⁻¹ < 1 := by
      rw [inv_lt_one₀ (zero_lt_one.trans hx₂₁)]
      exact hx₂₁
    dsimp only [z]
    rw [map_div₀, div_eq_mul_inv]
    calc valuation K x₁ * (valuation K x₂)⁻¹
        ≤ valuation K x₁ * 1 := mul_le_mul_of_nonneg_left hinv.le zero_le
      _ = valuation K x₁ := mul_one _
      _ < boundRadius v₁ a₁ a₂ γ₁ := hx₁₁
  have hz₂_inv : (letI := v₂; (valuation K z)⁻¹ < boundRadius v₂ a₁ a₂ γ₂) := by
    let := v₂
    have hinv : (valuation K x₁)⁻¹ < 1 := by
      rw [inv_lt_one₀ (zero_lt_one.trans hx₁₂)]
      exact hx₁₂
    dsimp only [z]
    rw [← map_inv₀, inv_div, map_div₀, div_eq_mul_inv]
    calc valuation K x₂ * (valuation K x₁)⁻¹
        ≤ valuation K x₂ * 1 := mul_le_mul_of_nonneg_left hinv.le zero_le
      _ = valuation K x₂ := mul_one _
      _ < boundRadius v₂ a₁ a₂ γ₂ := hx₂₂
  have hz₂_gt : (letI := v₂; 1 < valuation K z) := by
    let := v₂
    have hpos : 0 < valuation K z := zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr hz0)
    have hlt : (valuation K z)⁻¹ < 1 := hz₂_inv.trans_le (boundRadius_le_one v₂ a₁ a₂ γ₂)
    have hmul := mul_lt_mul_of_pos_right hlt hpos
    rwa [inv_mul_cancel₀ hpos.ne', one_mul] at hmul
  have h1z₁ : (letI := v₁; valuation K (1 + z) = 1) := by
    let := v₁
    have hlt : valuation K (-z) < valuation K (1 : K) := by
      rw [Valuation.map_neg, map_one]
      exact hz₁.trans_le (boundRadius_le_one v₁ a₁ a₂ γ₁)
    have hsub := Valuation.map_sub_eq_of_lt_left (valuation K) hlt
    rwa [sub_neg_eq_add, map_one] at hsub
  have h1z₂ : (letI := v₂; valuation K (1 + z) = valuation K z) := by
    let := v₂
    have hlt : valuation K (-1 : K) < valuation K z := by
      rw [Valuation.map_neg, map_one]
      exact hz₂_gt
    have hsub := Valuation.map_sub_eq_of_lt_left (valuation K) hlt
    rwa [sub_neg_eq_add, add_comm] at hsub
  have h1z0 : 1 + z ≠ 0 := by
    let := v₁
    exact (valuation K).ne_zero_iff.mp (h1z₁ ▸ one_ne_zero)
  let e₁ : K := (1 + z)⁻¹
  let e₂ : K := z * (1 + z)⁻¹
  have he_sum : e₁ + e₂ = 1 := by
    calc e₁ + e₂ = (1 + z) * (1 + z)⁻¹ := by dsimp only [e₁, e₂]; ring
      _ = 1 := mul_inv_cancel₀ h1z0
  have he₁_sub : e₁ - 1 = -e₂ := by rw [← he_sum]; ring
  have he₂_sub : e₂ - 1 = -e₁ := by rw [← he_sum]; ring
  refine ⟨a₁ * e₁ + a₂ * e₂, ?_, ?_⟩
  · let := v₁
    have he₂₁ : valuation K e₂ < boundRadius v₁ a₁ a₂ γ₁ := by
      dsimp only [e₂]
      rw [map_mul, map_inv₀, h1z₁, inv_one, mul_one]
      exact hz₁
    have he₁_sub₁ : valuation K (e₁ - 1) < boundRadius v₁ a₁ a₂ γ₁ := by
      rw [he₁_sub, Valuation.map_neg]
      exact he₂₁
    have hx_eq : a₁ * e₁ + a₂ * e₂ - a₁ = a₁ * (e₁ - 1) + a₂ * e₂ := by ring
    rw [hx_eq]
    refine ((valuation K).map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_boundRadius_le v₁ a₁ a₂ he₁_sub₁).1
    · rw [map_mul]
      exact (mul_boundRadius_le v₁ a₁ a₂ he₂₁).2
  · let := v₂
    have he₁₂ : valuation K e₁ < boundRadius v₂ a₁ a₂ γ₂ := by
      dsimp only [e₁]
      rw [map_inv₀, h1z₂]
      exact hz₂_inv
    have he₂_sub₂ : valuation K (e₂ - 1) < boundRadius v₂ a₁ a₂ γ₂ := by
      rw [he₂_sub, Valuation.map_neg]
      exact he₁₂
    have hx_eq : a₁ * e₁ + a₂ * e₂ - a₂ = a₁ * e₁ + a₂ * (e₂ - 1) := by ring
    rw [hx_eq]
    refine ((valuation K).map_add _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_boundRadius_le v₂ a₁ a₂ he₁₂).1
    · rw [map_mul]
      exact (mul_boundRadius_le v₂ a₁ a₂ he₂_sub₂).2

end ValuativeRel

end
