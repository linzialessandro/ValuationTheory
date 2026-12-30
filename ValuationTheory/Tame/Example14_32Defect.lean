/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Theta
public import ValuationTheory.Tame.PthRootValuation

/-!
# Example 14.32: unique extension, immediacy, and defect (Kuhlmann, §14.9)

For the dependent Artin–Schreier extension `X^p - X - (η/x)^p` over `K = K₀(x)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377): the composed valuation
extends uniquely, the extension is immediate, and `defect = p`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_32Defect

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

noncomputable local instance (E : IntermediateField K₁ Kbar) : Algebra K₁ E :=
  E.algebra' (R' := K₁)

private theorem example14_32_ratFunc_X_ne_zero (F : Type u) [Field F] :
    (RatFunc.X : RatFunc F) ≠ 0 :=
  fun h0 ↦ WithZero.exp_ne_zero (by rw [← valued_ratFunc_X F, h0, map_zero])

omit [CharP k p] in
/-- For `Y = x * ϑ`, `Y ^ p - x ^ (p - 1) * Y = 1 / t`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_theta_mul_X_pow_eq {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    (algebraMap K₁ Kbar RatFunc.X * ϑ) ^ p -
      algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * (algebraMap K₁ Kbar RatFunc.X * ϑ) =
      algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  have hx0 : algebraMap K₁ Kbar RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).mpr (example14_32_ratFunc_X_ne_zero K₀)
  rw [map_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.out.one_le, mul_pow, ← mul_sub,
    hϑ, ← mul_pow, div_eq_mul_inv, mul_comm η, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul, hη]

omit [CharP k p] in
/-- For any extension `wx` of the `x`-adic valuation on `K₁ = K₀(x)` to `Kbar`,
`wx(x * ϑ) = 1` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_valuation_theta_mul_X_eq_one
    (wx : letI := ratFuncValuativeRel K₀; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := wx.1
    valuation Kbar (algebraMap K₁ Kbar RatFunc.X * ϑ) = 1 := by
  let := ratFuncValuativeRel K₀
  let := wx.1
  have : ValuativeExtension K₁ Kbar := wx.2
  let tInv : K₀ := algebraMap (RatFunc k) K₀ RatFunc.X⁻¹
  have htInv0 : tInv ≠ 0 :=
    (_root_.map_ne_zero _).mpr (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))
  have hv_tInv : valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ tInv)) = 1 := by
    rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
    have h1 : valuation K₁ (algebraMap K₀ K₁ tInv) = 1 := by
      rw [valuation_ratFunc_eq_one_iff K₀, RatFunc.algebraMap_eq_C]
      exact valued_ratFunc_C K₀ htInv0
    rw [h1, map_one]
  have hvX : valuation Kbar (algebraMap K₁ Kbar RatFunc.X) < 1 := by
    rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
      ← map_one (mapValueGroupWithZero K₁ Kbar)]
    exact mapValueGroupWithZero_strictMono (example14_32_valuation_ratFunc_X_lt_one (F := K₀))
  have hvX_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr (example14_32_ratFunc_X_ne_zero K₀)))
  have hvXpow : valuation Kbar (algebraMap K₁ Kbar (RatFunc.X ^ (p - 1))) < 1 := by
    rw [map_pow, map_pow]
    rcases eq_or_lt_of_le hp.out.two_le with hp2 | hp2
    · rw [← hp2]; simpa using hvX
    · exact (pow_lt_self_of_lt_one₀ hvX_pos hvX (by omega)).trans hvX
  let Y : Kbar := algebraMap K₁ Kbar RatFunc.X * ϑ
  change valuation Kbar Y = 1
  have hYeq : Y ^ p - algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y =
      algebraMap K₁ Kbar (algebraMap K₀ K₁ tInv) :=
    example14_32_theta_mul_X_pow_eq hη hϑ
  have hv_lhs : valuation Kbar (Y ^ p - algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y) = 1 := by
    rw [hYeq, hv_tInv]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : valuation Kbar (Y ^ p) < 1 := by
      rw [map_pow]
      rcases eq_or_ne (valuation Kbar Y) 0 with h0 | h0
      · rw [h0, zero_pow hp.out.ne_zero]; exact zero_lt_one
      · exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.mpr h0) hlt hp.out.one_lt).trans hlt
    have h2 : valuation Kbar (algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y) < 1 := by
      rw [map_mul]
      rcases eq_or_ne (valuation Kbar Y) 0 with h0 | h0
      · rw [h0, mul_zero]; exact zero_lt_one
      · exact (mul_lt_mul_of_pos_right hvXpow (zero_lt_iff.mpr h0)).trans (by rwa [one_mul])
    have hlt_lhs :
        valuation Kbar (Y ^ p - algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y) < 1 :=
      (Valuation.map_sub_le (valuation Kbar) (le_max_left _ _) (le_max_right _ _)).trans_lt
        (max_lt h1 h2)
    exact hlt_lhs.ne hv_lhs
  · have hpow_gt : valuation Kbar Y < valuation Kbar (Y ^ p) := by
      rw [map_pow]
      exact lt_self_pow₀ hgt hp.out.one_lt
    have hmul_lt : valuation Kbar (algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y) <
        valuation Kbar Y := by
      rw [map_mul]
      simpa [one_mul] using mul_lt_mul_of_pos_right hvXpow (lt_trans zero_lt_one hgt)
    rw [Valuation.map_sub_eq_of_lt_left (valuation Kbar) (hmul_lt.trans hpow_gt),
      map_pow] at hv_lhs
    exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' hv_lhs

private theorem example14_32_valuation_ratFunc_X_pow_lt_one (F : Type u) [Field F] :
    letI := ratFuncValuativeRel F
    valuation (RatFunc F) (RatFunc.X ^ (p - 1)) < 1 := by
  let := ratFuncValuativeRel F
  have hvX : valuation (RatFunc F) RatFunc.X < 1 := example14_32_valuation_ratFunc_X_lt_one
  have hvX_pos : 0 < valuation (RatFunc F) RatFunc.X :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (example14_32_ratFunc_X_ne_zero F))
  rw [map_pow]
  rcases eq_or_lt_of_le hp.out.two_le with hp2 | hp2
  · rw [← hp2]; simpa using hvX
  · exact (pow_lt_self_of_lt_one₀ hvX_pos hvX (by omega)).trans hvX

omit [CharP k p] in
/-- For any `x`-adic extension `wx` to `Kbar`, `Y = x * ϑ` lies in `𝒪[Kbar]`.
(Kuhlmann, Example 14.32) -/
theorem example14_32_xadic_theta_mul_X_mem_integer
    (wx : letI := ratFuncValuativeRel K₀; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := wx.1
    algebraMap K₁ Kbar RatFunc.X * ϑ ∈ 𝒪[Kbar] := by
  let := wx.1
  exact mem_integer_iff_valuation_le_one.mpr
    (example14_32_valuation_theta_mul_X_eq_one wx hη hϑ).le

omit [CharP k p] in
/-- For any `x`-adic extension `wx` to `Kbar`, `(x * ϑ)⁻¹` lies in `𝒪[Kbar]`.
(Kuhlmann, Example 14.32) -/
theorem example14_32_xadic_inv_theta_mul_X_mem_integer
    (wx : letI := ratFuncValuativeRel K₀; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := wx.1
    (algebraMap K₁ Kbar RatFunc.X * ϑ)⁻¹ ∈ 𝒪[Kbar] := by
  let := wx.1
  rw [mem_integer_iff_valuation_le_one, map_inv₀,
    example14_32_valuation_theta_mul_X_eq_one wx hη hϑ, inv_one]

omit [CharP k p] in
/-- For any `x`-adic extension `wx` to `Kbar`, the residue of `Y = x * ϑ` satisfies
`residue(Y) ^ p = algebraMap 𝓀[K₁] 𝓀[Kbar] (residue (1 / t))`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_residue_theta_mul_X_pow
    (wx : letI := ratFuncValuativeRel K₀; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := ratFuncValuativeRel K₀
    letI := wx.1
    haveI : ValuativeExtension K₁ Kbar := wx.2
    (IsLocalRing.residue 𝒪[Kbar]
      ⟨algebraMap K₁ Kbar RatFunc.X * ϑ,
        example14_32_xadic_theta_mul_X_mem_integer wx hη hϑ⟩) ^ p =
      algebraMap 𝓀[K₁] 𝓀[Kbar] (IsLocalRing.residue 𝒪[K₁]
        ⟨algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹),
          example14_32_ratFunc_algebraMap_mem_integer _⟩) := by
  let := ratFuncValuativeRel K₀
  let := wx.1
  have : ValuativeExtension K₁ Kbar := wx.2
  let Y : Kbar := algebraMap K₁ Kbar RatFunc.X * ϑ
  let YO : 𝒪[Kbar] := ⟨Y, example14_32_xadic_theta_mul_X_mem_integer wx hη hϑ⟩
  let tInvO : 𝒪[K₁] := ⟨algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹),
    example14_32_ratFunc_algebraMap_mem_integer _⟩
  rw [← sub_eq_zero]
  change IsLocalRing.residue 𝒪[Kbar] YO ^ p -
    IsLocalRing.ResidueField.map (algebraMap 𝒪[K₁] 𝒪[Kbar]) (IsLocalRing.residue 𝒪[K₁] tInvO) = 0
  rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
  change valuation Kbar (Y ^ p - algebraMap K₁ Kbar
    (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) < 1
  have hYeq : Y ^ p - algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y =
      algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :=
    example14_32_theta_mul_X_pow_eq hη hϑ
  have hdiff : Y ^ p - algebraMap K₁ Kbar
      (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) =
      algebraMap K₁ Kbar (RatFunc.X ^ (p - 1)) * Y := by
    linear_combination hYeq
  rw [hdiff, map_mul, example14_32_valuation_theta_mul_X_eq_one wx hη hϑ, mul_one,
    ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
    ← map_one (mapValueGroupWithZero K₁ Kbar)]
  exact mapValueGroupWithZero_strictMono (example14_32_valuation_ratFunc_X_pow_lt_one K₀)

/-- The `x`-adic residue of `1 / t ∈ K₀ ⊆ K₁` is not a `p`-th power in `𝓀[K₁]`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_residue_not_pow :
    letI := ratFuncValuativeRel K₀
    ¬ ∃ y : 𝓀[K₁], y ^ p = IsLocalRing.residue 𝒪[K₁]
      ⟨algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹),
        example14_32_ratFunc_algebraMap_mem_integer _⟩ := by
  let := ratFuncValuativeRel K₀
  rintro ⟨y, hy⟩
  let c : K₀ := (residueEquivRatFunc K₀).symm y
  have hcp : c ^ p = algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ := by
    have h1 := congrArg (residueEquivRatFunc K₀).symm hy
    rw [map_pow, ← example14_32_residueEquivRatFunc_apply, RingEquiv.symm_apply_apply] at h1
    exact h1
  have hη₀ : (algebraMap K₀ (AlgebraicClosure K₀) c) ^ p =
      algebraMap K₀ (AlgebraicClosure K₀) (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
    rw [← map_pow, hcp]
  exact not_mem_example14_32Base_of_pow_eq_inv_X hη₀ (IntermediateField.mem_bot.mpr ⟨c, rfl⟩)

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_finrank_adjoin_of_pow_prime {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] {r : E} {α : F} (hr : r ^ p = algebraMap F E α)
    (hnp : ¬ ∃ y : F, y ^ p = α) : Module.finrank F F⟮r⟯ = p := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have haeval : aeval r (X ^ p - C α) = 0 := by simp [hr]
  have hint : IsIntegral F r := ⟨X ^ p - C α, (monic_X_pow p).sub_of_left (by
    rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)), haeval⟩
  have hmap_eq : (X ^ p - C α).map (algebraMap F E) = (X - C r) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hr, map_pow]
  obtain ⟨m, hm_le, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C r).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap F E) (minpoly.dvd F r haeval))
  have heq : (minpoly F r).map (algebraMap F E) = (X - C r) ^ m :=
    (Polynomial.eq_of_monic_of_associated ((monic_X_sub_C r).pow m) ((minpoly.monic hint).map _)
      hassoc.symm).symm
  have hm_eq : m = (minpoly F r).natDegree := by
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
    exact this.symm
  have hm_p : m = p := by
    by_contra hne
    have hcop : Nat.Coprime m p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hm_eq ▸ minpoly.natDegree_pos hint)
        (lt_of_le_of_ne hm_le hne))).symm
    have h0 := congrArg (fun q : E[X] ↦ q.coeff 0) heq
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero ((X - C r) ^ m), eval_pow,
      eval_sub, eval_X, eval_C, zero_sub, neg_pow] at h0
    let c : F := (-1) ^ m * (minpoly F r).coeff 0
    have hc : algebraMap F E c = r ^ m := by
      simp only [c, map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hr0 : r ≠ 0 := fun h0 ↦ hnp ⟨0, (algebraMap F E).injective (by
      rw [map_pow, map_zero, ← hr, h0])⟩
    have hbez := Nat.gcd_eq_gcd_ab m p; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hr_m : r = algebraMap F E (c ^ Nat.gcdA m p * α ^ Nat.gcdB m p) := by
      rw [map_mul, map_zpow₀, map_zpow₀, hc, ← hr, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, ← zpow_add₀ hr0, ← hbez, zpow_one]
    exact hnp ⟨c ^ Nat.gcdA m p * α ^ Nat.gcdB m p,
      (algebraMap F E).injective (by rw [map_pow, ← hr_m, hr])⟩
  rw [IntermediateField.adjoin.finrank hint, ← hm_eq, hm_p]

private noncomputable def example14_32_xadic_comp_extension {ϑ : Kbar}
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯)
    (wL : letI := wxL.1; extensions K₁⟮ϑ⟯ Kbar) :
    letI := ratFuncValuativeRel K₀
    extensions K₁ Kbar :=
  letI := ratFuncValuativeRel K₀
  letI := wL.1
  ⟨wL.1, ⟨fun x y ↦ by
    let := wxL.1
    have : IsScalarTower K₁ K₁⟮ϑ⟯ Kbar := .of_algebraMap_eq fun _ ↦ rfl
    have hwxL : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    have hwL : ValuativeExtension K₁⟮ϑ⟯ Kbar := wL.2
    change algebraMap K₁ Kbar x ≤ᵥ algebraMap K₁ Kbar y ↔ x ≤ᵥ y
    rw [IsScalarTower.algebraMap_apply K₁ K₁⟮ϑ⟯ Kbar x,
      IsScalarTower.algebraMap_apply K₁ K₁⟮ϑ⟯ Kbar y]
    exact (hwL.vle_iff_vle _ _).trans (hwxL.vle_iff_vle _ _)⟩⟩

private theorem example14_32_residueField_map_comp
    {A B C : Type*} [Field A] [Field B] [Field C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeExtension A B] [ValuativeExtension B C] [ValuativeExtension A C] (x : 𝒪[A]) :
    IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C])
      (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] x)) =
      algebraMap 𝓀[A] 𝓀[C] (IsLocalRing.residue 𝒪[A] x) := by
  have hx : algebraMap 𝒪[B] 𝒪[C] (algebraMap 𝒪[A] 𝒪[B] x) = algebraMap 𝒪[A] 𝒪[C] x :=
    Subtype.ext (IsScalarTower.algebraMap_apply A B C x.1).symm
  change IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C])
      (IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B]) (IsLocalRing.residue 𝒪[A] x)) =
    IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[C]) (IsLocalRing.residue 𝒪[A] x)
  exact (congrArg (IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C]))
      (IsLocalRing.ResidueField.map_residue (R := 𝒪[A]) (S := 𝒪[B])
        (algebraMap 𝒪[A] 𝒪[B]) x)).trans
    ((IsLocalRing.ResidueField.map_residue (R := 𝒪[B]) (S := 𝒪[C])
        (algebraMap 𝒪[B] 𝒪[C]) (algebraMap 𝒪[A] 𝒪[B] x)).trans
      ((congrArg (IsLocalRing.residue 𝒪[C]) hx).trans
        (IsLocalRing.ResidueField.map_residue (R := 𝒪[A]) (S := 𝒪[C])
          (algebraMap 𝒪[A] 𝒪[C]) x).symm))

omit [CharP k p] in

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_xadic_theta_mul_X_mem_integer_adjoin {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := wxL.1
    algebraMap K₁ K₁⟮ϑ⟯ RatFunc.X * ⟨ϑ, mem_adjoin_simple_self K₁ ϑ⟩ ∈ 𝒪[K₁⟮ϑ⟯] := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  let wL : extensions K₁⟮ϑ⟯ Kbar := Classical.choice (instNonemptyExtensions K₁⟮ϑ⟯ Kbar)
  let := wL.1
  have : ValuativeExtension K₁⟮ϑ⟯ Kbar := wL.2
  let wx : extensions K₁ Kbar := example14_32_xadic_comp_extension wxL wL
  have hvYL : valuation K₁⟮ϑ⟯
      (algebraMap K₁ K₁⟮ϑ⟯ RatFunc.X * ⟨ϑ, mem_adjoin_simple_self K₁ ϑ⟩) = 1 := by
    apply (mapValueGroupWithZero_strictMono (A := K₁⟮ϑ⟯) (B := Kbar)).injective
    rw [mapValueGroupWithZero_valuation (A := K₁⟮ϑ⟯) (B := Kbar), map_one]
    change valuation Kbar (algebraMap K₁ Kbar RatFunc.X * ϑ) = 1
    exact example14_32_valuation_theta_mul_X_eq_one wx hη hϑ
  exact mem_integer_iff_valuation_le_one.mpr hvYL.le

omit [CharP k p] in

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_xadic_residue_theta_mul_X_pow_adjoin {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    letI := wxL.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    (IsLocalRing.residue 𝒪[K₁⟮ϑ⟯]
      ⟨algebraMap K₁ K₁⟮ϑ⟯ RatFunc.X * ⟨ϑ, mem_adjoin_simple_self K₁ ϑ⟩,
        example14_32_xadic_theta_mul_X_mem_integer_adjoin hη hϑ wxL⟩) ^ p =
      algebraMap 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] (IsLocalRing.residue 𝒪[K₁]
        ⟨algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹),
          example14_32_ratFunc_algebraMap_mem_integer _⟩) := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have : IsScalarTower K₁ K₁⟮ϑ⟯ Kbar := .of_algebraMap_eq fun _ ↦ rfl
  let wL : extensions K₁⟮ϑ⟯ Kbar := Classical.choice (instNonemptyExtensions K₁⟮ϑ⟯ Kbar)
  let := wL.1
  have : ValuativeExtension K₁⟮ϑ⟯ Kbar := wL.2
  let wx : extensions K₁ Kbar := example14_32_xadic_comp_extension wxL wL
  have : ValuativeExtension K₁ Kbar := wx.2
  let YLO : 𝒪[K₁⟮ϑ⟯] := ⟨algebraMap K₁ K₁⟮ϑ⟯ RatFunc.X * ⟨ϑ, mem_adjoin_simple_self K₁ ϑ⟩,
    example14_32_xadic_theta_mul_X_mem_integer_adjoin hη hϑ wxL⟩
  let tInvO : 𝒪[K₁] := ⟨algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹),
    example14_32_ratFunc_algebraMap_mem_integer _⟩
  let f : 𝓀[K₁⟮ϑ⟯] →+* 𝓀[Kbar] :=
    IsLocalRing.ResidueField.map (algebraMap 𝒪[K₁⟮ϑ⟯] 𝒪[Kbar])
  apply f.injective
  let YO : 𝒪[Kbar] := ⟨algebraMap K₁ Kbar RatFunc.X * ϑ,
    example14_32_xadic_theta_mul_X_mem_integer wx hη hϑ⟩
  have hYLO_map : algebraMap 𝒪[K₁⟮ϑ⟯] 𝒪[Kbar] YLO = YO := Subtype.ext rfl
  have hmap_YLO : f (IsLocalRing.residue 𝒪[K₁⟮ϑ⟯] YLO) = IsLocalRing.residue 𝒪[Kbar] YO :=
    (IsLocalRing.ResidueField.map_residue (R := 𝒪[K₁⟮ϑ⟯]) (S := 𝒪[Kbar])
      (algebraMap 𝒪[K₁⟮ϑ⟯] 𝒪[Kbar]) YLO).trans
      (congrArg (IsLocalRing.residue 𝒪[Kbar]) hYLO_map)
  calc f ((IsLocalRing.residue 𝒪[K₁⟮ϑ⟯] YLO) ^ p)
      = (f (IsLocalRing.residue 𝒪[K₁⟮ϑ⟯] YLO)) ^ p := map_pow f _ _
    _ = (IsLocalRing.residue 𝒪[Kbar] YO) ^ p := congrArg (· ^ p) hmap_YLO
    _ = algebraMap 𝓀[K₁] 𝓀[Kbar] (IsLocalRing.residue 𝒪[K₁] tInvO) :=
        example14_32_xadic_residue_theta_mul_X_pow wx hη hϑ
    _ = f (algebraMap 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] (IsLocalRing.residue 𝒪[K₁] tInvO)) :=
        (example14_32_residueField_map_comp (B := K₁⟮ϑ⟯) (C := Kbar) tInvO).symm

/-- For any `x`-adic extension `wxL` to `K₁⟮ϑ⟯`, the inertia degree is `p`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_inertiaDeg_eq {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    letI := wxL.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    inertiaDeg K₁ K₁⟮ϑ⟯ = p := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP 𝓀[K₁] p := charP_residueField_of_charP
  have hdeg : Module.finrank K₁ K₁⟮ϑ⟯ = p := finrank_example14_32_theta hη hϑ
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  let YLO : 𝒪[K₁⟮ϑ⟯] := ⟨algebraMap K₁ K₁⟮ϑ⟯ RatFunc.X * ⟨ϑ, mem_adjoin_simple_self K₁ ϑ⟩,
    example14_32_xadic_theta_mul_X_mem_integer_adjoin hη hϑ wxL⟩
  have hrf : Module.finrank 𝓀[K₁] 𝓀[K₁]⟮IsLocalRing.residue 𝒪[K₁⟮ϑ⟯] YLO⟯ = p :=
    example14_32_finrank_adjoin_of_pow_prime
      (example14_32_xadic_residue_theta_mul_X_pow_adjoin hη hϑ wxL)
      example14_32_xadic_residue_not_pow
  have : FiniteDimensional 𝓀[K₁] 𝓀[K₁⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K₁) (L := K₁⟮ϑ⟯))
  have hge : p ≤ inertiaDeg K₁ K₁⟮ϑ⟯ := by
    rw [← hrf]
    exact Submodule.finrank_le 𝓀[K₁]⟮IsLocalRing.residue 𝒪[K₁⟮ϑ⟯] YLO⟯.toSubalgebra.toSubmodule
  have hle : inertiaDeg K₁ K₁⟮ϑ⟯ ≤ p := by
    have hfi := hdeg ▸ ramificationIdx_mul_inertiaDeg_le_finrank (K := K₁) (L := K₁⟮ϑ⟯)
    have he_pos : 0 < ramificationIdx K₁ K₁⟮ϑ⟯ :=
      Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := K₁) (L := K₁⟮ϑ⟯))
    exact (Nat.le_mul_of_pos_left _ he_pos).trans hfi
  exact le_antisymm hle hge

/-- For any `x`-adic extension `wxL` to `K₁⟮ϑ⟯`, the ramification index is `1`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_ramificationIdx_eq_one {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (wxL : letI := ratFuncValuativeRel K₀; extensions K₁ K₁⟮ϑ⟯) :
    letI := ratFuncValuativeRel K₀
    letI := wxL.1
    haveI : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
    ramificationIdx K₁ K₁⟮ϑ⟯ = 1 := by
  let := ratFuncValuativeRel K₀
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  have hfi := ramificationIdx_mul_inertiaDeg_le_finrank (K := K₁) (L := K₁⟮ϑ⟯)
  rw [example14_32_xadic_inertiaDeg_eq hη hϑ wxL, finrank_example14_32_theta hη hϑ] at hfi
  have he_pos : 0 < ramificationIdx K₁ K₁⟮ϑ⟯ :=
    Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := K₁) (L := K₁⟮ϑ⟯))
  have he_le : ramificationIdx K₁ K₁⟮ϑ⟯ ≤ 1 :=
    Nat.le_of_mul_le_mul_right (by simpa [one_mul] using hfi) hp.out.pos
  omega

/-- The `x`-adic valuation on `K₁ = K₀(x)` extends uniquely to `K₁⟮ϑ⟯`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32_xadic_subsingleton_extensions {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := ratFuncValuativeRel K₀
    Subsingleton (extensions K₁ K₁⟮ϑ⟯) := by
  let := ratFuncValuativeRel K₀
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : FiniteDimensional K₁ K₁⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := K₁) ϑ).isIntegral
  have : IsGalois K₁ K₁⟮ϑ⟯ :=
    isGalois_adjoin_artinSchreier (hϑ.trans (example14_32Theta_rhs_eq hη))
  let wxL : extensions K₁ K₁⟮ϑ⟯ := Classical.choice (instNonemptyExtensions K₁ K₁⟮ϑ⟯)
  let := wxL.1
  have : ValuativeExtension K₁ K₁⟮ϑ⟯ := wxL.2
  have hfi := ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank K₁ K₁⟮ϑ⟯
  rw [example14_32_xadic_ramificationIdx_eq_one hη hϑ wxL,
    example14_32_xadic_inertiaDeg_eq hη hϑ wxL, one_mul,
    finrank_example14_32_theta hη hϑ] at hfi
  have hcard : Nat.card (extensions K₁ K₁⟮ϑ⟯) ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by simpa [mul_one] using hfi) hp.out.pos
  exact Finite.card_le_one_iff_subsingleton.mp hcard

end Example14_32Defect

end ValuativeRel
