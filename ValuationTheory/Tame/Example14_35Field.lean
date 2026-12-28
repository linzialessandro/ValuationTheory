/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35General
public import ValuationTheory.Tame.Example14_35Tower
public import ValuationTheory.Tame.Example14_34Field

/-!
# Example 14.35: divisible value group, residue field, and `IsPurelyWildField` (Kuhlmann, §14.9)

Proves the structural properties of `K = example14_35Field k p = k(t)^r(a_i | i ∈ ℕ)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.35** (p. 379):

* `ValuativeRel.valueGroup_example14_35Field_divisible` : `vK` is divisible.
* `ValuativeRel.isAlgClosed_residueField_example14_35Field` : `𝓀[K]` is algebraically closed
  when `k` is algebraically closed.
* `ValuativeRel.isPurelyWildField_example14_35Field` : `K` is equal to its absolute
  ramification field (`IsPurelyWildField K`).
* `ValuativeRel.isRankLeOne_example14_35Field` : `K` has rank at most one.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_35Field

private theorem example14_35_divisible_coprime (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {q : ℕ} (hq_pos : 0 < q) (hq_cop : Nat.Coprime q p)
    (γ : letI := example14_35FieldValuativeRel k p
      (ValueGroupWithZero (example14_35Field k p))ˣ) :
    letI := example14_35FieldValuativeRel k p
    ∃ δ : (ValueGroupWithZero (example14_35Field k p))ˣ, δ ^ q = γ := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H
  let R := example14_35RamField k
  let K := example14_35Field k p
  let := example14_35RamFieldValuativeRel k
  let := example14_35FieldValuativeRel k p
  have hRK : R ≤ example14_35FieldSub k p := le_iSup (example14_35Level k p) 0
  let : Algebra R K := RingHom.toAlgebra (IntermediateField.inclusion hRK).toRingHom
  have : ValuativeExtension R K := ⟨fun a b ↦ by
    exact (@comap_vle_iff (example14_35FieldSub k p) Kbar _ _ _
      (algebraMap (example14_35FieldSub k p) Kbar) (algebraMap R K a) (algebraMap R K b)).trans
      (@comap_vle_iff R Kbar _ _ _ (algebraMap R Kbar) a b).symm⟩
  obtain ⟨x, hx⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  obtain ⟨n, hn⟩ := exists_mem_example14_35Level k p x
  obtain ⟨y, hy⟩ := valuation_pow_mem_ramField_of_mem_level k p n hn
  change valuation K x ^ (p ^ n) = valuation K (algebraMap R K y) at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, hx, ← Units.val_pow_eq_pow_val] at hy
    exact (γ ^ (p ^ n)).ne_zero hy
  let u : (ValueGroupWithZero R)ˣ := Units.mk0 (valuation R y) ((valuation R).ne_zero_iff.mpr hy0)
  let ι : (ValueGroupWithZero R)ˣ →* (ValueGroupWithZero K)ˣ :=
    Units.map (mapValueGroupWithZero R K).toMonoidHom
  have hιu : ι u = γ ^ (p ^ n) := Units.ext <| by
    rw [Units.val_pow_eq_pow_val]
    change mapValueGroupWithZero R K (valuation R y) = γ.1 ^ (p ^ n)
    rw [mapValueGroupWithZero_valuation, ← hy, hx]
  obtain ⟨δ₀, hδ₀⟩ := example14_35RamField_isPPrimeDivisible k p u hq_pos hq_cop
  have hδ₀K : (ι δ₀) ^ q = γ ^ (p ^ n) := by rw [← map_pow, hδ₀, hιu]
  let a : ℤ := Nat.gcdA q (p ^ n)
  let b : ℤ := Nat.gcdB q (p ^ n)
  have hbez : (q : ℤ) * a + ((p ^ n : ℕ) : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab q (p ^ n)
    rw [(hq_cop.pow_right n).gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  refine ⟨γ ^ a * (ι δ₀) ^ b, ?_⟩
  rw [mul_pow, ← zpow_natCast (γ ^ a), ← zpow_natCast ((ι δ₀) ^ b), ← zpow_mul, ← zpow_mul,
    mul_comm a (q : ℤ), mul_comm b (q : ℤ), zpow_mul (ι δ₀) (q : ℤ) b, zpow_natCast, hδ₀K,
    ← zpow_natCast, ← zpow_mul, ← zpow_add, hbez, zpow_one]

private theorem example14_35_divisible_prime (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p]
    (γ : letI := example14_35FieldValuativeRel k p
      (ValueGroupWithZero (example14_35Field k p))ˣ) :
    letI := example14_35FieldValuativeRel k p
    ∃ δ : (ValueGroupWithZero (example14_35Field k p))ˣ, δ ^ p = γ := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  let Kbar := AlgebraicClosure H
  let := absoluteValuativeRel H
  let R := example14_35RamField k
  let K := example14_35Field k p
  let : Algebra (RatFunc k) R := R.algebra' (R' := RatFunc k)
  let := example14_35RamFieldValuativeRel k
  let := example14_35FieldValuativeRel k p
  have hRK : R ≤ example14_35FieldSub k p := le_iSup (example14_35Level k p) 0
  let : Algebra R K := RingHom.toAlgebra (IntermediateField.inclusion hRK).toRingHom
  have : IsScalarTower (RatFunc k) R K := .of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have : ValuativeExtension R K := ⟨fun a b ↦ by
    exact (@comap_vle_iff (example14_35FieldSub k p) Kbar _ _ _
      (algebraMap (example14_35FieldSub k p) Kbar) (algebraMap R K a) (algebraMap R K b)).trans
      (@comap_vle_iff R Kbar _ _ _ (algebraMap R Kbar) a b).symm⟩
  have := valuativeExtension_ratFunc_example14_35Field k p
  obtain ⟨x, hx⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  obtain ⟨n, hn⟩ := exists_mem_example14_35Level k p x
  obtain ⟨y, hy⟩ := valuation_pow_mem_ramField_of_mem_level k p n hn
  change valuation K x ^ (p ^ n) = valuation K (algebraMap R K y) at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, hx, ← Units.val_pow_eq_pow_val] at hy
    exact (γ ^ (p ^ n)).ne_zero hy
  obtain ⟨m, hm_pos, hm_cop, r, hr⟩ := example14_35RamField_val_pPrime_pow k p y hy0
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hr
    exact pow_ne_zero m ((valuation R).ne_zero_iff.mpr hy0) hr
  have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  obtain ⟨s, hs⟩ : ∃ s : ℤ, v r = WithZero.exp s := by
    cases h : v r with
    | zero => exact ((v.ne_zero_iff.mpr hr0) h).elim
    | coe a => exact ⟨Multiplicative.toAdd a, rfl⟩
  have hexp_nat (j : ℕ) : WithZero.exp (1 : ℤ) ^ j = WithZero.exp (j : ℤ) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ, ih, ← WithZero.exp_add, Nat.cast_succ]) j
  have hexp_int (z : ℤ) : WithZero.exp (1 : ℤ) ^ z = WithZero.exp z := by
    cases z with
    | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hexp_nat j
    | negSucc j =>
      rw [zpow_negSucc, hexp_nat (j + 1)]
      refine mul_left_cancel₀ (WithZero.exp_ne_zero (a := ((j + 1 : ℕ) : ℤ))) ?_
      rw [mul_inv_cancel₀ WithZero.exp_ne_zero, ← WithZero.exp_add,
        show ((j + 1 : ℕ) : ℤ) + Int.negSucc j = 0 by omega]
      simp
  have hr_val : valuation (RatFunc k) r = valuation (RatFunc k) (RatFunc.X⁻¹ ^ s) := by
    have hv : v r = v (RatFunc.X⁻¹ ^ s) := by
      rw [map_zpow₀, valued_ratFunc_X_inv k, hexp_int, ← hs]
    exact le_antisymm
      ((valuation (RatFunc k)).vle_iff_le.mp (v.vle_iff_le.mpr hv.le))
      ((valuation (RatFunc k)).vle_iff_le.mp (v.vle_iff_le.mpr hv.ge))
  have hrK : valuation K (algebraMap (RatFunc k) K r) =
      valuation K (algebraMap (RatFunc k) K RatFunc.X⁻¹) ^ s := by
    have h1 := congrArg (mapValueGroupWithZero (RatFunc k) K) hr_val
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_zpow₀, map_zpow₀] at h1
    exact h1
  have hval_zpow (u : (ValueGroupWithZero K)ˣ) (z : ℤ) :
      (u ^ z : (ValueGroupWithZero K)ˣ).1 = u.1 ^ z := by
    cases z with
    | ofNat j => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    | negSucc j =>
      rw [zpow_negSucc, zpow_negSucc]
      refine mul_left_cancel₀ (pow_ne_zero (j + 1) u.ne_zero) ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Units.val_pow_eq_pow_val, mul_inv_cancel₀ (pow_ne_zero (j + 1) u.ne_zero)]
  have hvXinvR0 : valuation R (algebraMap (RatFunc k) R RatFunc.X⁻¹) ≠ 0 :=
    (lt_trans zero_lt_one (example14_35RamField_inv_X_val_props k p).1).ne'
  let vXinvR : (ValueGroupWithZero R)ˣ := Units.mk0 _ hvXinvR0
  let ι : (ValueGroupWithZero R)ˣ →* (ValueGroupWithZero K)ˣ :=
    Units.map (mapValueGroupWithZero R K).toMonoidHom
  let vXinv : (ValueGroupWithZero K)ˣ := ι vXinvR
  have hvXinv_val : vXinv.1 = valuation K (algebraMap (RatFunc k) K RatFunc.X⁻¹) := by
    change mapValueGroupWithZero R K (valuation R (algebraMap (RatFunc k) R RatFunc.X⁻¹)) = _
    rw [mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply (RatFunc k) R K]
  have hγ_pow : γ ^ (m * p ^ n) = vXinv ^ s := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, hval_zpow, hvXinv_val, mul_comm m (p ^ n), pow_mul, ← hx, hy,
      ← mapValueGroupWithZero_valuation (A := R) (B := K), ← map_pow, hr,
      mapValueGroupWithZero_valuation, ← IsScalarTower.algebraMap_apply (RatFunc k) R K, hrK]
  have hv_an_props := valuation_example14_35SeqInField_pow k p n
  let v_an : (ValueGroupWithZero K)ˣ := Units.mk0 _ (lt_trans zero_lt_one hv_an_props.1).ne'
  have hv_an_pow : v_an ^ (p ^ (n + 1)) = vXinv := Units.ext <| by
    rw [Units.val_pow_eq_pow_val, hvXinv_val]
    exact hv_an_props.2
  obtain ⟨δ₀, hδ₀⟩ := example14_35RamField_isPPrimeDivisible k p vXinvR hm_pos hm_cop
  have hδ₀K : (ι δ₀) ^ m = vXinv := by rw [← map_pow, hδ₀]
  let a : ℤ := Nat.gcdA m (p ^ (n + 1))
  let b : ℤ := Nat.gcdB m (p ^ (n + 1))
  have hbez : (m : ℤ) * a + ((p ^ (n + 1) : ℕ) : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab m (p ^ (n + 1))
    rw [(hm_cop.pow_right (n + 1)).gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have hw : (v_an ^ a * (ι δ₀) ^ b) ^ (m * p ^ (n + 1)) = vXinv := by
    rw [mul_pow, ← zpow_natCast (v_an ^ a), ← zpow_natCast ((ι δ₀) ^ b), ← zpow_mul, ← zpow_mul]
    have h1 : a * ((m * p ^ (n + 1) : ℕ) : ℤ) = ((p ^ (n + 1) : ℕ) : ℤ) * ((m : ℤ) * a) := by
      push_cast; ring
    have h2 : b * ((m * p ^ (n + 1) : ℕ) : ℤ) = (m : ℤ) * (((p ^ (n + 1) : ℕ) : ℤ) * b) := by
      push_cast; ring
    rw [h1, h2, zpow_mul v_an, zpow_natCast, hv_an_pow,
      zpow_mul (ι δ₀), zpow_natCast, hδ₀K, ← zpow_add, hbez, zpow_one]
  let δ : (ValueGroupWithZero K)ˣ := (v_an ^ a * (ι δ₀) ^ b) ^ s
  have hδ_pow : (δ ^ p) ^ (m * p ^ n) = γ ^ (m * p ^ n) := by
    rw [← pow_mul, show p * (m * p ^ n) = m * p ^ (n + 1) by ring,
      ← zpow_natCast δ, ← zpow_mul, mul_comm s _, zpow_mul, zpow_natCast, hw, ← hγ_pow]
  have hmp_ne : m * p ^ n ≠ 0 := mul_ne_zero hm_pos.ne' (pow_ne_zero n hp.out.ne_zero)
  refine ⟨δ, Units.ext <| (show StrictMono (fun z : ValueGroupWithZero K ↦ z ^ (m * p ^ n)) from
    fun _ _ h ↦ pow_lt_pow_left₀ h zero_le hmp_ne).injective ?_⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hδ_pow]

/-- The value group of `example14_35Field k p` is divisible
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valueGroup_example14_35Field_divisible (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero (example14_35Field k p))ˣ,
      ∃ δ : (ValueGroupWithZero (example14_35Field k p))ˣ, δ ^ n = γ := by
  let := example14_35FieldValuativeRel k p
  intro n
  refine Nat.strong_induction_on n fun n ih hn γ ↦ ?_
  by_cases hdvd : p ∣ n
  · obtain ⟨n', rfl⟩ := hdvd
    have hn'_pos : 0 < n' := by
      rcases Nat.eq_zero_or_pos n' with rfl | h
      · simp at hn
      · exact h
    have hn'_lt : n' < p * n' := lt_mul_of_one_lt_left hn'_pos hp.out.one_lt
    obtain ⟨δ₁, hδ₁⟩ := ih n' hn'_lt hn'_pos γ
    obtain ⟨δ, hδ⟩ := example14_35_divisible_prime k p δ₁
    exact ⟨δ, by rw [pow_mul, hδ, hδ₁]⟩
  · exact example14_35_divisible_coprime k p hn
      (hp.out.coprime_iff_not_dvd.mpr hdvd).symm γ

/-- When `k` is algebraically closed, the residue field of `example14_35Field k p` is
algebraically closed (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_example14_35Field (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    IsAlgClosed 𝓀[example14_35Field k p] := by
  let := ratFuncValuativeRel k
  let H := Henselization (RatFunc k)
  have : IsAlgClosed 𝓀[RatFunc k] := isAlgClosed_residueField_ratFunc k
  have hH : IsAlgClosed 𝓀[H] := IsAlgClosed.of_ringEquiv 𝓀[RatFunc k] 𝓀[H]
    (RingEquiv.ofBijective (algebraMap 𝓀[RatFunc k] 𝓀[H])
      ⟨RingHom.injective _, (Henselization.isImmediate (RatFunc k)).2⟩)
  exact example14_35_isAlgClosed_residueField_of_intermediateField hH (example14_35FieldSub k p)

/-- When `k` is algebraically closed, `example14_35Field k p` is equal to its absolute
ramification field (`IsPurelyWildField`) (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_example14_35Field (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    IsPurelyWildField (example14_35Field k p) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  exact isPurelyWildField_of_divisible_of_isAlgClosed
    (valueGroup_example14_35Field_divisible k p)
    (isAlgClosed_residueField_example14_35Field k p)

/-- `example14_35Field k p` has rank at most one (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isRankLeOne_example14_35Field (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    IsRankLeOne (example14_35Field k p) := by
  let := ratFuncValuativeRel k
  let := example14_35FieldValuativeRel k p
  have := valuativeExtension_ratFunc_example14_35Field k p
  have := isRankLeOne_ratFunc k
  have : Algebra.IsAlgebraic (RatFunc k) (example14_35Field k p) :=
    (isSeparable_example14_35Field k p).isAlgebraic
  exact isRankLeOne_of_algebraic (K := RatFunc k) (L := example14_35Field k p)

end Example14_35Field

end ValuativeRel
