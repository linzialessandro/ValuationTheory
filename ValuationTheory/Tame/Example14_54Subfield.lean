/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_54Base
public import ValuationTheory.Tame.CompletionBasic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The subfield `k^p((t)).k` inside `k((t))` (Kuhlmann, Example 14.54)

This file formalizes the middle step of **Kuhlmann, §14.14, Example 14.54** (p. 389):
for a field `k` of characteristic `p`, the intermediate field `k^p((t)).k = k((t))^p(t, k)`
inside `k((t))`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Example 14.54, p. 389.
-/

@[expose] public section

open scoped ValuativeRel WithZero LaurentSeries

universe u

namespace ValuativeRel

/-- `k((t))` has characteristic `p` whenever `k` does
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
instance instCharPLaurentSeries (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    CharP (LaurentSeries k) p :=
  charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p

/-- The intermediate field `k^p((t)).k = k((t))^p(t, k)` inside `k((t))`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
noncomputable def example14_54BaseSub (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    IntermediateField (pthPowers (LaurentSeries k) p) (LaurentSeries k) :=
  IntermediateField.adjoin (pthPowers (LaurentSeries k) p)
    ({HahnSeries.single (1 : ℤ) (1 : k)} ∪ Set.range (HahnSeries.C (Γ := ℤ) (R := k)))

private theorem example14_54_powerSeries_pow_char_coeff {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (g : PowerSeries k) (m : ℕ) :
    PowerSeries.coeff m (g ^ p) =
      if p ∣ m then (PowerSeries.coeff (m / p) g) ^ p else 0 := by
  have : CharP (Polynomial k) p := charP_of_injective_algebraMap
    (Polynomial.C_injective : Function.Injective (algebraMap k _)) p
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let P : Polynomial k := PowerSeries.trunc (m + 1) g
  have h1 := congrArg (fun q : Polynomial k ↦ q.coeff m) (PowerSeries.trunc_trunc_pow g (m + 1) p)
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left (Nat.lt_succ_self m),
    ite_eq_left (Nat.lt_succ_self m), ← Polynomial.coe_pow, Polynomial.coeff_coe] at h1
  have hP : P ^ p = ∑ i ∈ Finset.range (m + 1),
      Polynomial.C (PowerSeries.coeff i g ^ p) * Polynomial.X ^ (i * p) := by
    have htr : P = ∑ i ∈ Finset.range (m + 1),
        Polynomial.C (PowerSeries.coeff i g) * Polynomial.X ^ i := by
      rw [show P = PowerSeries.trunc (m + 1) g from rfl,
        PowerSeries.trunc_apply, Nat.Ico_zero_eq_range]
      exact Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
    rw [htr, sum_pow_char]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, ← Polynomial.C_pow, ← pow_mul]
  change (P ^ p).coeff m = PowerSeries.coeff m (g ^ p) at h1
  rw [← h1, hP, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hdiv : p ∣ m
  · rw [ite_eq_left hdiv]
    obtain ⟨q, rfl⟩ := hdiv
    have hq_lt : q < p * q + 1 := by have : q ≤ p * q := Nat.le_mul_of_pos_left q hp_pos; omega
    rw [Finset.sum_eq_single q]
    · simp [Nat.mul_div_cancel_left q hp_pos, mul_comm]
    · intro i _ hiq
      exact ite_eq_right fun heq ↦
        hiq (mul_right_cancel₀ hp_pos.ne' (by rw [← heq, mul_comm]))
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hq_lt)).elim
  · rw [ite_eq_right hdiv]
    exact Finset.sum_eq_zero fun i _ ↦
      ite_eq_right fun heq ↦ hdiv ⟨i, by rw [heq, mul_comm]⟩

private theorem example14_54_laurentSeries_pow_char_coeff {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (g : LaurentSeries k) (n : ℤ) :
    (g ^ p).coeff n = if (p : ℤ) ∣ n then (g.coeff (n / p)) ^ p else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  let h : PowerSeries k := g.powerSeriesPart
  have hpow : g ^ p = HahnSeries.single ((p : ℤ) * g.order) (1 : k) *
      ((h ^ p : PowerSeries k) : LaurentSeries k) := by
    conv_lhs => rw [← LaurentSeries.single_order_mul_powerSeriesPart g]
    rw [mul_pow, HahnSeries.single_pow, nsmul_eq_mul, one_pow, PowerSeries.coe_pow]
  rw [hpow, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
  by_cases hneg : n - (p : ℤ) * g.order < 0
  · rw [ite_eq_left hneg]
    split_ifs with hdiv
    · obtain ⟨q, rfl⟩ := hdiv
      have hp_pos' : (0 : ℤ) < p := by exact_mod_cast hp_pos
      rw [Int.mul_ediv_cancel_left _ hp_ne, HahnSeries.coeff_eq_zero_of_lt_order (by nlinarith),
        zero_pow (Fact.out : p.Prime).ne_zero]
    · rfl
  · rw [ite_eq_right hneg, example14_54_powerSeries_pow_char_coeff]
    set m : ℕ := (n - (p : ℤ) * g.order).natAbs
    have hm : (m : ℤ) = n - (p : ℤ) * g.order := Int.natAbs_of_nonneg (not_lt.mp hneg)
    have hdvd_iff : p ∣ m ↔ (p : ℤ) ∣ n := by
      rw [← Int.ofNat_dvd, hm]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q + g.order, by linarith⟩,
        fun ⟨q, hq⟩ ↦ ⟨q - g.order, by linarith⟩⟩
    by_cases hdiv : (p : ℤ) ∣ n
    · have hpm : p ∣ m := hdvd_iff.mpr hdiv
      rw [ite_eq_left hpm, ite_eq_left hdiv]
      obtain ⟨q, rfl⟩ := hdiv
      rw [Int.mul_ediv_cancel_left _ hp_ne, LaurentSeries.powerSeriesPart_coeff]
      congr 2
      have h1 : (p : ℤ) * ((m / p : ℕ) : ℤ) = (m : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' hpm
      have hsub : ((m / p : ℕ) : ℤ) = q - g.order := mul_left_cancel₀ hp_ne (by linarith)
      linarith
    · rw [ite_eq_right (mt hdvd_iff.mp hdiv), ite_eq_right hdiv]

private abbrev example14_54_coeffField {k : Type u} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : LaurentSeries k) : IntermediateField (pthPowers k p) k :=
  IntermediateField.adjoin (pthPowers k p) (Set.range f.coeff)

private lemma example14_54_isIntegral_pthPowers {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (x : k) : IsIntegral (pthPowers k p) x :=
  ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, mem_pthPowers.mpr ⟨x, rfl⟩⟩,
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero,
    by
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      exact sub_self _⟩

private lemma example14_54_finiteDimensional_of_le {k : Type u} [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] {A B : IntermediateField (pthPowers k p) k}
    [FiniteDimensional (pthPowers k p) B] (h : A ≤ B) : FiniteDimensional (pthPowers k p) A := by
  have hsub : A.toSubmodule ≤ B.toSubmodule := fun _ hx ↦ h hx
  exact Submodule.finiteDimensional_of_le hsub

private lemma example14_54_finCoeff_mul {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {f g : LaurentSeries k}
    (hf : FiniteDimensional (pthPowers k p) (example14_54_coeffField p f))
    (hg : FiniteDimensional (pthPowers k p) (example14_54_coeffField p g)) :
    FiniteDimensional (pthPowers k p) (example14_54_coeffField p (f * g)) := by
  let A := example14_54_coeffField p f; let B := example14_54_coeffField p g
  have : FiniteDimensional (pthPowers k p) A := hf
  have : FiniteDimensional (pthPowers k p) B := hg
  have := IntermediateField.finiteDimensional_sup A B
  refine example14_54_finiteDimensional_of_le p (B := A ⊔ B) ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, rfl⟩; rw [HahnSeries.coeff_mul]
  exact sum_mem fun ij _ ↦ mul_mem
    ((le_sup_left : A ≤ A ⊔ B) (IntermediateField.subset_adjoin _ _ ⟨ij.1, rfl⟩))
    ((le_sup_right : B ≤ A ⊔ B) (IntermediateField.subset_adjoin _ _ ⟨ij.2, rfl⟩))

private lemma example14_54_finCoeff_algebraMap {k : Type u} [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (r : pthPowers (LaurentSeries k) p) :
    FiniteDimensional (pthPowers k p) (example14_54_coeffField p (r : LaurentSeries k)) := by
  obtain ⟨g, hg⟩ := mem_pthPowers.mp r.2
  have := IntermediateField.adjoin.finiteDimensional (example14_54_isIntegral_pthPowers p (0 : k))
  refine example14_54_finiteDimensional_of_le p
    (B := IntermediateField.adjoin (pthPowers k p) {(0 : k)}) (le_trans ?_ bot_le)
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨n, rfl⟩; rw [← hg, example14_54_laurentSeries_pow_char_coeff]
  split_ifs
  · exact IntermediateField.mem_bot.mpr
      ⟨⟨(g.coeff (n / p)) ^ p, mem_pthPowers.mpr ⟨g.coeff (n / p), rfl⟩⟩, rfl⟩
  · exact zero_mem _

private noncomputable def example14_54_finCoeffField (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IntermediateField (pthPowers (LaurentSeries k) p) (LaurentSeries k) where
  carrier := {f | FiniteDimensional (pthPowers k p) (example14_54_coeffField p f)}
  mul_mem' hf hg := example14_54_finCoeff_mul p hf hg
  one_mem' := by exact example14_54_finCoeff_algebraMap p 1
  add_mem' {f g} hf hg := by
    let A := example14_54_coeffField p f; let B := example14_54_coeffField p g
    have : FiniteDimensional (pthPowers k p) A := hf
    have : FiniteDimensional (pthPowers k p) B := hg
    have := IntermediateField.finiteDimensional_sup A B
    refine example14_54_finiteDimensional_of_le p (B := A ⊔ B) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨n, rfl⟩; rw [HahnSeries.coeff_add]
    exact add_mem
      ((le_sup_left : A ≤ A ⊔ B) (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩))
      ((le_sup_right : B ≤ A ⊔ B) (IntermediateField.subset_adjoin _ _ ⟨n, rfl⟩))
  zero_mem' := by exact example14_54_finCoeff_algebraMap p 0
  algebraMap_mem' r := example14_54_finCoeff_algebraMap p r
  inv_mem' {f} hf := by
    by_cases hf0 : f = 0
    · subst hf0; rw [inv_zero]; exact example14_54_finCoeff_algebraMap p 0
    · have hpow : ∀ n : ℕ,
          FiniteDimensional (pthPowers k p) (example14_54_coeffField p (f ^ n)) := by
        intro n
        induction n with
        | zero =>
          rw [pow_zero]; exact example14_54_finCoeff_algebraMap p 1
        | succ n ih => rw [pow_succ]; exact example14_54_finCoeff_mul p ih hf
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
      have hinv : f⁻¹ = f ^ (p - 1) * (f⁻¹) ^ p := by
        calc f⁻¹ = f ^ (p - 1) * (f ^ (p - 1))⁻¹ * f⁻¹ := by
              rw [mul_inv_cancel₀ (pow_ne_zero _ hf0), one_mul]
          _ = f ^ (p - 1) * (f⁻¹) ^ p := by
              rw [mul_assoc, ← inv_pow, ← pow_succ, hp1]
      change FiniteDimensional (pthPowers k p) (example14_54_coeffField p f⁻¹)
      rw [hinv]
      exact example14_54_finCoeff_mul p (hpow (p - 1))
        (example14_54_finCoeff_algebraMap p ⟨(f⁻¹) ^ p, mem_pthPowers.mpr ⟨f⁻¹, rfl⟩⟩)

private lemma example14_54_coeff_sum {ι : Type*} {k : Type u} [Field k]
    (s : Finset ι) (F : ι → LaurentSeries k) (n : ℤ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, HahnSeries.coeff_add, ih]

/-- A Laurent series `f ∈ k((t))` belongs to `k^p((t)).k` if and only if its coefficients
generate a finite-dimensional extension of `k^p`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem mem_example14_54BaseSub_iff (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : LaurentSeries k) :
    f ∈ example14_54BaseSub k p ↔
      FiniteDimensional (pthPowers k p)
        (IntermediateField.adjoin (pthPowers k p) (Set.range f.coeff)) := by
  classical
  constructor
  · intro hf
    have hle : example14_54BaseSub k p ≤ example14_54_finCoeffField k p := by
      rw [example14_54BaseSub, IntermediateField.adjoin_le_iff]
      rintro x (rfl | ⟨c, rfl⟩)
      · have := IntermediateField.adjoin.finiteDimensional
          (example14_54_isIntegral_pthPowers p (0 : k))
        refine example14_54_finiteDimensional_of_le p
          (B := IntermediateField.adjoin (pthPowers k p) {(0 : k)}) (le_trans ?_ bot_le)
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨n, rfl⟩; rw [HahnSeries.coeff_single]
        split_ifs <;> [exact one_mem _; exact zero_mem _]
      · have := IntermediateField.adjoin.finiteDimensional (example14_54_isIntegral_pthPowers p c)
        refine example14_54_finiteDimensional_of_le p
          (B := IntermediateField.adjoin (pthPowers k p) {c}) ?_
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨n, rfl⟩; rw [HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs <;> [exact IntermediateField.subset_adjoin _ _ rfl; exact zero_mem _]
    exact hle hf
  · intro hfin
    let kp := pthPowers k p; let A := IntermediateField.adjoin kp (Set.range f.coeff)
    have : FiniteDimensional kp A := hfin
    let B := Module.finBasis kp A
    let fc : ℤ → A := fun n ↦
      ⟨f.coeff n, IntermediateField.subset_adjoin kp _ ⟨n, rfl⟩⟩
    choose a ha using fun j n ↦ mem_pthPowers.mp (B.repr (fc n) j).2
    have ha_zero (j) (n : ℤ) (hn : n < f.order) : a j n = 0 := by
      have hfc0 : fc n = 0 := Subtype.ext (HahnSeries.coeff_eq_zero_of_lt_order hn)
      exact eq_zero_of_pow_eq_zero (by
        rw [ha j n, hfc0, map_zero, Finsupp.coe_zero, Pi.zero_apply]; rfl)
    have hcoeff_eq (n : ℤ) : f.coeff n = ∑ j, (a j n) ^ p * (B j : k) := by
      have hrepr := congrArg (algebraMap A k) (B.sum_repr (fc n)).symm
      rw [map_sum] at hrepr
      exact hrepr.trans (Finset.sum_congr rfl fun j _ ↦ by rw [ha j n]; rfl)
    let q : ℤ := min 0 f.order
    have hp_pos' : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp_ne : (p : ℤ) ≠ 0 := hp_pos'.ne'
    have hpq_le : (p : ℤ) * q ≤ f.order := by
      have : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      nlinarith [min_le_left 0 f.order, min_le_right 0 f.order]
    let g : _ → Fin p → LaurentSeries k := fun j r ↦
      HahnSeries.single q (1 : k) * HahnSeries.ofPowerSeries ℤ k
        (PowerSeries.mk fun m : ℕ ↦ a j ((p : ℤ) * (q + (m : ℤ)) + (r : ℕ)))
    have hf_eq : f = ∑ j, ∑ r : Fin p,
        (g j r) ^ p * (HahnSeries.single (1 : ℤ) (1 : k)) ^ (r : ℕ) *
          HahnSeries.C (B j : k) := by
      ext n
      rw [example14_54_coeff_sum, hcoeff_eq n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [example14_54_coeff_sum]
      have hrem_nn : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_ne
      have hrem_lt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos'
      let r0 : Fin p := ⟨(n % (p : ℤ)).toNat, by omega⟩
      have hr0_val : ((r0 : ℕ) : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg hrem_nn
      have hterm_coeff (r : Fin p) :
          ((g j r) ^ p * (HahnSeries.single (1 : ℤ) (1 : k)) ^ (r : ℕ) *
            HahnSeries.C (B j : k)).coeff n =
            if (p : ℤ) ∣ (n - (r : ℕ)) then (a j n) ^ p * (B j : k) else 0 := by
        rw [HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow, HahnSeries.C_apply, mul_assoc,
          HahnSeries.single_mul_single, add_zero, one_mul]
        have h2 : ((g j r) ^ p * HahnSeries.single ((r : ℕ) : ℤ) (B j : k)).coeff n =
            ((g j r) ^ p).coeff (n - (r : ℕ)) * (B j : k) := by
          simpa [sub_add_cancel] using HahnSeries.coeff_mul_single_add
            (x := (g j r) ^ p) (a := n - (r : ℕ)) (b := ((r : ℕ) : ℤ)) (r := (B j : k))
        rw [h2, example14_54_laurentSeries_pow_char_coeff]
        split_ifs with hdiv
        · obtain ⟨d, hd⟩ := hdiv
          have hn_eq : n = (p : ℤ) * d + (r : ℕ) := by linarith
          rw [hd, Int.mul_ediv_cancel_left _ hp_ne]; congr 2
          simp only [g, HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe]
          split_ifs with hlt
          · have hr_lt : ((r : ℕ) : ℤ) < p := by exact_mod_cast r.2
            have hd_le : d + 1 ≤ q := by omega
            exact (ha_zero j n (by nlinarith)).symm
          · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hlt)]; congr 1; linarith
        · simp
      rw [Finset.sum_eq_single r0]
      · rw [hterm_coeff r0, ite_eq_left]
        exact ⟨n / (p : ℤ), by have := Int.emod_add_mul_ediv n (p : ℤ); linarith⟩
      · intro r _ hne
        rw [hterm_coeff r, ite_eq_right]
        rintro ⟨d, hd⟩
        have hmod : n % (p : ℤ) = (r : ℕ) := by
          rw [show n = (p : ℤ) * d + (r : ℕ) by linarith, Int.mul_add_emod_self_left,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast r.2)]
        exact hne (Fin.ext (by omega))
      · exact fun hnot ↦ (hnot (Finset.mem_univ r0)).elim
    rw [hf_eq]
    exact sum_mem fun j _ ↦ sum_mem fun r _ ↦ mul_mem (mul_mem
      ((example14_54BaseSub k p).algebraMap_mem
        ⟨(g j r) ^ p, mem_pthPowers.mpr ⟨g j r, rfl⟩⟩)
      (pow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) (r : ℕ)))
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨B j, rfl⟩))

/-- `k((t)) / k^p((t)).k` is purely inseparable
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isPurelyInseparable_laurentSeries_over_baseSub (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IsPurelyInseparable (example14_54BaseSub k p) (LaurentSeries k) := by
  have : ExpChar (example14_54BaseSub k p) p := expChar_of_injective_algebraMap
    (algebraMap (pthPowers (LaurentSeries k) p) (example14_54BaseSub k p)).injective p
  rw [isPurelyInseparable_iff_pow_mem (example14_54BaseSub k p) p]
  intro x
  refine ⟨1, ⟨x ^ p,
    (example14_54BaseSub k p).algebraMap_mem ⟨x ^ p, mem_pthPowers.mpr ⟨x, rfl⟩⟩⟩, ?_⟩
  rw [pow_one]; rfl

private lemma example14_54_val_le_iff {k : Type u} [Field k] (x y : LaurentSeries k) :
    letI := laurentSeriesValuativeRel k
    valuation (LaurentSeries k) x ≤ valuation (LaurentSeries k) y ↔
      (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) x ≤
        (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) y := by
  let := laurentSeriesValuativeRel k; have := laurentSeriesValuation_compatible k
  rw [← Valuation.vle_iff_le (v := valuation (LaurentSeries k)),
    Valuation.vle_iff_le (v := (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰))]

/-- `k^p((t)).k` is dense in `k((t))` (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isDenseIn_baseSub_laurentSeries (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := laurentSeriesValuativeRel k
    letI := ValuativeRel.comap (algebraMap (example14_54BaseSub k p) (LaurentSeries k))
    haveI : ValuativeExtension (example14_54BaseSub k p) (LaurentSeries k) :=
      ValuativeExtension.of_comap _ _
    IsDenseIn (example14_54BaseSub k p) (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k; let E := example14_54BaseSub k p
  let := ValuativeRel.comap (algebraMap E (LaurentSeries k))
  have : ValuativeExtension E (LaurentSeries k) := ValuativeExtension.of_comap _ _
  let v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  intro f γ
  obtain ⟨c₀, hc₀⟩ := valuation_surjective (K := E) (γ : ValueGroupWithZero E)
  let y₀ : LaurentSeries k := algebraMap E (LaurentSeries k) c₀
  have hv_ne : v y₀ ≠ 0 := (Valuation.ne_zero_iff _).mpr fun h0 ↦ γ.ne_zero <| by
    have hc0 : c₀ = 0 := (algebraMap E (LaurentSeries k)).injective (by simpa [y₀] using h0)
    rw [← hc₀, hc0, map_zero]
  let N : ℤ := -WithZero.log (v y₀) + 1
  have hN_lt : WithZero.exp (-N) < v y₀ :=
    (WithZero.log_lt_log (by simp) hv_ne).mp (by rw [WithZero.log_exp]; omega)
  let t : LaurentSeries k := HahnSeries.single (1 : ℤ) (1 : k)
  let trunc : LaurentSeries k := ∑ n ∈ Finset.Ico f.order N, HahnSeries.C (f.coeff n) * t ^ n
  have htrunc_mem : trunc ∈ E := sum_mem fun n _ ↦ mul_mem
    (IntermediateField.subset_adjoin _ _ (Or.inr ⟨f.coeff n, rfl⟩))
    (zpow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) n)
  have hterm (n : ℤ) : HahnSeries.C (f.coeff n) * t ^ n = HahnSeries.single n (f.coeff n) := by
    rw [← RatFunc.single_zpow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
      mul_one]
  have hsub_coeff : ∀ m : ℤ, m < N → (f - trunc).coeff m = 0 := by
    intro m hm
    have htr : trunc.coeff m = if m ∈ Finset.Ico f.order N then f.coeff m else 0 := by
      simp only [trunc, hterm]; rw [example14_54_coeff_sum]
      simp_rw [HahnSeries.coeff_single]
      convert Finset.sum_ite_eq (Finset.Ico f.order N) m f.coeff
    rw [HahnSeries.coeff_sub, htr]
    by_cases hord : f.order ≤ m
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hord, hm⟩), sub_self]
    · rw [ite_eq_right (fun h ↦ hord (Finset.mem_Ico.mp h).1),
        HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hord), sub_zero]
  have hy₀_val : ValuativeExtension.mapValueGroupWithZero E (LaurentSeries k) (valuation E c₀) =
      valuation (LaurentSeries k) y₀ := by simp [y₀]
  refine ⟨⟨trunc, htrunc_mem⟩, ?_⟩
  rw [← hc₀, hy₀_val]
  change valuation (LaurentSeries k) (f - trunc) < valuation (LaurentSeries k) y₀
  rw [← not_le, example14_54_val_le_iff, not_le]
  exact ((LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr hsub_coeff).trans_lt hN_lt

/-- `k((t)) / k^p((t)).k` is immediate (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isImmediate_laurentSeries_over_baseSub (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] :
    letI := laurentSeriesValuativeRel k
    letI := ValuativeRel.comap (algebraMap (example14_54BaseSub k p) (LaurentSeries k))
    haveI : ValuativeExtension (example14_54BaseSub k p) (LaurentSeries k) :=
      ValuativeExtension.of_comap _ _
    ValuativeExtension.IsImmediate (example14_54BaseSub k p) (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k; let E := example14_54BaseSub k p
  let := ValuativeRel.comap (algebraMap E (LaurentSeries k))
  have : ValuativeExtension E (LaurentSeries k) := ValuativeExtension.of_comap _ _
  let v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  refine ⟨?_, ?_⟩
  · intro γ
    obtain ⟨f, rfl⟩ := valuation_surjective (K := LaurentSeries k) γ
    rcases eq_or_ne f 0 with rfl | hf
    · exact ⟨0, by simp⟩
    · have hval_le : v f ≤ WithZero.exp (-f.order) :=
        (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr
          fun _ hn ↦ HahnSeries.coeff_eq_zero_of_lt_order hn
      have hval_ge : WithZero.exp (-f.order) ≤ v f := by
        by_contra hlt; push Not at hlt
        have hv_ne : v f ≠ 0 := (Valuation.ne_zero_iff _).mpr hf
        have hlog : WithZero.log (v f) < -f.order := by
          simpa [WithZero.log_exp] using (WithZero.log_lt_log hv_ne (by simp)).mpr hlt
        exact (HahnSeries.coeff_order_eq_zero.not.mpr hf)
          (LaurentSeries.coeff_zero_of_lt_valuation k
            ((WithZero.log_le_iff_le_exp hv_ne).mp (by omega)) (lt_add_one f.order))
      have hval_eq : v f = v (HahnSeries.single f.order (1 : k)) :=
        (le_antisymm hval_le hval_ge).trans (LaurentSeries.valuation_single_zpow k f.order).symm
      have hmem : HahnSeries.single f.order (1 : k) ∈ E := by
        rw [RatFunc.single_zpow]
        exact zpow_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) f.order
      refine ⟨valuation E ⟨HahnSeries.single f.order (1 : k), hmem⟩, ?_⟩
      have hmap : ValuativeExtension.mapValueGroupWithZero E (LaurentSeries k)
          (valuation E ⟨HahnSeries.single f.order (1 : k), hmem⟩) =
          valuation (LaurentSeries k) (HahnSeries.single f.order (1 : k)) := by simp
      rw [hmap]
      exact le_antisymm ((example14_54_val_le_iff _ _).mpr hval_eq.ge)
        ((example14_54_val_le_iff _ _).mpr hval_eq.le)
  · intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hx1 : v (x : LaurentSeries k) ≤ 1 := by
      simpa using (example14_54_val_le_iff (x : LaurentSeries k) 1).mp
        (by simpa using mem_integer_iff_valuation_le_one.mp x.2)
    let c0 : LaurentSeries k := HahnSeries.C ((x : LaurentSeries k).coeff 0)
    have hc0_mem : c0 ∈ E :=
      IntermediateField.subset_adjoin _ _ (Or.inr ⟨(x : LaurentSeries k).coeff 0, rfl⟩)
    have hsub_le : v ((x : LaurentSeries k) - c0) ≤ WithZero.exp (-1 : ℤ) := by
      refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr fun n hn ↦ ?_
      rw [HahnSeries.coeff_sub]; simp only [c0, HahnSeries.C_apply, HahnSeries.coeff_single]
      split_ifs with h0
      · subst h0; exact sub_self _
      · rw [LaurentSeries.coeff_zero_of_lt_valuation k
          (show (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) x ≤
              WithZero.exp (-(0 : ℤ)) by
            simpa [v] using hx1) (by omega), sub_zero]
    have hsub_lt : valuation (LaurentSeries k) ((x : LaurentSeries k) - c0) < 1 := by
      rw [← map_one (valuation (LaurentSeries k)), ← not_le, example14_54_val_le_iff, not_le,
        map_one]
      exact hsub_le.trans_lt ((WithZero.log_lt_log (by simp) one_ne_zero).mp
        (by rw [WithZero.log_exp, WithZero.log_one]; omega))
    have hc0_le : valuation (LaurentSeries k) c0 ≤ 1 := by
      rw [show c0 = (x : LaurentSeries k) - ((x : LaurentSeries k) - c0) by ring]
      exact (valuation (LaurentSeries k)).map_sub_le
        (mem_integer_iff_valuation_le_one.mp x.2) hsub_lt.le
    have hc0_int : (⟨c0, hc0_mem⟩ : E) ∈ 𝒪[E] := by
      rw [mem_integer_iff_valuation_le_one]
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono
        (A := E) (B := LaurentSeries k)).le_iff_le.mp (by rw [map_one]; simpa using hc0_le)
    refine ⟨IsLocalRing.residue 𝒪[E] ⟨⟨c0, hc0_mem⟩, hc0_int⟩, ?_⟩
    have hzero : IsLocalRing.residue 𝒪[LaurentSeries k]
        (x - algebraMap 𝒪[E] 𝒪[LaurentSeries k] ⟨⟨c0, hc0_mem⟩, hc0_int⟩) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one _).mpr (by simpa using hsub_lt))
    rw [map_sub, sub_eq_zero] at hzero
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[E] 𝒪[LaurentSeries k])
      (IsLocalRing.residue 𝒪[E] ⟨⟨c0, hc0_mem⟩, hc0_int⟩) =
      IsLocalRing.residue 𝒪[LaurentSeries k] x
    rw [IsLocalRing.ResidueField.map_residue]
    exact hzero.symm

/-- For `k = example14_54CoeffField p`, `k^p((t)).k` is a proper subfield of `k((t))`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem example14_54BaseSub_ne_top (p : ℕ) [Fact p.Prime] :
    example14_54BaseSub (example14_54CoeffField p) p ≠ ⊤ := by
  intro htop
  let k := example14_54CoeffField p
  let f : LaurentSeries k :=
    HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk (example14_54Var p))
  have : FiniteDimensional (pthPowers k p)
      (IntermediateField.adjoin (pthPowers k p) (Set.range f.coeff)) :=
    (mem_example14_54BaseSub_iff k p f).mp (by rw [htop]; trivial)
  let A := IntermediateField.adjoin (pthPowers k p) (Set.range f.coeff)
  let v : ℕ → A := fun i ↦ ⟨example14_54Var p i,
    IntermediateField.subset_adjoin (pthPowers k p) (Set.range f.coeff)
      ⟨(i : ℤ), by rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]⟩⟩
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    (LinearIndependent.of_comp A.val.toLinearMap (linearIndependent_example14_54Var p) :
      LinearIndependent (pthPowers k p) v).finite

end ValuativeRel
