/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import ValuationTheory
public import ValuationTheory.Henselian.Defs

/-!
# Henselianity of relatively separably closed subfields (Kuhlmann, Lemma 9.26)

This file formalizes **Kuhlmann, Lemma 9.26** (§9.3) and **Corollary 9.27**: if `(L, v)` is a
henselian valued field and `K` is relatively separably algebraically closed in `L`
(`separableClosure K L = ⊥`), then:
* `(K, v)` is henselian (`ValuativeRel.isHenselian_of_separableClosure_eq_bot`);
* `𝓀[K]` is relatively separably algebraically closed in `𝓀[L]`
  (`ValuativeRel.separableClosure_residueField_eq_bot`);
* if moreover `𝓀[K] → 𝓀[L]` is surjective, then the torsion subgroup of `vL / vK` is a `p`-group
  for `p = ringExpChar 𝓀[K]` (`ValuativeRel.mem_range_valueGroup_of_pow_mem_of_coprime`);
* if in addition `vK` is `p`-divisible, then `vK` is pure in `vL`
  (`ValuativeRel.mem_range_valueGroup_of_pow_mem_of_isDivisible`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.3, Lemma 9.26 and Corollary 9.27.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial

namespace ValuativeRel

/-! ### Private algebraic helpers -/

/-- If `a : L` is a simple root of a monic polynomial over `K`, then `a` is separable over `K`. -/
private lemma lem9_26_isSeparable_of_aeval_derivative_ne_zero {K L : Type*}
    [Field K] [Field L] [Algebra K L] {f : K[X]} {a : L}
    (hf : f.Monic) (hroot : Polynomial.aeval a f = 0)
    (hderiv : Polynomial.aeval a f.derivative ≠ 0) : IsSeparable K a := by
  have ha_int : IsIntegral K a := ⟨f, hf, hroot⟩
  obtain ⟨q, hq⟩ := minpoly.dvd K a hroot
  have hm_ne : (minpoly K a).derivative ≠ 0 := by
    intro hm0
    apply hderiv
    rw [hq, Polynomial.derivative_mul, hm0, zero_mul, zero_add, map_mul,
      minpoly.aeval K a, zero_mul]
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible ha_int)).mpr hm_ne

/-- Any monic polynomial over the codomain of a surjective ring homomorphism lifts to a monic
polynomial over the domain. -/
private lemma lem9_26_exists_monic_map_eq {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Surjective φ) {p : S[X]} (hp : p.Monic) :
    ∃ q : R[X], q.Monic ∧ q.map φ = p := by
  classical
  let d := p.natDegree
  let c : ℕ → R := fun k ↦ (hφ (p.coeff k)).choose
  have hc (k : ℕ) : φ (c k) = p.coeff k := (hφ (p.coeff k)).choose_spec
  let q : R[X] := Polynomial.X ^ d + ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k
  have hcoeff (n : ℕ) :
      q.coeff n = (if n = d then 1 else 0) + if n < d then c n else 0 := by
    change (Polynomial.X ^ d +
      ∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k).coeff n = _
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum : (∑ k ∈ Finset.range d, Polynomial.C (c k) * Polynomial.X ^ k).coeff n =
        ∑ k ∈ Finset.range d, (Polynomial.C (c k) * Polynomial.X ^ k).coeff n :=
      map_sum (Polynomial.lcoeff R n) _ _
    rw [hsum]
    congr 1
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < d
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hnk : n ≠ k := (lt_of_lt_of_le (Finset.mem_range.mp hk) (not_lt.mp hn)).ne'
        simp [hnk]
  have hq_monic : q.Monic :=
    Polynomial.MonicDegreeEq.monic (n := d)
      ⟨q, by simp [hcoeff], fun i hi ↦ by simp [hcoeff, hi.ne', not_lt.mpr hi.le]⟩
  refine ⟨q, hq_monic, Polynomial.ext fun n ↦ ?_⟩
  rw [Polynomial.coeff_map, hcoeff]
  rcases lt_trichotomy n d with hlt | rfl | hgt
  · simp [hlt, hlt.ne, hc]
  · simp only [↓reduceIte, lt_self_iff_false, add_zero, map_one]; exact hp.leadingCoeff.symm
  · simp [hgt.ne', not_lt.mpr hgt.le, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]

/-- Raising to a positive power is strictly monotone on a linearly ordered group with zero. -/
private lemma lem9_26_pow_lt_pow {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {x y : Γ} (hxy : x < y) : ∀ {k : ℕ}, k ≠ 0 → x ^ k < y ^ k
  | 0, hk => absurd rfl hk
  | 1, _ => by simpa using hxy
  | k + 2, _ => by
    have ih : x ^ (k + 1) < y ^ (k + 1) := lem9_26_pow_lt_pow hxy (Nat.succ_ne_zero k)
    rw [pow_succ x, pow_succ y]
    by_cases hx : x = 0
    · rw [hx, mul_zero]
      have hy : y ≠ 0 := (zero_lt_iff.mp (lt_of_le_of_lt zero_le hxy))
      exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hy) hy)
    · have h1 : x ^ (k + 1) * x < y ^ (k + 1) * x := by
        rw [mul_comm (x ^ (k + 1)), mul_comm (y ^ (k + 1))]
        exact mul_lt_mul_of_pos_left ih (zero_lt_iff.mpr hx)
      exact lt_trans h1 (mul_lt_mul_of_pos_left hxy (lt_of_le_of_lt zero_le ih))

/-- Raising to a positive power is injective on a linearly ordered group with zero. -/
private lemma lem9_26_eq_of_pow_eq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {x y : Γ} {k : ℕ} (hk : k ≠ 0) (h : x ^ k = y ^ k) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd h (lem9_26_pow_lt_pow hlt hk).ne
  · rfl
  · exact absurd h.symm (lem9_26_pow_lt_pow hgt hk).ne

section Valuative

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- An element of `𝒪[L]` that is separable over `K` lies in the image of `𝒪[K]` when
`separableClosure K L = ⊥`. -/
private lemma lem9_26_exists_preimage_of_separableClosure_eq_bot
    (hsep : separableClosure K L = ⊥) {a : 𝒪[L]} (ha : IsSeparable K (a : L)) :
    ∃ c : 𝒪[K], algebraMap 𝒪[K] 𝒪[L] c = a := by
  have hmem : (a : L) ∈ (⊥ : IntermediateField K L) :=
    hsep ▸ (mem_separableClosure_iff.mpr ha)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
  have hc_le : valuation K c ≤ 1 := by
    rw [← Valuation.HasExtension.val_map_le_one_iff (valuation K) (valuation L), hc]
    exact (Valuation.mem_integer_iff (valuation L) (a : L)).mp a.2
  exact ⟨⟨c, (Valuation.mem_integer_iff (valuation K) c).mpr hc_le⟩, Subtype.ext hc⟩

/-- A root in `𝒪[L]` of a monic polynomial over `𝒪[K]` at which the derivative is a unit in `𝒪[L]`
is separable over `K`. -/
private lemma lem9_26_isSeparable_of_eval_eq_zero_of_isUnit_derivative
    {f : 𝒪[K][X]} (hf : f.Monic) {a : 𝒪[L]}
    (hroot : (f.map (algebraMap 𝒪[K] 𝒪[L])).IsRoot a)
    (hunit : IsUnit ((f.map (algebraMap 𝒪[K] 𝒪[L])).derivative.eval a)) :
    IsSeparable K (a : L) := by
  let fK : K[X] := f.map (algebraMap 𝒪[K] K)
  have hcomm : (algebraMap K L).comp (algebraMap 𝒪[K] K) =
      (algebraMap 𝒪[L] L).comp (algebraMap 𝒪[K] 𝒪[L]) :=
    RingHom.ext fun _ ↦ rfl
  have heval (p : 𝒪[K][X]) :
      Polynomial.aeval (a : L) (p.map (algebraMap 𝒪[K] K)) =
        algebraMap 𝒪[L] L ((p.map (algebraMap 𝒪[K] 𝒪[L])).eval a) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm, ← Polynomial.eval₂_map]
    exact Polynomial.eval₂_at_apply (algebraMap 𝒪[L] L) a
  have hrootK : Polynomial.aeval (a : L) fK = 0 := by
    rw [heval f, hroot, map_zero]
  have hderivK : Polynomial.aeval (a : L) fK.derivative ≠ 0 := by
    rw [show fK.derivative = f.derivative.map (algebraMap 𝒪[K] K) from
      Polynomial.derivative_map _ _, heval f.derivative, ← Polynomial.derivative_map]
    exact (hunit.map (algebraMap 𝒪[L] L)).ne_zero
  exact lem9_26_isSeparable_of_aeval_derivative_ne_zero (hf.map _) hrootK hderivK

/-- If `a - a₀` lies in the maximal ideal of `𝒪[L]` and `p.eval a₀` is a unit, then `p.eval a` is
a unit. -/
private lemma lem9_26_isUnit_eval_of_sub_mem {p : 𝒪[L][X]} {a a₀ : 𝒪[L]}
    (ha : a - a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L]) (hu : IsUnit (p.eval a₀)) :
    IsUnit (p.eval a) := by
  have hres : IsLocalRing.residue 𝒪[L] a = IsLocalRing.residue 𝒪[L] a₀ := by
    have h0 := (IsLocalRing.residue_eq_zero_iff (a - a₀)).mpr ha
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hu ⊢
  rw [← Polynomial.eval_map_apply, hres, Polynomial.eval_map_apply]
  exact hu

/-! ### Kuhlmann, Lemma 9.26 -/

/-- **Kuhlmann, Lemma 9.26 (part 1)**: If `(L, v)` is henselian and `K` is relatively separably
algebraically closed in `L`, then `(K, v)` is henselian. -/
theorem isHenselian_of_separableClosure_eq_bot [IsHenselian L]
    (hsep : separableClosure K L = ⊥) : IsHenselian K := by
  refine ⟨{ is_henselian := fun f hf a₀ ha₀ hu ↦ ?_ }⟩
  let i : 𝒪[K] →+* 𝒪[L] := algebraMap 𝒪[K] 𝒪[L]
  have ha₀' : (f.map i).eval (i a₀) ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [Polynomial.eval_map_apply]
    exact map_nonunit i (f.eval a₀) ha₀
  have hu' : IsUnit ((f.map i).derivative.eval (i a₀)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map_apply]
    exact hu.map i
  obtain ⟨a, ha_root, ha_mem⟩ :=
    HenselianLocalRing.is_henselian (f.map i) (hf.map i) (i a₀) ha₀' hu'
  have hu_a : IsUnit ((f.map i).derivative.eval a) :=
    lem9_26_isUnit_eval_of_sub_mem ha_mem hu'
  have ha_sep : IsSeparable K (a : L) :=
    lem9_26_isSeparable_of_eval_eq_zero_of_isUnit_derivative hf ha_root hu_a
  obtain ⟨c, hc⟩ := lem9_26_exists_preimage_of_separableClosure_eq_bot hsep ha_sep
  refine ⟨c, ?_, ?_⟩
  · have h0 : i (f.eval c) = i 0 := by
      rw [← Polynomial.eval_map_apply, hc, map_zero]
      exact ha_root
    exact Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h0))
  · rw [← IsLocalRing.maximalIdeal_comap i, Ideal.mem_comap, map_sub, hc]
    exact ha_mem

/-- **Kuhlmann, Lemma 9.26 (part 2)**: If `(L, v)` is henselian and `K` is relatively separably
algebraically closed in `L`, then `𝓀[K]` is relatively separably algebraically closed in `𝓀[L]`. -/
theorem separableClosure_residueField_eq_bot [IsHenselian L]
    (hsep : separableClosure K L = ⊥) : separableClosure 𝓀[K] 𝓀[L] = ⊥ := by
  refine bot_unique fun x hx ↦ ?_
  have hx_sep : IsSeparable 𝓀[K] x := hx
  let gbar : 𝓀[K][X] := minpoly 𝓀[K] x
  have hgbar_monic : gbar.Monic := minpoly.monic hx_sep.isIntegral
  have hgbar_root : Polynomial.aeval x gbar = 0 := minpoly.aeval 𝓀[K] x
  have hgbar_deriv : Polynomial.aeval x gbar.derivative ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero hx_sep hgbar_root
  obtain ⟨g, hg_monic, hg_map⟩ :=
    lem9_26_exists_monic_map_eq (IsLocalRing.residue 𝒪[K])
      IsLocalRing.residue_surjective hgbar_monic
  let i : 𝒪[K] →+* 𝒪[L] := algebraMap 𝒪[K] 𝒪[L]
  have hsq : (IsLocalRing.residue 𝒪[L]).comp i =
      (algebraMap 𝓀[K] 𝓀[L]).comp (IsLocalRing.residue 𝒪[K]) :=
    RingHom.ext fun r ↦ (IsLocalRing.ResidueField.algebraMap_residue r).symm
  have hres_eval (p : 𝒪[K][X]) (y : 𝒪[L]) :
      IsLocalRing.residue 𝒪[L] ((p.map i).eval y) =
        Polynomial.aeval (IsLocalRing.residue 𝒪[L] y) (p.map (IsLocalRing.residue 𝒪[K])) := by
    rw [← Polynomial.eval_map_apply, Polynomial.map_map, hsq, ← Polynomial.map_map,
      Polynomial.eval_map, ← Polynomial.aeval_def]
  obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective x
  have ha₀_mem : (g.map i).eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff, hres_eval, ha₀, hg_map]
    exact hgbar_root
  have hu₀ : IsUnit ((g.map i).derivative.eval a₀) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, Polynomial.derivative_map, hres_eval,
      ← Polynomial.derivative_map, ha₀, hg_map]
    exact hgbar_deriv
  obtain ⟨a, ha_root, ha_mem⟩ :=
    HenselianLocalRing.is_henselian (g.map i) (hg_monic.map i) a₀ ha₀_mem hu₀
  have hu_a : IsUnit ((g.map i).derivative.eval a) :=
    lem9_26_isUnit_eval_of_sub_mem ha_mem hu₀
  have ha_sep : IsSeparable K (a : L) :=
    lem9_26_isSeparable_of_eval_eq_zero_of_isUnit_derivative hg_monic ha_root hu_a
  obtain ⟨c, hc⟩ := lem9_26_exists_preimage_of_separableClosure_eq_bot hsep ha_sep
  have ha_res : IsLocalRing.residue 𝒪[L] a = x := by
    have h0 := (IsLocalRing.residue_eq_zero_iff (a - a₀)).mpr ha_mem
    rw [map_sub, sub_eq_zero] at h0
    exact h0.trans ha₀
  refine IntermediateField.mem_bot.mpr ⟨IsLocalRing.residue 𝒪[K] c, ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue, hc, ha_res]

/-- **Kuhlmann, Lemma 9.26 (part 3)**: If `(L, v)` is henselian, `K` is relatively separably
algebraically closed in `L`, and `𝓀[K] → 𝓀[L]` is surjective, then the torsion subgroup of
`vL / vK` is a `p`-group for `p = ringExpChar 𝓀[K]`: whenever `v(a ^ n) ∈ v(Kˣ)` with
`Nat.Coprime n (ringExpChar 𝓀[K])`, we already have `v(a) ∈ v(Kˣ)`. -/
theorem mem_range_valueGroup_of_pow_mem_of_coprime [IsHenselian L]
    (hsep : separableClosure K L = ⊥)
    (hres : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]))
    {a : L} (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (hcop : Nat.Coprime n (ringExpChar 𝓀[K]))
    {b : K} (hb : b ≠ 0)
    (hval : valuation L (a ^ n) = valuation L (algebraMap K L b)) :
    ∃ x : K, x ≠ 0 ∧ valuation L (algebraMap K L x) = valuation L a := by
  have hn_resK : (n : 𝓀[K]) ≠ 0 := by
    have hexp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := ringExpChar.expChar 𝓀[K]
    generalize ringExpChar 𝓀[K] = p at hexp hcop
    cases hexp with
    | zero => exact Nat.cast_ne_zero.mpr hn
    | prime hp =>
      intro h0
      have hdvd : p ∣ n := (CharP.cast_eq_zero_iff 𝓀[K] p n).mp h0
      exact hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hn_resL : (n : 𝓀[L]) ≠ 0 := by
    simpa only [map_natCast] using
      (map_ne_zero_iff (algebraMap 𝓀[K] 𝓀[L]) (algebraMap 𝓀[K] 𝓀[L]).injective).mpr hn_resK
  have hn_K : (n : K) ≠ 0 := by
    intro h0
    apply hn_resK
    have hO : (n : 𝒪[K]) = 0 := Subtype.ext (by simpa using h0)
    rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hO, map_zero]
  have hn_unit_OL : IsUnit (n : 𝒪[L]) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simpa using hn_resL)
  let u : L := a ^ n / algebraMap K L b
  have hbL : algebraMap K L b ≠ 0 := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
  have hu_val : valuation L u = 1 := by
    simp only [u, map_div₀, hval, div_self ((valuation L).ne_zero_iff.mpr hbL)]
  let uO : 𝒪[L] := ⟨u, (Valuation.mem_integer_iff (valuation L) u).mpr hu_val.le⟩
  have huO_unit : IsUnit uO :=
    (Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mpr hu_val
  have huO_res_ne : IsLocalRing.residue 𝒪[L] uO ≠ 0 :=
    (IsLocalRing.residue_ne_zero_iff_isUnit uO).mpr huO_unit
  obtain ⟨rK, hrK⟩ := hres (IsLocalRing.residue 𝒪[L] uO)
  obtain ⟨cO, hcO⟩ := IsLocalRing.residue_surjective rK
  have hcO_res : IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] cO) =
      IsLocalRing.residue 𝒪[L] uO := by
    rw [← IsLocalRing.ResidueField.algebraMap_residue, hcO, hrK]
  have hcO_unit_L : IsUnit (algebraMap 𝒪[K] 𝒪[L] cO) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hcO_res.symm ▸ huO_res_ne)
  have hcO_unit : IsUnit cO := isUnit_of_map_unit (algebraMap 𝒪[K] 𝒪[L]) cO hcO_unit_L
  let c : K := (cO : K)
  have hc_val : valuation K c = 1 :=
    (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.mp hcO_unit
  have hc_ne : c ≠ 0 := (valuation K).ne_zero_iff.mp (by rw [hc_val]; exact one_ne_zero)
  obtain ⟨cu, hcu⟩ := hcO_unit_L
  let w : 𝒪[L] := uO * ↑cu⁻¹
  have hw_res : IsLocalRing.residue 𝒪[L] w = 1 := by
    rw [map_mul, ← hcO_res, ← hcu, ← map_mul, Units.mul_inv, map_one]
  have hw_val_L : (w : L) = a ^ n / algebraMap K L (b * c) := by
    have hmul : (w : L) * algebraMap K L c = u := by
      have h1 : w * algebraMap 𝒪[K] 𝒪[L] cO = uO := by
        dsimp only [w]
        rw [mul_assoc, ← hcu, Units.inv_mul, mul_one]
      simpa using congrArg Subtype.val h1
    have hcL : algebraMap K L c ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K L).injective).mpr hc_ne
    rw [map_mul, ← div_div, eq_div_iff hcL]
    exact hmul
  let f : 𝒪[L][X] := Polynomial.X ^ n - Polynomial.C w
  have hf_monic : f.Monic := by
    simpa only [f, sub_eq_add_neg, ← Polynomial.C_neg] using Polynomial.monic_X_pow_add_C (-w) hn
  have hf_eval : f.eval 1 ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    simp [f, hw_res]
  have hf_deriv : IsUnit (f.derivative.eval 1) := by
    have hd : f.derivative.eval 1 = (n : 𝒪[L]) := by
      simp [f, Polynomial.derivative_X_pow]
    rw [hd]
    exact hn_unit_OL
  obtain ⟨d, hd_root, hd_mem⟩ :=
    HenselianLocalRing.is_henselian f hf_monic 1 hf_eval hf_deriv
  have hd_pow : d ^ n = w := by
    simpa [f, Polynomial.IsRoot, sub_eq_zero] using hd_root
  have hd_res : IsLocalRing.residue 𝒪[L] d = 1 := by
    have h0 := (IsLocalRing.residue_eq_zero_iff (d - 1)).mpr hd_mem
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0
  have hd_unit : IsUnit d :=
    (IsLocalRing.residue_ne_zero_iff_isUnit d).mp (by rw [hd_res]; exact one_ne_zero)
  have hd_val : valuation L (d : L) = 1 :=
    (Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mp hd_unit
  have hd_ne : (d : L) ≠ 0 := (valuation L).ne_zero_iff.mp (by rw [hd_val]; exact one_ne_zero)
  let z : L := a / (d : L)
  have hz_ne : z ≠ 0 := div_ne_zero ha hd_ne
  have hbcL : algebraMap K L (b * c) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr (mul_ne_zero hb hc_ne)
  have hz_pow : z ^ n = algebraMap K L (b * c) := by
    have hd_pow_L : (d : L) ^ n = (w : L) := by
      simpa using congrArg Subtype.val hd_pow
    rw [div_pow, hd_pow_L, hw_val_L, div_eq_iff (div_ne_zero (pow_ne_zero n ha) hbcL),
      mul_comm, div_mul_cancel₀ _ hbcL]
  let gK : K[X] := Polynomial.X ^ n - Polynomial.C (b * c)
  have hgK_monic : gK.Monic := by
    simpa only [gK, sub_eq_add_neg, ← Polynomial.C_neg] using
      Polynomial.monic_X_pow_add_C (-(b * c)) hn
  have hgK_root : Polynomial.aeval z gK = 0 := by
    simp [gK, hz_pow]
  have hgK_deriv : Polynomial.aeval z gK.derivative ≠ 0 := by
    have hd : Polynomial.aeval z gK.derivative = (n : L) * z ^ (n - 1) := by
      simp [gK, Polynomial.derivative_X_pow]
    rw [hd]
    have hn_L : (n : L) ≠ 0 := by
      simpa only [map_natCast] using
        (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hn_K
    exact mul_ne_zero hn_L (pow_ne_zero _ hz_ne)
  have hz_sep : IsSeparable K z :=
    lem9_26_isSeparable_of_aeval_derivative_ne_zero hgK_monic hgK_root hgK_deriv
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp (hsep ▸ (mem_separableClosure_iff.mpr hz_sep))
  refine ⟨x, fun h0 ↦ hz_ne (by rw [← hx, h0, map_zero]), ?_⟩
  rw [hx, map_div₀, hd_val, div_one]

/-- **Kuhlmann, Lemma 9.26** (§9.3): packaging all three conclusions for a relatively separably
algebraically closed subfield `K` of a henselian valued field `(L, v)`. -/
theorem lemma9_26 [IsHenselian L] (hsep : separableClosure K L = ⊥) :
    IsHenselian K ∧
      separableClosure 𝓀[K] 𝓀[L] = ⊥ ∧
      (Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) →
        ∀ {a : L}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → Nat.Coprime n (ringExpChar 𝓀[K]) →
          ∀ {b : K}, b ≠ 0 → valuation L (a ^ n) = valuation L (algebraMap K L b) →
            ∃ x : K, x ≠ 0 ∧ valuation L (algebraMap K L x) = valuation L a) :=
  ⟨isHenselian_of_separableClosure_eq_bot hsep,
    separableClosure_residueField_eq_bot hsep,
    fun hres _ ha _ hn hcop _ hb hval ↦
      mem_range_valueGroup_of_pow_mem_of_coprime hsep hres ha hn hcop hb hval⟩

/-! ### Kuhlmann, Corollary 9.27 -/

/-- **Kuhlmann, Corollary 9.27**: Under the hypotheses of Lemma 9.26 with surjective residue field
map, if `vK` is `p`-divisible for `p = ringExpChar 𝓀[K]`, then `vK` is pure in `vL` (i.e., `vL / vK`
is torsion-free). -/
theorem mem_range_valueGroup_of_pow_mem_of_isDivisible [IsHenselian L]
    (hsep : separableClosure K L = ⊥)
    (hres : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]))
    (hdiv : ∀ y : K, y ≠ 0 →
      ∃ z : K, z ≠ 0 ∧ valuation K (z ^ ringExpChar 𝓀[K]) = valuation K y)
    {a : L} (ha : a ≠ 0) {n : ℕ} (hn : n ≠ 0) {b : K} (hb : b ≠ 0)
    (hval : valuation L (a ^ n) = valuation L (algebraMap K L b)) :
    ∃ x : K, x ≠ 0 ∧ valuation L (algebraMap K L x) = valuation L a := by
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    rcases expChar_is_prime_or_one 𝓀[K] (ringExpChar 𝓀[K]) with hp | hp1
    · by_cases hdvd : ringExpChar 𝓀[K] ∣ n
      · obtain ⟨m, rfl⟩ := hdvd
        have hm_ne : m ≠ 0 := right_ne_zero_of_mul hn
        have hm_lt : m < ringExpChar 𝓀[K] * m :=
          lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm_ne) hp.one_lt
        obtain ⟨c, hc, hc_val⟩ := hdiv b hb
        have hpow : valuation L (a ^ m) ^ ringExpChar 𝓀[K] =
            valuation L (algebraMap K L c) ^ ringExpChar 𝓀[K] := by
          rw [← map_pow, ← map_pow, ← pow_mul, mul_comm m, hval, ← map_pow]
          exact (Valuation.HasExtension.val_map_eq_iff (valuation K) (valuation L) _ _).mpr
            hc_val.symm
        exact ih m hm_lt hm_ne hc (lem9_26_eq_of_pow_eq hp.ne_zero hpow)
      · exact mem_range_valueGroup_of_pow_mem_of_coprime hsep hres ha hn
          (hp.coprime_iff_not_dvd.mpr hdvd).symm hb hval
    · exact mem_range_valueGroup_of_pow_mem_of_coprime hsep hres ha hn
        (hp1 ▸ Nat.coprime_one_right n) hb hval

end Valuative

end ValuativeRel

end
