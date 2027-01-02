/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AdditivePolyRing
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Right Euclidean division in `K[ϕ]` and the `K[ϕ]`-module `K` (Kuhlmann, §12.2)

This file completes **Kuhlmann, Chapter 12, §12.2** (**Theorem 12.4** and **Example 12.5**):

* **Theorem 12.4 (right-hand side)**: if `K` is a perfect field of prime characteristic `p`, then
  `AdditivePolyRing p K` (`K[ϕ]`) is also a right Euclidean domain with respect to `pDeg`, and
  hence every right ideal is principal. Conversely, if `K` is not perfect, there exists `c ∈ Kˣ`
  such that `ϕ K[ϕ] ∩ c ϕ K[ϕ] = {0}`.
* **Example 12.5**: any field extension `L` of `K` (in particular `K` itself) is a left
  `K[ϕ]`-module via `f • x = aeval x f.val`. Multiplication by `ϕ` on `K` is surjective iff `K`
  is perfect; if `K` is algebraically closed then `K` is a divisible `K[ϕ]`-module; and
  `(ϕ - 1) • 1 = 0` with `ϕ - 1 ≠ 0`, so `K` is not torsion-free as a `K[ϕ]`-module.

## Main results

* `ValuativeRel.AdditivePolyRing.exists_pow_pow_eq_of_perfect`: existence of `p ^ m`-th roots in
  a perfect field of characteristic `p`.
* `ValuativeRel.AdditivePolyRing.exists_right_div_mod`: **Kuhlmann, Theorem 12.4** (right
  Euclidean division in `K[ϕ]` for perfect `K`).
* `ValuativeRel.AdditivePolyRing.isPrincipal_rightIdeal`: **Kuhlmann, Theorem 12.4** (every right
  ideal of `K[ϕ]` is principal when `K` is perfect).
* `ValuativeRel.AdditivePolyRing.exists_right_inter_eq_zero_of_not_perfect`: **Kuhlmann,
  Theorem 12.4** (non-perfect counterexample: `∃ c ≠ 0, ϕ K[ϕ] ∩ c ϕ K[ϕ] = {0}`).
* `ValuativeRel.AdditivePolyRing.instModule`: **Kuhlmann, Example 12.5** (`L` as a left
  `K[ϕ]`-module).
* `ValuativeRel.AdditivePolyRing.phi_surjective_iff_perfect`,
  `ValuativeRel.AdditivePolyRing.divisible_of_isAlgClosed`,
  `ValuativeRel.AdditivePolyRing.phi_sub_one_smul_one`,
  `ValuativeRel.AdditivePolyRing.phi_sub_one_ne_zero`: properties from **Kuhlmann, Example 12.5**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 12, §12.2, Theorem 12.4 and
  Example 12.5.
-/

@[expose] public section

open Polynomial

namespace ValuativeRel

universe u

namespace AdditivePolyRing

noncomputable section

/-! ### Theorem 12.4: right Euclidean division, right PID, and non-perfect counterexample -/

section RightEuclidean

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [CharP K p] in
private theorem natDegree_val_pos {f : AdditivePolyRing p K} (hf : f ≠ 0) :
    0 < f.val.natDegree :=
  f.prop.1.natDegree_pos (Fact.out : p.Prime).pos (val_ne_zero_iff.mpr hf)

private theorem natDegree_mul_val {f g : AdditivePolyRing p K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).val.natDegree = f.val.natDegree * g.val.natDegree := by
  have hlc : f.val.leadingCoeff * g.val.leadingCoeff ^ f.val.natDegree ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hf))
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hg)))
  exact natDegree_comp_eq_of_mul_ne_zero hlc

private theorem leadingCoeff_mul_val {f g : AdditivePolyRing p K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).val.leadingCoeff = f.val.leadingCoeff * g.val.leadingCoeff ^ f.val.natDegree := by
  rw [leadingCoeff, natDegree_mul_val hf hg, val_mul]
  exact coeff_comp_degree_mul_degree (natDegree_val_pos hg).ne'

/-- In a perfect field `K` of prime characteristic `p`, every element admits a `p ^ m`-th root. -/
theorem exists_pow_pow_eq_of_perfect [PerfectField K] (m : ℕ) (a : K) :
    ∃ b : K, b ^ (p ^ m) = a := by
  have : PerfectRing K p := PerfectField.toPerfectRing p
  exact ⟨((frobeniusEquiv K p).symm^[m]) a, iterate_frobeniusEquiv_symm_pow_p_pow K p a m⟩

/-- **Kuhlmann, Theorem 12.4** (right Euclidean division): if `K` is perfect, then for all
`s, s' ∈ K[ϕ]` with `s ≠ 0`, there exist `q, r ∈ K[ϕ]` such that `s' = s * q + r` and either
`r = 0` or `r.pDeg < s.pDeg`. -/
theorem exists_right_div_mod [PerfectField K] (s s' : AdditivePolyRing p K) (hs : s ≠ 0) :
    ∃ q r : AdditivePolyRing p K, s' = s * q + r ∧ (r = 0 ∨ r.pDeg < s.pDeg) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  induction hd : s'.pDeg using Nat.strong_induction_on generalizing s' with
  | _ d ih =>
    by_cases hs' : s' = 0
    · exact ⟨0, 0, by simp [hs'], Or.inl rfl⟩
    by_cases hlt : s'.pDeg < s.pDeg
    · exact ⟨0, s', by simp, Or.inr hlt⟩
    have hle : s.pDeg ≤ s'.pDeg := Nat.le_of_not_lt hlt
    let m : ℕ := s'.pDeg - s.pDeg
    obtain ⟨b, hb⟩ :=
      exists_pow_pow_eq_of_perfect (p := p) s.pDeg (s.val.leadingCoeff⁻¹ * s'.val.leadingCoeff)
    let t : AdditivePolyRing p K := C b * phi ^ m
    have hb0 : b ≠ 0 := by
      intro h
      have h0 : s.val.leadingCoeff⁻¹ * s'.val.leadingCoeff = 0 := by
        rw [← hb, h, zero_pow (Nat.pow_pos (Fact.out : p.Prime).pos).ne']
      exact mul_ne_zero (inv_ne_zero (leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hs)))
        (leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hs')) h0
    have ht_val : t.val = Polynomial.C b * X ^ (p ^ m) := val_C_mul_phi_pow b m
    have ht0 : t ≠ 0 := val_ne_zero_iff.mp <| by
      rw [ht_val]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hb0) (pow_ne_zero _ Polynomial.X_ne_zero)
    have ht_deg : t.val.natDegree = p ^ m := by
      rw [ht_val, natDegree_C_mul_of_mul_ne_zero (by simpa using hb0), natDegree_X_pow]
    have ht_lc : t.val.leadingCoeff = b := by
      rw [ht_val, (monic_X_pow (p ^ m)).leadingCoeff_C_mul]
    have hst_deg : (s * t).val.natDegree = s'.val.natDegree := by
      rw [natDegree_mul_val hs ht0, natDegree_eq_pow_pDeg hs, ht_deg, natDegree_eq_pow_pDeg hs',
        ← pow_add]
      dsimp only [m]
      rw [add_comm, Nat.sub_add_cancel hle]
    have hst_lc : (s * t).val.leadingCoeff = s'.val.leadingCoeff := by
      rw [leadingCoeff_mul_val hs ht0, ht_lc, natDegree_eq_pow_pDeg hs, hb,
        mul_inv_cancel_left₀ (leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hs))]
    let s₁ : AdditivePolyRing p K := s' - s * t
    by_cases hs₁ : s₁ = 0
    · refine ⟨t, 0, ?_, Or.inl rfl⟩
      rw [add_zero]
      exact sub_eq_zero.mp hs₁
    have hs₁_deg_lt : s₁.val.natDegree < s'.val.natDegree := by
      have hcoeff : ∀ k, s'.val.natDegree ≤ k → s₁.val.coeff k = 0 := by
        intro k hk
        dsimp only [s₁]
        rw [val_sub, coeff_sub]
        rcases eq_or_lt_of_le hk with rfl | hgt
        · change s'.val.leadingCoeff - (s * t).val.coeff s'.val.natDegree = 0
          rw [← hst_deg]
          change s'.val.leadingCoeff - (s * t).val.leadingCoeff = 0
          rw [hst_lc, sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt hgt,
            coeff_eq_zero_of_natDegree_lt (hst_deg.symm ▸ hgt), sub_self]
      by_contra hge
      rw [not_lt] at hge
      exact val_ne_zero_iff.mpr hs₁ (leadingCoeff_eq_zero.mp (hcoeff s₁.val.natDegree hge))
    have hs₁_pDeg_lt : s₁.pDeg < d := by
      rw [← hd]
      have hpow : p ^ s₁.pDeg < p ^ s'.pDeg := by
        rwa [← natDegree_eq_pow_pDeg hs₁, ← natDegree_eq_pow_pDeg hs']
      exact (Nat.pow_lt_pow_iff_right hp1).mp hpow
    obtain ⟨q₁, r, hq₁, hr⟩ := ih s₁.pDeg hs₁_pDeg_lt s₁ rfl
    refine ⟨t + q₁, r, ?_, hr⟩
    calc s' = s * t + s₁ := by dsimp only [s₁]; abel
      _ = s * t + (s * q₁ + r) := by rw [hq₁]
      _ = s * (t + q₁) + r := by rw [mul_add, add_assoc]

/-- **Kuhlmann, Theorem 12.4** (right PID): if `K` is perfect, then every right ideal of `K[ϕ]`
is principal. -/
theorem isPrincipal_rightIdeal [PerfectField K] (I : AddSubgroup (AdditivePolyRing p K))
    (hI : ∀ x ∈ I, ∀ r : AdditivePolyRing p K, x * r ∈ I) :
    ∃ g ∈ I, ∀ x ∈ I, ∃ q : AdditivePolyRing p K, x = g * q := by
  classical
  by_cases hne : ∃ x ∈ I, x ≠ 0
  · have hdeg : ∃ d : ℕ, ∃ g ∈ I, g ≠ 0 ∧ g.pDeg = d := by
      obtain ⟨x, hxI, hx0⟩ := hne
      exact ⟨x.pDeg, x, hxI, hx0, rfl⟩
    obtain ⟨g, hgI, hg0, hgd⟩ := Nat.find_spec hdeg
    refine ⟨g, hgI, fun x hxI ↦ ?_⟩
    obtain ⟨q, r, hqr, hr⟩ := exists_right_div_mod g x hg0
    have hrI : r ∈ I := by
      have hr_eq : r = x - g * q := by rw [hqr, add_sub_cancel_left]
      rw [hr_eq]
      exact I.sub_mem hxI (hI g hgI q)
    by_cases hr0 : r = 0
    · exact ⟨q, by rw [hqr, hr0, add_zero]⟩
    · exfalso
      have hrlt : r.pDeg < g.pDeg := hr.resolve_left hr0
      exact Nat.find_min hdeg (hgd ▸ hrlt) ⟨r, hrI, hr0, rfl⟩
  · refine ⟨0, I.zero_mem, fun x hxI ↦ ⟨0, ?_⟩⟩
    have hx0 : x = 0 := by by_contra h0; exact hne ⟨x, hxI, h0⟩
    simp [hx0]

/-- **Kuhlmann, Theorem 12.4** (non-perfect counterexample): if `K` is not perfect, then there
exists `c ∈ Kˣ` such that `ϕ K[ϕ] ∩ c ϕ K[ϕ] = {0}`. -/
theorem exists_right_inter_eq_zero_of_not_perfect (hnp : ¬ ∀ a : K, ∃ b : K, b ^ p = a) :
    ∃ c : K, c ≠ 0 ∧
      ∀ x y : AdditivePolyRing p K, phi * x = (C c * phi) * y → phi * x = 0 := by
  push Not at hnp
  obtain ⟨c, hc⟩ := hnp
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc 0 (zero_pow (Fact.out : p.Prime).ne_zero)
  refine ⟨c, hc0, fun x y hxy ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  exfalso
  have hval : x.val ^ p = Polynomial.C c * y.val ^ p := by
    have h := congrArg AdditivePolyRing.val hxy
    simpa only [val_mul, val_phi, val_C, mul_comp, C_comp, pow_comp, X_comp] using h
  let k : ℕ := x.val.natDegree
  have hxk : x.val.coeff k ≠ 0 := leadingCoeff_ne_zero.mpr (val_ne_zero_iff.mpr hx)
  have hpow_coeff : ∀ g : K[X], (g ^ p).coeff (k * p) = (g.coeff k) ^ p := fun g ↦ by
    rw [← map_frobenius_expand p g, coeff_map, coeff_expand_mul (Fact.out : p.Prime).pos,
      frobenius_def]
  have hceq : (x.val.coeff k) ^ p = c * (y.val.coeff k) ^ p := by
    have h := congrArg (fun f : K[X] ↦ f.coeff (k * p)) hval
    simpa only [hpow_coeff, coeff_C_mul] using h
  have hyk : y.val.coeff k ≠ 0 := by
    intro hy0
    rw [hy0, zero_pow (Fact.out : p.Prime).ne_zero, mul_zero] at hceq
    exact pow_ne_zero p hxk hceq
  exact hc (x.val.coeff k / y.val.coeff k) <| by
    rw [div_pow, hceq, mul_div_cancel_right₀ _ (pow_ne_zero p hyk)]

end RightEuclidean

/-! ### Example 12.5: `K` and its extensions as left `K[ϕ]`-modules -/

section Module

variable {K : Type u} [Field K] {p : ℕ}

/-- **Kuhlmann, Example 12.5**: scalar action of `K[ϕ]` on any field extension `L` of `K` by
polynomial evaluation `f • x = aeval x f.val`. -/
instance instSMul (L : Type*) [Field L] [Algebra K L] : SMul (AdditivePolyRing p K) L where
  smul f x := aeval x f.val

@[simp]
theorem smul_def {L : Type*} [Field L] [Algebra K L] (f : AdditivePolyRing p K) (x : L) :
    f • x = aeval x f.val := rfl

variable [Fact p.Prime]

/-- **Kuhlmann, Example 12.5**: multiplication by `ϕ` on the `K[ϕ]`-module `K` is surjective if
and only if `K` is perfect (i.e., Frobenius is surjective on `K`). -/
theorem phi_surjective_iff_perfect :
    (∀ a : K, ∃ x : K, (phi : AdditivePolyRing p K) • x = a) ↔
      ∀ a : K, ∃ x : K, x ^ p = a := by
  simp

/-- **Kuhlmann, Example 12.5**: if `K` is algebraically closed, then `K` is a divisible
`K[ϕ]`-module, i.e., every nonzero `f ∈ K[ϕ]` acts surjectively on `K`. -/
theorem divisible_of_isAlgClosed [IsAlgClosed K] {f : AdditivePolyRing p K} (hf : f ≠ 0)
    (a : K) : ∃ x : K, f • x = a := by
  have hdeg : (f.val - Polynomial.C a).degree ≠ 0 := by
    intro h0
    have hC : f.val - Polynomial.C a = Polynomial.C ((f.val - Polynomial.C a).coeff 0) :=
      eq_C_of_degree_eq_zero h0
    have hfC : f.val = Polynomial.C ((f.val - Polynomial.C a).coeff 0 + a) := by
      calc f.val = (f.val - Polynomial.C a) + Polynomial.C a := (sub_add_cancel _ _).symm
        _ = Polynomial.C ((f.val - Polynomial.C a).coeff 0) + Polynomial.C a :=
            congrArg (· + Polynomial.C a) hC
        _ = Polynomial.C ((f.val - Polynomial.C a).coeff 0 + a) := (map_add _ _ _).symm
    exact (natDegree_val_pos hf).ne' (by rw [hfC, natDegree_C])
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective K
    (algebraMap K K).injective (f.val - Polynomial.C a) hdeg
  exact ⟨x, by simpa [smul_def, sub_eq_zero] using hx⟩

/-- **Kuhlmann, Example 12.5**: `(ϕ - 1) • 1 = 0` in the `K[ϕ]`-module `K`, witnessing that `K`
is not torsion-free as a `K[ϕ]`-module. -/
theorem phi_sub_one_smul_one : ((phi - 1 : AdditivePolyRing p K) • (1 : K)) = 0 := by
  simp

/-- **Kuhlmann, Example 12.5**: `ϕ - 1 ≠ 0` in `K[ϕ]`, since `p > 1`. -/
theorem phi_sub_one_ne_zero : (phi - 1 : AdditivePolyRing p K) ≠ 0 := by
  intro h
  have hval : (X ^ p - X : K[X]) = 0 := by
    simpa only [val_sub, val_phi, val_one, val_zero] using congrArg AdditivePolyRing.val h
  exact X_pow_sub_X_ne_zero (Fact.out : p.Prime).one_lt hval

variable [CharP K p]

/-- **Kuhlmann, Example 12.5**: every field extension `L` of `K` (in particular `K` itself) is a
left `K[ϕ]`-module under evaluation `f • x = aeval x f.val`. -/
instance instModule (L : Type*) [Field L] [Algebra K L] : Module (AdditivePolyRing p K) L where
  one_smul x := by simp
  mul_smul f g x := by simp [aeval_comp]
  smul_zero f := by simp [aeval_def, f.prop.eval₂_zero]
  smul_add f x y := by
    have : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
    exact f.prop.aeval_add x y
  add_smul f g x := by simp
  zero_smul x := by simp

end Module

end

end AdditivePolyRing

end ValuativeRel
