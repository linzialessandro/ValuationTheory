/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AdditivePolynomial
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Characterization of additive polynomials (Kuhlmann, §12.1)

This file formalizes **Kuhlmann, Chapter 12, §12.1** (Lemma 12.1, Theorem 12.2, and
Corollary 12.3): the characterization of additive polynomials over a field `K` of exponential
characteristic `p` (`ExpChar K p`) as the polynomials whose evaluation is additive on all
extension fields of `K` (and, more sharply, on any nonempty finite subset of cardinality at least
`f.natDegree` in some extension field).

## Main definitions

* `ValuativeRel.IsAdditivelyEvaluating`: a polynomial `f ∈ K[X]` satisfies Kuhlmann's condition
  `(12.1)`, i.e. `aeval (a + b) f = aeval a f + aeval b f` for all `a, b` in every extension
  field `L` of `K`.
* `ValuativeRel.rootAddSubgroupOfExpChar`: the additive subgroup of roots of an additive
  polynomial in `AlgebraicClosure K` (for arbitrary `ExpChar K p`).

## Main results

* `ValuativeRel.isAdditivePolynomial_of_aeval_add_on_finset`,
  `ValuativeRel.isAdditivelyEvaluating_of_aeval_add_on_finset`: **Kuhlmann, Lemma 12.1**.
  Note: the nonempty hypothesis `A.Nonempty` (equivalently `max 1 f.natDegree ≤ A.card`) is
  included to rule out the vacuous `A = ∅` case for nonzero constant polynomials.
* `ValuativeRel.isAdditivelyEvaluating_iff_isAdditivePolynomial`: **Kuhlmann, Theorem 12.2**.
* `ValuativeRel.rootSet_isAddSubgroup_of_isAdditivePolynomial`,
  `ValuativeRel.isAdditivePolynomial_of_rootSet_closed_add_of_separable`:
  **Kuhlmann, Corollary 12.3 (a)**.
* `ValuativeRel.isAdditivePolynomial_of_aeval_add_of_card_le`,
  `ValuativeRel.isAdditivePolynomial_of_aeval_add_of_infinite`:
  **Kuhlmann, Corollary 12.3 (b)**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 12, §12.1, Lemma 12.1,
  Theorem 12.2, and Corollary 12.3.
-/

@[expose] public section

open Polynomial

namespace ValuativeRel

universe u

/-! ### Definition (Kuhlmann, (12.1)) -/

/-- **Kuhlmann, §12.1, (12.1)**: a polynomial `f ∈ K[X]` is *additively evaluating* if its
evaluation map is additive on every extension field `L` of `K`. -/
def IsAdditivelyEvaluating {K : Type u} [Field K] (f : K[X]) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra K L] (a b : L), aeval (a + b) f = aeval a f + aeval b f

/-! ### Binomial and polynomial translation helpers -/

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, n ≠ 0 → ∃ r m : ℕ, n = p ^ r * m ∧ ¬ p ∣ m := fun n ↦
  Nat.strong_induction_on n fun n ih hn ↦ by
    by_cases hdvd : p ∣ n
    · obtain ⟨k, rfl⟩ := hdvd
      have hk0 : k ≠ 0 := right_ne_zero_of_mul hn
      have hlt : k < p * k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk0) hp.one_lt
      obtain ⟨r, m, rfl, hm⟩ := ih k hlt hk0
      exact ⟨r + 1, m, by rw [pow_succ', mul_assoc], hm⟩
    · exact ⟨0, n, by simp, hdvd⟩

/-- If `p` is prime and `n ≥ 1` is not a power of `p`, then there exists `0 < k < n` such that
`p ∤ n.choose k`. Proved by comparing the `X ^ (p ^ r)`-coefficient of
`(X + 1) ^ (p ^ r * m) = (X ^ (p ^ r) + 1) ^ m` over `ZMod p`. -/
private lemma exists_choose_not_dvd_of_not_is_pow {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ ∃ i : ℕ, n = p ^ i) : ∃ k : ℕ, 0 < k ∧ k < n ∧ ¬ p ∣ n.choose k := by
  have hp : p.Prime := Fact.out
  obtain ⟨r, m, hnm, hpm⟩ := exists_pow_mul_not_dvd hp n (by omega)
  have hm0 : m ≠ 0 := by
    rintro rfl; rw [mul_zero] at hnm; omega
  have hm1 : m ≠ 1 := by
    rintro rfl; rw [mul_one] at hnm; exact hnot ⟨r, hnm⟩
  have hm_gt : 1 < m := by omega
  have hk_pos : 0 < p ^ r := Nat.pow_pos hp.pos
  have hk_lt : p ^ r < n := by rw [hnm]; exact lt_mul_of_one_lt_right hk_pos hm_gt
  refine ⟨p ^ r, hk_pos, hk_lt, fun hdvd ↦ ?_⟩
  have : CharP (ZMod p)[X] p := charP_of_injective_ringHom C_injective p
  have hpoly : (X + 1 : (ZMod p)[X]) ^ n = (X ^ (p ^ r) + 1) ^ m := by
    rw [hnm, pow_mul, add_pow_char_pow, one_pow]
  have hlhs : ((X + 1 : (ZMod p)[X]) ^ n).coeff (p ^ r) = (n.choose (p ^ r) : ZMod p) := by
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (p ^ r)]
    · rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ (p ^ r)), coeff_C_mul,
        coeff_X_pow_self, mul_one]
    · intro j _ hj
      rw [one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ j), coeff_C_mul, coeff_X_pow]
      simp [hj.symm]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk_lt)) hnotmem
  have hrhs : ((X ^ (p ^ r) + 1 : (ZMod p)[X]) ^ m).coeff (p ^ r) = (m : ZMod p) := by
    rw [add_pow, finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [pow_one, one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ (p ^ r)), coeff_C_mul,
        coeff_X_pow_self, mul_one, Nat.choose_one_right]
    · intro j _ hj
      have hne : p ^ r ≠ p ^ r * j := fun h ↦
        hj (Nat.eq_of_mul_eq_mul_left hk_pos (by simpa using h)).symm
      rw [← pow_mul, one_pow, mul_one, ← C_eq_natCast, mul_comm (X ^ (p ^ r * j)), coeff_C_mul,
        coeff_X_pow]
      simp [hne]
    · intro hnotmem
      exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
  have heq : (n.choose (p ^ r) : ZMod p) = (m : ZMod p) := by rw [← hlhs, hpoly, hrhs]
  have hzero : (m : ZMod p) = 0 := by
    rw [← heq, CharP.cast_eq_zero_iff (ZMod p) p]
    exact hdvd
  exact hpm ((CharP.cast_eq_zero_iff (ZMod p) p m).mp hzero)

private lemma coeff_comp_X_add_C {R : Type*} [CommRing R] (g : R[X]) (a : R) (k : ℕ) :
    (g.comp (X + C a)).coeff k =
      ∑ j ∈ Finset.range (g.natDegree + 1), g.coeff j * (j.choose k : R) * a ^ (j - k) := by
  have hsum : g.comp (X + C a) =
      ∑ j ∈ Finset.range (g.natDegree + 1), C (g.coeff j) * (X + C a) ^ j := by
    conv_lhs => rw [g.as_sum_range]
    change (compRingHom (X + C a)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coe_compRingHom_apply, ← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
  rw [hsum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, add_pow, finsetSum_coeff, mul_assoc]
  congr 1
  by_cases hkj : k ≤ j
  · rw [Finset.sum_eq_single k]
    · rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ k), coeff_C_mul,
        coeff_X_pow_self, mul_one, mul_comm]
    · intro i _ hik
      rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ i), coeff_C_mul,
        coeff_X_pow]
      simp [hik.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)) hnot
  · have hlt : j < k := Nat.lt_of_not_ge hkj
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : k ≠ i := by have := Finset.mem_range.mp hi; omega
    rw [← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul, mul_comm (X ^ i), coeff_C_mul,
      coeff_X_pow]
    simp [hne]

/-! ### Lemma 12.1 and Theorem 12.2 -/

/-- Every additive polynomial over a field `K` of exponential characteristic `p` is additively
evaluating on every extension field of `K` (reverse direction of **Kuhlmann, Theorem 12.2**). -/
theorem IsAdditivePolynomial.isAdditivelyEvaluating {K : Type u} [Field K] {p : ℕ}
    [hExp : ExpChar K p] {f : K[X]} (hf : IsAdditivePolynomial p f) :
    IsAdditivelyEvaluating f := by
  intro L _ _ a b
  cases hExp with
  | zero =>
    simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨i, rfl⟩ := hf.1 n hn
    simp [one_pow, mul_add]
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have : CharP L p := charP_of_injective_ringHom (algebraMap K L).injective p
    exact hf.aeval_add a b

/-- **Kuhlmann, Lemma 12.1** (structural form): if `f ∈ K[X]` is additively evaluating on a
nonempty finite subset `A` of an extension field `L / K` with `f.natDegree ≤ A.card`, then `f` is
an additive `p`-polynomial (where `p` is the exponential characteristic of `K`). -/
theorem isAdditivePolynomial_of_aeval_add_on_finset {K : Type*} [Field K] {p : ℕ}
    [hExp : ExpChar K p] {L : Type*} [Field L] [Algebra K L] {f : K[X]} {A : Finset L}
    (hAne : A.Nonempty) (hA : f.natDegree ≤ A.card)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, aeval (a + b) f = aeval a f + aeval b f) :
    IsAdditivePolynomial p f := by
  by_cases hf0 : f = 0
  · subst hf0; exact isAdditivePolynomial_zero
  let fL : L[X] := f.map (algebraMap K L)
  have hfL_eval : ∀ x : L, fL.eval x = aeval x f := fun x ↦ by rw [eval_map, aeval_def]
  have hfL_deg : fL.natDegree = f.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ (by simp [leadingCoeff_ne_zero.mpr hf0])
  have hf_deg_pos : 0 < f.natDegree := by
    by_contra hle
    have hd0 : f.natDegree = 0 := by omega
    obtain ⟨a, ha⟩ := hAne
    have hfC : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hd0
    have hca := hadd a ha a ha
    rw [hfC, aeval_C, aeval_C] at hca
    have h0 : algebraMap K L (f.coeff 0) = 0 := by
      have : algebraMap K L (f.coeff 0) + 0 = algebraMap K L (f.coeff 0) +
          algebraMap K L (f.coeff 0) := by simpa using hca
      exact (add_left_cancel this).symm
    have hc0 : f.coeff 0 = 0 :=
      (algebraMap K L).injective (h0.trans (map_zero (algebraMap K L)).symm)
    rw [hc0, map_zero] at hfC
    exact hf0 hfC
  have hfL_deg_pos : 0 < fL.natDegree := hfL_deg ▸ hf_deg_pos
  have hha_zero : ∀ a ∈ A, fL.comp (X + C a) - fL - C (fL.eval a) = 0 := by
    intro a ha
    set haPoly : L[X] := fL.comp (X + C a) - fL - C (fL.eval a)
    have hha_coeff : ∀ k, fL.natDegree ≤ k → haPoly.coeff k = 0 := by
      intro k hk
      dsimp only [haPoly]
      have hk0 : k ≠ 0 := by omega
      rw [coeff_sub, coeff_sub, coeff_comp_X_add_C, coeff_C]
      simp only [hk0, ↓reduceIte, sub_zero]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Finset.sum_eq_single fL.natDegree]
        · rw [Nat.choose_self, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one, sub_self]
        · intro j hj hne
          have hjlt : j < fL.natDegree := by have := Finset.mem_range.mp hj; omega
          rw [Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero, mul_zero, zero_mul]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
      · rw [coeff_eq_zero_of_natDegree_lt hlt, sub_zero]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjlt : j < k := by have := Finset.mem_range.mp hj; omega
        rw [Nat.choose_eq_zero_of_lt hjlt, Nat.cast_zero, mul_zero, zero_mul]
    have hha_deg : haPoly.natDegree < fL.natDegree := by
      by_contra hge
      rw [not_lt] at hge
      have h0 : haPoly = 0 := leadingCoeff_eq_zero.mp (hha_coeff haPoly.natDegree hge)
      rw [h0, natDegree_zero] at hge
      omega
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' haPoly A (fun b hb ↦ ?_)
      (hha_deg.trans_le (hfL_deg ▸ hA))
    simp only [haPoly, eval_sub, eval_comp, eval_add, eval_X, eval_C, hfL_eval]
    rw [add_comm b a, hadd a ha b hb]
    ring
  have hf_coeff_zero : f.coeff 0 = 0 := by
    obtain ⟨a₀, ha₀⟩ := hAne
    have h0 := congrArg (eval 0) (hha_zero a₀ ha₀)
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_C, zero_add, eval_zero] at h0
    rw [sub_right_comm, sub_self, zero_sub, neg_eq_zero] at h0
    dsimp only [fL] at h0
    rw [← coeff_zero_eq_eval_zero, coeff_map] at h0
    exact (algebraMap K L).injective (h0.trans (map_zero (algebraMap K L)).symm)
  have hPk_zero : ∀ k : ℕ, 0 < k →
      (∑ j ∈ Finset.range (fL.natDegree + 1),
        C (fL.coeff j * (j.choose k : L)) * X ^ (j - k)) - C (fL.coeff k) = 0 := by
    intro k hk
    set Pk : L[X] := (∑ j ∈ Finset.range (fL.natDegree + 1),
      C (fL.coeff j * (j.choose k : L)) * X ^ (j - k)) - C (fL.coeff k)
    have hPk_coeff : ∀ m, fL.natDegree ≤ m → Pk.coeff m = 0 := by
      intro m hm
      dsimp only [Pk]
      have hm0 : m ≠ 0 := by omega
      rw [coeff_sub, finsetSum_coeff, coeff_C]
      simp only [hm0, ↓reduceIte, sub_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : m ≠ j - k := by have := Finset.mem_range.mp hj; omega
      rw [coeff_C_mul, coeff_X_pow]
      simp [hne]
    have hPk_deg : Pk.natDegree < fL.natDegree := by
      by_contra hge
      rw [not_lt] at hge
      have h0 : Pk = 0 := leadingCoeff_eq_zero.mp (hPk_coeff Pk.natDegree hge)
      rw [h0, natDegree_zero] at hge
      omega
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Pk A (fun a ha ↦ ?_)
      (hPk_deg.trans_le (hfL_deg ▸ hA))
    have heval : Pk.eval a = (fL.comp (X + C a)).coeff k - fL.coeff k := by
      dsimp only [Pk]
      rw [eval_sub, eval_finsetSum, eval_C, coeff_comp_X_add_C]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [heval]
    have hck := congrArg (fun q : L[X] ↦ q.coeff k) (hha_zero a ha)
    have hk0 : k ≠ 0 := by omega
    rw [coeff_sub, coeff_sub, coeff_C, coeff_zero] at hck
    simp only [hk0, ↓reduceIte, sub_zero] at hck
    exact hck
  have hchoose_zero : ∀ j k : ℕ, 0 < k → k < j → f.coeff j * (j.choose k : K) = 0 := by
    intro j k hk hkj
    by_cases hj : j ≤ fL.natDegree
    · have hjk := congrArg (fun q : L[X] ↦ q.coeff (j - k)) (hPk_zero k hk)
      have hjk0 : j - k ≠ 0 := by omega
      rw [coeff_sub, finsetSum_coeff, coeff_C, coeff_zero] at hjk
      simp only [hjk0, ↓reduceIte, sub_zero] at hjk
      rw [Finset.sum_eq_single j] at hjk
      · rw [coeff_C_mul, coeff_X_pow_self, mul_one] at hjk
        apply (algebraMap K L).injective
        rw [map_zero, map_mul, map_natCast, ← coeff_map]
        exact hjk
      · intro i _ hij
        by_cases hik : i < k
        · rw [Nat.choose_eq_zero_of_lt hik, Nat.cast_zero, mul_zero, map_zero, zero_mul,
            coeff_zero]
        · have hne : j - k ≠ i - k := by omega
          rw [coeff_C_mul, coeff_X_pow]
          simp [hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · have hgt : f.natDegree < j := by rw [← hfL_deg]; omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  refine ⟨fun n hn ↦ ?_, hf_coeff_zero⟩
  have hfn : f.coeff n ≠ 0 := mem_support_iff.mp hn
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this; exact hfn hf_coeff_zero
  cases hExp with
  | zero =>
    by_cases hn1 : n = 1
    · exact ⟨0, by simp [hn1]⟩
    · have hmul := hchoose_zero n 1 zero_lt_one (by omega)
      rw [Nat.choose_one_right] at hmul
      have hcast : (n : K) = 0 := (mul_eq_zero.mp hmul).resolve_left hfn
      exact absurd (Nat.cast_eq_zero.mp hcast) (by omega)
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    by_contra hnot
    obtain ⟨k, hk0, hkn, hndvd⟩ := exists_choose_not_dvd_of_not_is_pow (p := p) hn_pos hnot
    have hmul := hchoose_zero n k hk0 hkn
    have hcast : (n.choose k : K) = 0 := (mul_eq_zero.mp hmul).resolve_left hfn
    exact hndvd ((CharP.cast_eq_zero_iff K p _).mp hcast)

/-- **Kuhlmann, Lemma 12.1** (evaluation form): if `f ∈ K[X]` is additively evaluating on a
nonempty finite subset `A` of an extension field `L / K` with `f.natDegree ≤ A.card`, then `f` is
additively evaluating on every extension field of `K`. -/
theorem isAdditivelyEvaluating_of_aeval_add_on_finset {K : Type u} [Field K] {p : ℕ}
    [ExpChar K p] {L : Type*} [Field L] [Algebra K L] {f : K[X]} {A : Finset L}
    (hAne : A.Nonempty) (hA : f.natDegree ≤ A.card)
    (hadd : ∀ a ∈ A, ∀ b ∈ A, aeval (a + b) f = aeval a f + aeval b f) :
    IsAdditivelyEvaluating f :=
  (isAdditivePolynomial_of_aeval_add_on_finset (p := p) hAne hA hadd).isAdditivelyEvaluating

/-- **Kuhlmann, Theorem 12.2**: a polynomial `f ∈ K[X]` over a field `K` of exponential
characteristic `p` is additively evaluating on all extension fields of `K` if and only if it is
an additive `p`-polynomial. -/
theorem isAdditivelyEvaluating_iff_isAdditivePolynomial {K : Type u} [Field K] {p : ℕ}
    [ExpChar K p] (f : K[X]) : IsAdditivelyEvaluating f ↔ IsAdditivePolynomial p f := by
  refine ⟨fun hf ↦ ?_, IsAdditivePolynomial.isAdditivelyEvaluating⟩
  let g : ℕ → RatFunc K := fun n ↦ algebraMap K[X] (RatFunc K) (X ^ n)
  have hg_inj : Function.Injective g := fun m n h ↦ by
    have hpoly : (X : K[X]) ^ m = X ^ n := IsFractionRing.injective K[X] (RatFunc K) h
    simpa using congrArg natDegree hpoly
  let A : Finset (RatFunc K) := (Finset.range (f.natDegree + 1)).map ⟨g, hg_inj⟩
  have hAne : A.Nonempty :=
    ⟨g 0, Finset.mem_map.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  have hAcard : f.natDegree ≤ A.card := by
    rw [Finset.card_map, Finset.card_range]
    exact Nat.le_succ _
  exact isAdditivePolynomial_of_aeval_add_on_finset hAne hAcard fun a _ b _ ↦ hf (RatFunc K) a b

/-! ### Corollary 12.3 -/

/-- The additive subgroup of roots of an additive polynomial in `AlgebraicClosure K` (for arbitrary
`ExpChar K p`, covering both characteristic `0` and prime characteristic `p`). -/
def rootAddSubgroupOfExpChar {K : Type u} [Field K] {p : ℕ} [ExpChar K p]
    {f : K[X]} (hf : IsAdditivePolynomial p f) : AddSubgroup (AlgebraicClosure K) where
  carrier := {x : AlgebraicClosure K | aeval x f = 0}
  zero_mem' := by simp [aeval_def, hf.eval₂_zero]
  add_mem' {x y} hx hy := by
    change aeval (x + y) f = 0
    rw [hf.isAdditivelyEvaluating (AlgebraicClosure K) x y, hx, hy, add_zero]
  neg_mem' {x} hx := by
    change aeval (-x) f = 0
    have h0 : aeval (x + (-x)) f = 0 := by simp [aeval_def, hf.eval₂_zero]
    rw [hf.isAdditivelyEvaluating (AlgebraicClosure K) x (-x), hx, zero_add] at h0
    exact h0

/-- **Kuhlmann, Corollary 12.3 (a)** (forward direction): the roots of an additive polynomial
over `K` in `AlgebraicClosure K` form an additive subgroup. -/
theorem rootSet_isAddSubgroup_of_isAdditivePolynomial {K : Type u} [Field K] {p : ℕ}
    [ExpChar K p] {f : K[X]} (hf : IsAdditivePolynomial p f) :
    ∃ S : AddSubgroup (AlgebraicClosure K),
      (S : Set (AlgebraicClosure K)) = {x : AlgebraicClosure K | aeval x f = 0} :=
  ⟨rootAddSubgroupOfExpChar hf, rfl⟩

/-- **Kuhlmann, Corollary 12.3 (a)** (converse): if `f ∈ K[X]` is nonzero and separable, and its
set of roots in `AlgebraicClosure K` is nonempty and closed under addition, then `f` is an
additive `p`-polynomial. -/
theorem isAdditivePolynomial_of_rootSet_closed_add_of_separable {K : Type u} [Field K] {p : ℕ}
    [ExpChar K p] {f : K[X]} (hf0 : f ≠ 0) (hsep : f.Separable)
    (hne : ({x : AlgebraicClosure K | aeval x f = 0}).Nonempty)
    (hclosed : ∀ a b : AlgebraicClosure K,
      aeval a f = 0 → aeval b f = 0 → aeval (a + b) f = 0) :
    IsAdditivePolynomial p f := by
  classical
  let fL : (AlgebraicClosure K)[X] := f.map (algebraMap K (AlgebraicClosure K))
  have hfL0 : fL ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap K (AlgebraicClosure K)).injective).mpr hf0
  let A : Finset (AlgebraicClosure K) := fL.roots.toFinset
  have hmem : ∀ x : AlgebraicClosure K, x ∈ A ↔ aeval x f = 0 := fun x ↦ by
    simp only [A, Multiset.mem_toFinset, mem_roots hfL0, IsRoot.def, fL, eval_map, aeval_def]
  obtain ⟨x₀, hx₀⟩ := hne
  have hAne : A.Nonempty := ⟨x₀, (hmem x₀).mpr hx₀⟩
  have hAcard : A.card = f.natDegree := by
    dsimp only [A, fL]
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
      IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  refine isAdditivePolynomial_of_aeval_add_on_finset hAne (le_of_eq hAcard.symm)
    fun a ha b hb ↦ ?_
  have ha0 : aeval a f = 0 := (hmem a).mp ha
  have hb0 : aeval b f = 0 := (hmem b).mp hb
  rw [hclosed a b ha0 hb0, ha0, hb0, add_zero]

/-- **Kuhlmann, Corollary 12.3 (b)** (cardinality form): if `f ∈ K[X]` is additively evaluating
on an extension field `L / K` with `f.natDegree ≤ Nat.card L`, then `f` is an additive
`p`-polynomial. -/
theorem isAdditivePolynomial_of_aeval_add_of_card_le {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    {L : Type*} [Field L] [Algebra K L] {f : K[X]} (hcard : f.natDegree ≤ Nat.card L)
    (hadd : ∀ a b : L, aeval (a + b) f = aeval a f + aeval b f) :
    IsAdditivePolynomial p f := by
  rcases finite_or_infinite L with _ | _
  · have : Fintype L := Fintype.ofFinite L
    exact isAdditivePolynomial_of_aeval_add_on_finset (A := Finset.univ)
      ⟨0, Finset.mem_univ 0⟩ (by simpa [Nat.card_eq_fintype_card] using hcard)
      (fun a _ b _ ↦ hadd a b)
  · let A : Finset L := (Finset.range (f.natDegree + 1)).map (Infinite.natEmbedding L)
    have hAcard : A.card = f.natDegree + 1 := by rw [Finset.card_map, Finset.card_range]
    exact isAdditivePolynomial_of_aeval_add_on_finset (A := A)
      (Finset.card_pos.mp (by omega)) (by omega) (fun a _ b _ ↦ hadd a b)

/-- **Kuhlmann, Corollary 12.3 (b)** (infinite-field form): if `f ∈ K[X]` is additively
evaluating on an infinite extension field `L / K`, then `f` is an additive `p`-polynomial. -/
theorem isAdditivePolynomial_of_aeval_add_of_infinite {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    {L : Type*} [Field L] [Algebra K L] [Infinite L] {f : K[X]}
    (hadd : ∀ a b : L, aeval (a + b) f = aeval a f + aeval b f) :
    IsAdditivePolynomial p f := by
  let A : Finset L := (Finset.range (f.natDegree + 1)).map (Infinite.natEmbedding L)
  have hAcard : A.card = f.natDegree + 1 := by rw [Finset.card_map, Finset.card_range]
  exact isAdditivePolynomial_of_aeval_add_on_finset (A := A)
    (Finset.card_pos.mp (by omega)) (by omega) (fun a _ b _ ↦ hadd a b)

end ValuativeRel
