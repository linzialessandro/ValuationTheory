/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Perfect
public import ValuationTheory.Tame.ArtinSchreier

/-!
# Additive (`p`-)polynomials and `p`-closed fields (Kuhlmann, §13.11)

This file develops the basic theory of additive (`p`-)polynomials and `p`-closed (additively
closed) fields, preparing for Kaplansky's theorem (Theorem 13.51) in Kuhlmann, §13.11.

## Main definitions

* `ValuativeRel.IsPPolynomial p f`: every exponent in `f.support` is a power of `p`.
* `ValuativeRel.IsAdditivePolynomial p f`: `IsPPolynomial p f ∧ f.coeff 0 = 0`.
* `ValuativeRel.IsPClosed p K`: for every nonzero additive `p`-polynomial `A ∈ K[X]` and every
  `c : K`, the polynomial `A - C c` has a root in `K` (Kuhlmann, §13.11).

## Main results

* `ValuativeRel.IsAdditivePolynomial.eval_add`, `eval_neg`, `eval_sub`, `eval_natCast_mul`,
  `eval_zmod_mul`: evaluation of an additive `p`-polynomial in characteristic `p` is additive
  and linear over the prime field `𝔽_p`, so its roots in any extension form an additive
  subgroup (Kuhlmann, Corollary 12.3 (a)).
* `ValuativeRel.IsPPolynomial.derivative_eq_C`, `separable_of_coeff_one_ne_zero`: the formal
  derivative of an additive `p`-polynomial is `C (A.coeff 1)`, so it is separable whenever
  `A.coeff 1 ≠ 0`.
* `ValuativeRel.IsPClosed.perfectField`: every `p`-closed field of characteristic `p` is
  perfect (Kuhlmann, §13.11).
* `ValuativeRel.IsPClosed.isArtinSchreierClosed`: every `p`-closed field is Artin–Schreier
  closed (Kuhlmann, §13.11).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11 (and Corollary 12.3 (a)).
-/

@[expose] public section

open Polynomial

namespace ValuativeRel

/-! ### Definitions -/

/-- A polynomial `f ∈ R[X]` whose support consists exclusively of powers of `p`
(`∀ n ∈ f.support, ∃ i, n = p ^ i`). For `p > 0`, every such polynomial automatically has zero
constant term (see `isAdditivePolynomial_iff_isPPolynomial`). In Kuhlmann, §13.11, a general
`p`-polynomial has the form `A + C c` with `A` additive. -/
def IsPPolynomial (p : ℕ) {R : Type*} [Semiring R] (f : R[X]) : Prop :=
  ∀ n ∈ f.support, ∃ i : ℕ, n = p ^ i

/-- An **additive `p`-polynomial** over `R` (Kuhlmann, §13.11): a polynomial `f ∈ R[X]` whose
support consists of powers of `p` and whose constant term vanishes (`f.coeff 0 = 0`). -/
def IsAdditivePolynomial (p : ℕ) {R : Type*} [Semiring R] (f : R[X]) : Prop :=
  IsPPolynomial p f ∧ f.coeff 0 = 0

/-- A field `K` is **`p`-closed** (also called **additively closed** in Theorem 13.51;
Kuhlmann, §13.11) if for every nonzero additive `p`-polynomial `A ∈ K[X]` and every `c : K`,
the polynomial `A - C c` has a root in `K`. The hypothesis `A ≠ 0` is needed because the zero
polynomial is additive, while `0 - C c` has no root for `c ≠ 0`. -/
def IsPClosed (p : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ A : K[X], IsAdditivePolynomial p A → A ≠ 0 → ∀ c : K, ∃ x : K, (A - C c).eval x = 0

/-! ### Closure properties and examples -/

section Basic

variable {R : Type*} [Semiring R] {p : ℕ}

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_iff_isPPolynomial (hp : 0 < p) {f : R[X]} :
    IsAdditivePolynomial p f ↔ IsPPolynomial p f :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, by
    by_contra h0
    obtain ⟨i, hi⟩ := h 0 (mem_support_iff.mpr h0)
    exact (Nat.pow_pos hp).ne hi⟩⟩

/-- Helper for Kuhlmann §13.11. -/
theorem isPPolynomial_zero : IsPPolynomial p (0 : R[X]) := by simp [IsPPolynomial]

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_zero : IsAdditivePolynomial p (0 : R[X]) :=
  ⟨isPPolynomial_zero, coeff_zero 0⟩

/-- Helper for Kuhlmann §13.11. -/
theorem isPPolynomial_C_mul_X_pow_pow (c : R) (i : ℕ) : IsPPolynomial p (C c * X ^ p ^ i) :=
  fun _ hn ↦ ⟨i, mem_support_C_mul_X_pow hn⟩

/-- Helper for Kuhlmann §13.11. -/
theorem isPPolynomial_X_pow_pow (i : ℕ) : IsPPolynomial p (X ^ p ^ i : R[X]) := by
  simpa only [C_1, one_mul] using isPPolynomial_C_mul_X_pow_pow (p := p) (1 : R) i

/-- Helper for Kuhlmann §13.11. -/
theorem isPPolynomial_X : IsPPolynomial p (X : R[X]) := by
  simpa only [pow_zero, pow_one] using isPPolynomial_X_pow_pow (p := p) (R := R) 0

/-- Helper for Kuhlmann §13.11. -/
theorem isPPolynomial_X_pow : IsPPolynomial p (X ^ p : R[X]) := by
  simpa only [pow_one] using isPPolynomial_X_pow_pow (p := p) (R := R) 1

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_C_mul_X_pow_pow (hp : 0 < p) (c : R) (i : ℕ) :
    IsAdditivePolynomial p (C c * X ^ p ^ i) :=
  (isAdditivePolynomial_iff_isPPolynomial hp).mpr (isPPolynomial_C_mul_X_pow_pow c i)

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_X_pow_pow (hp : 0 < p) (i : ℕ) :
    IsAdditivePolynomial p (X ^ p ^ i : R[X]) :=
  (isAdditivePolynomial_iff_isPPolynomial hp).mpr (isPPolynomial_X_pow_pow i)

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_X (hp : 0 < p) : IsAdditivePolynomial p (X : R[X]) :=
  (isAdditivePolynomial_iff_isPPolynomial hp).mpr isPPolynomial_X

/-- Helper for Kuhlmann §13.11. -/
theorem isAdditivePolynomial_X_pow (hp : 0 < p) : IsAdditivePolynomial p (X ^ p : R[X]) :=
  (isAdditivePolynomial_iff_isPPolynomial hp).mpr isPPolynomial_X_pow

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.add {f g : R[X]} (hf : IsPPolynomial p f) (hg : IsPPolynomial p g) :
    IsPPolynomial p (f + g) := by
  intro n hn; rw [mem_support_iff, coeff_add] at hn
  by_cases hfn : f.coeff n = 0
  · rw [hfn, zero_add] at hn; exact hg n (mem_support_iff.mpr hn)
  · exact hf n (mem_support_iff.mpr hfn)

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.add {f g : R[X]} (hf : IsAdditivePolynomial p f)
    (hg : IsAdditivePolynomial p g) : IsAdditivePolynomial p (f + g) :=
  ⟨hf.1.add hg.1, by rw [coeff_add, hf.2, hg.2, add_zero]⟩

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.C_mul {f : R[X]} (c : R) (hf : IsPPolynomial p f) :
    IsPPolynomial p (C c * f) := fun n hn ↦
  hf n (mem_support_iff.mpr (right_ne_zero_of_mul (by rwa [mem_support_iff, coeff_C_mul] at hn)))

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.C_mul {f : R[X]} (c : R) (hf : IsAdditivePolynomial p f) :
    IsAdditivePolynomial p (C c * f) :=
  ⟨hf.1.C_mul c, by rw [coeff_C_mul, hf.2, mul_zero]⟩

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.map {S : Type*} [Semiring S] {f : R[X]} (hf : IsPPolynomial p f)
    (φ : R →+* S) : IsPPolynomial p (f.map φ) := by
  intro n hn; rw [mem_support_iff, coeff_map] at hn
  exact hf n (mem_support_iff.mpr fun h0 ↦ hn (by rw [h0, map_zero]))

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.map {S : Type*} [Semiring S] {f : R[X]}
    (hf : IsAdditivePolynomial p f) (φ : R →+* S) : IsAdditivePolynomial p (f.map φ) :=
  ⟨hf.1.map φ, by rw [coeff_map, hf.2, map_zero]⟩

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.neg {S : Type*} [Ring S] {f : S[X]} (hf : IsPPolynomial p f) :
    IsPPolynomial p (-f) := fun n hn ↦
  hf n (mem_support_iff.mpr (by rwa [mem_support_iff, coeff_neg, neg_ne_zero] at hn))

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.neg {S : Type*} [Ring S] {f : S[X]}
    (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (-f) :=
  ⟨hf.1.neg, by rw [coeff_neg, hf.2, neg_zero]⟩

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.sub {S : Type*} [Ring S] {f g : S[X]}
    (hf : IsPPolynomial p f) (hg : IsPPolynomial p g) : IsPPolynomial p (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.sub {S : Type*} [Ring S] {f g : S[X]}
    (hf : IsAdditivePolynomial p f) (hg : IsAdditivePolynomial p g) :
    IsAdditivePolynomial p (f - g) :=
  ⟨hf.1.sub hg.1, by rw [coeff_sub, hf.2, hg.2, sub_zero]⟩

/-- The Artin–Schreier operator polynomial `X ^ p - X` is additive (Kuhlmann, §13.11). -/
theorem isAdditivePolynomial_X_pow_sub_X {S : Type*} [Ring S] (hp : 0 < p) :
    IsAdditivePolynomial p (X ^ p - X : S[X]) :=
  (isAdditivePolynomial_X_pow hp).sub (isAdditivePolynomial_X hp)

/-- Expanding a `p`-polynomial by `p` (`X ↦ X ^ p`) yields a `p`-polynomial. (Kuhlmann, §13.11) -/
theorem IsPPolynomial.expand {S : Type*} [CommSemiring S] (hp : 0 < p) {f : S[X]}
    (hf : IsPPolynomial p f) : IsPPolynomial p (Polynomial.expand S p f) := by
  intro n hn; rw [mem_support_iff, coeff_expand hp] at hn
  split_ifs at hn with hdiv
  · obtain ⟨i, hi⟩ := hf (n / p) (mem_support_iff.mpr hn)
    exact ⟨i + 1, by rw [pow_succ, ← hi, Nat.div_mul_cancel hdiv]⟩
  · exact (hn rfl).elim

/-- Expanding an additive `p`-polynomial by `p` yields an additive `p`-polynomial.
(Kuhlmann, §13.11) -/
theorem IsAdditivePolynomial.expand {S : Type*} [CommSemiring S] (hp : 0 < p) {f : S[X]}
    (hf : IsAdditivePolynomial p f) : IsAdditivePolynomial p (Polynomial.expand S p f) :=
  (isAdditivePolynomial_iff_isPPolynomial hp).mpr (hf.1.expand hp)

end Basic

/-! ### Evaluation, prime-field linearity, and root subgroups -/

section Evaluation

variable {R S : Type*} {p : ℕ}

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_zero [Semiring R] {f : R[X]}
    (hf : IsAdditivePolynomial p f) : f.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hf.2]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_zero [Semiring R] [Semiring S] {f : R[X]}
    (hf : IsAdditivePolynomial p f) (φ : R →+* S) : f.eval₂ φ 0 = 0 := by
  rw [eval₂_at_zero, hf.2, map_zero]

/-- In characteristic `p`, evaluation of a `p`-polynomial in any commutative `R`-semiring `S`
is additive (Kuhlmann, §13.11). -/
theorem IsPPolynomial.eval₂_add [Semiring R] [CommSemiring S] [Fact p.Prime] [CharP S p]
    {f : R[X]} (hf : IsPPolynomial p f) (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := by
  simp only [eval₂_eq_sum, Polynomial.sum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hf n hn
  rw [add_pow_char_pow, mul_add]

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.eval_add [CommSemiring R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsPPolynomial p f) (x y : R) : f.eval (x + y) = f.eval x + f.eval y :=
  hf.eval₂_add (RingHom.id R) x y

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_add [Semiring R] [CommSemiring S] [Fact p.Prime] [CharP S p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x + y) = f.eval₂ φ x + f.eval₂ φ y := hf.1.eval₂_add φ x y

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_add [CommSemiring R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (x y : R) : f.eval (x + y) = f.eval x + f.eval y :=
  hf.1.eval_add x y

/-- Kuhlmann, Lemma 12.26. -/
theorem IsAdditivePolynomial.aeval_add [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fact p.Prime] [CharP S p] {f : R[X]} (hf : IsAdditivePolynomial p f) (x y : S) :
    aeval (x + y) f = aeval x f + aeval y f := by
  simp only [aeval_def]; exact hf.eval₂_add (algebraMap R S) x y

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_neg [Semiring R] [CommRing S] [Fact p.Prime] [CharP S p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (φ : R →+* S) (x : S) :
    f.eval₂ φ (-x) = -f.eval₂ φ x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← hf.eval₂_add, neg_add_cancel, hf.eval₂_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_neg [CommRing R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (x : R) : f.eval (-x) = -f.eval x :=
  hf.eval₂_neg (RingHom.id R) x

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_sub [Semiring R] [CommRing S] [Fact p.Prime] [CharP S p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (φ : R →+* S) (x y : S) :
    f.eval₂ φ (x - y) = f.eval₂ φ x - f.eval₂ φ y := by
  rw [sub_eq_add_neg, hf.eval₂_add, hf.eval₂_neg, ← sub_eq_add_neg]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_sub [CommRing R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (x y : R) : f.eval (x - y) = f.eval x - f.eval y :=
  hf.eval₂_sub (RingHom.id R) x y

/-- Any scalar `c` fixed by Frobenius (`c ^ p = c`, in particular any element of the prime
field `𝔽_p`) commutes with evaluation of a `p`-polynomial. (Kuhlmann, §13.11) -/
theorem IsPPolynomial.eval₂_mul_of_pow_eq [Semiring R] [CommSemiring S]
    {f : R[X]} (hf : IsPPolynomial p f) (φ : R →+* S) {c : S} (hc : c ^ p = c) (x : S) :
    f.eval₂ φ (c * x) = c * f.eval₂ φ x := by
  have hpow : ∀ i : ℕ, c ^ p ^ i = c := fun i ↦ by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, hc]
  simp only [eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨i, rfl⟩ := hf n hn
  rw [mul_pow, hpow i, mul_left_comm]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_mul_of_pow_eq [CommSemiring R]
    {f : R[X]} (hf : IsAdditivePolynomial p f) {c : R} (hc : c ^ p = c) (x : R) :
    f.eval (c * x) = c * f.eval x := hf.1.eval₂_mul_of_pow_eq (RingHom.id R) hc x

/-- Evaluation of an additive `p`-polynomial is linear over the prime field `𝔽_p`.
(Kuhlmann, §13.11) -/
theorem IsAdditivePolynomial.eval₂_zmod_mul [Semiring R] [CommRing S] [Fact p.Prime] [CharP S p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (φ : R →+* S) (c : ZMod p) (x : S) :
    f.eval₂ φ (ZMod.castHom (dvd_refl p) S c * x) =
      ZMod.castHom (dvd_refl p) S c * f.eval₂ φ x :=
  hf.1.eval₂_mul_of_pow_eq φ (by rw [← map_pow, ZMod.pow_card]) x

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_zmod_mul [CommRing R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (c : ZMod p) (x : R) :
    f.eval (ZMod.castHom (dvd_refl p) R c * x) = ZMod.castHom (dvd_refl p) R c * f.eval x :=
  hf.eval₂_zmod_mul (RingHom.id R) c x

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_natCast_mul [Semiring R] [CommSemiring S]
    [Fact p.Prime] [CharP S p] {f : R[X]} (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (n : ℕ) (x : S) : f.eval₂ φ ((n : S) * x) = n * f.eval₂ φ x := by
  induction n with
  | zero => simp [hf.2]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hf.eval₂_add, ih, add_mul, one_mul]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_natCast_mul [CommSemiring R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (n : ℕ) (x : R) :
    f.eval ((n : R) * x) = n * f.eval x := hf.eval₂_natCast_mul (RingHom.id R) n x

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_intCast_mul [Semiring R] [CommRing S]
    [Fact p.Prime] [CharP S p] {f : R[X]} (hf : IsAdditivePolynomial p f)
    (φ : R →+* S) (m : ℤ) (x : S) : f.eval₂ φ ((m : S) * x) = m * f.eval₂ φ x := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hf.eval₂_natCast_mul φ n x
  | negSucc n => simp only [Int.cast_negSucc, neg_mul, hf.eval₂_neg, hf.eval₂_natCast_mul]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_intCast_mul [CommRing R] [Fact p.Prime] [CharP R p]
    {f : R[X]} (hf : IsAdditivePolynomial p f) (m : ℤ) (x : R) :
    f.eval ((m : R) * x) = m * f.eval x := hf.eval₂_intCast_mul (RingHom.id R) m x

/-- **Kuhlmann, Corollary 12.3 (a)**: the roots of an additive `p`-polynomial in any extension
ring `S` of characteristic `p` form an additive subgroup of `S`. -/
def IsAdditivePolynomial.rootAddSubgroup [Semiring R] [CommRing S] [Fact p.Prime] [CharP S p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) (φ : R →+* S) : AddSubgroup S where
  carrier := {x : S | A.eval₂ φ x = 0}
  zero_mem' := hA.eval₂_zero φ
  add_mem' hx hy := by change A.eval₂ φ (_ + _) = 0; rw [hA.eval₂_add, hx, hy, add_zero]
  neg_mem' hx := by change A.eval₂ φ (-_) = 0; rw [hA.eval₂_neg, hx, neg_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_add_eq_zero [CommSemiring R] [Fact p.Prime] [CharP R p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) {x y : R}
    (hx : A.eval x = 0) (hy : A.eval y = 0) : A.eval (x + y) = 0 := by
  rw [hA.eval_add, hx, hy, add_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_neg_eq_zero [CommRing R] [Fact p.Prime] [CharP R p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) {x : R}
    (hx : A.eval x = 0) : A.eval (-x) = 0 := by rw [hA.eval_neg, hx, neg_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval_sub_eq_zero [CommRing R] [Fact p.Prime] [CharP R p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) {x y : R}
    (hx : A.eval x = 0) (hy : A.eval y = 0) : A.eval (x - y) = 0 := by
  rw [hA.eval_sub, hx, hy, sub_zero]

/-- Shifting a root of `A - C d` by a root of `A` yields another root of `A - C d`
(Kuhlmann, §13.11, proof of Theorem 13.51). -/
theorem IsAdditivePolynomial.eval_add_of_eval_eq_zero [CommSemiring R] [Fact p.Prime] [CharP R p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) {b a d : R}
    (hb : A.eval b = d) (ha : A.eval a = 0) : A.eval (b + a) = d := by
  rw [hA.eval_add, hb, ha, add_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.eval₂_add_of_eval₂_eq_zero [Semiring R] [CommSemiring S]
    [Fact p.Prime] [CharP S p] {A : R[X]} (hA : IsAdditivePolynomial p A) (φ : R →+* S)
    {b a d : S} (hb : A.eval₂ φ b = d) (ha : A.eval₂ φ a = 0) : A.eval₂ φ (b + a) = d := by
  rw [hA.eval₂_add, hb, ha, add_zero]

/-- The difference of two roots of `A - C c` is a root of `A` (Kuhlmann, §13.11). -/
theorem IsAdditivePolynomial.eval_sub_eq_zero_of_eval_sub_C_eq_zero [CommRing R]
    [Fact p.Prime] [CharP R p] {A : R[X]} (hA : IsAdditivePolynomial p A) {c b b' : R}
    (hb : (A - C c).eval b = 0) (hb' : (A - C c).eval b' = 0) : A.eval (b' - b) = 0 := by
  simp only [Polynomial.eval_sub, eval_C, sub_eq_zero] at hb hb'
  rw [hA.eval_sub, hb', hb, sub_self]

end Evaluation

/-! ### Derivative, separability, degree, and number of roots -/

section DerivativeAndRoots

variable {p : ℕ}

/-- In characteristic `p`, the formal derivative of a `p`-polynomial `A` is the constant
polynomial `C (A.coeff 1)` (Kuhlmann, §13.11). -/
theorem IsPPolynomial.derivative_eq_C {R : Type*} [Semiring R] [CharP R p]
    {A : R[X]} (hA : IsPPolynomial p A) : A.derivative = C (A.coeff 1) := by
  ext n; rw [coeff_derivative]
  cases n with
  | zero => simp
  | succ k =>
    rw [coeff_C_succ]
    by_cases hc : A.coeff (k + 1 + 1) = 0
    · rw [hc, zero_mul]
    · obtain ⟨i, hi⟩ := hA (k + 1 + 1) (mem_support_iff.mpr hc)
      cases i with
      | zero => rw [pow_zero] at hi; omega
      | succ j =>
        have hdvd : p ∣ k + 1 + 1 := ⟨p ^ j, by rw [hi, pow_succ']⟩
        rw [← Nat.cast_succ, (CharP.cast_eq_zero_iff R p (k + 1 + 1)).mpr hdvd, mul_zero]

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.derivative_eq_C {R : Type*} [Semiring R] [CharP R p]
    {A : R[X]} (hA : IsAdditivePolynomial p A) : A.derivative = C (A.coeff 1) :=
  hA.1.derivative_eq_C

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.derivative_sub_C {R : Type*} [Ring R] [CharP R p]
    {A : R[X]} (hA : IsPPolynomial p A) (c : R) : (A - C c).derivative = C (A.coeff 1) := by
  rw [derivative_sub, derivative_C, sub_zero, hA.derivative_eq_C]

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.separable_of_isUnit_coeff_one {R : Type*} [CommSemiring R] [CharP R p]
    {A : R[X]} (hA : IsPPolynomial p A) (h1 : IsUnit (A.coeff 1)) : A.Separable := by
  obtain ⟨u, hu⟩ := h1
  rw [separable_def', hA.derivative_eq_C, ← hu]
  exact ⟨0, C u.inv, by rw [zero_mul, zero_add, ← map_mul, u.inv_val, map_one]⟩

/-- An additive `p`-polynomial over a field of characteristic `p` with nonzero linear coefficient
is separable (Kuhlmann, §13.11). -/
theorem IsPPolynomial.separable_of_coeff_one_ne_zero {K : Type*} [Field K] [CharP K p]
    {A : K[X]} (hA : IsPPolynomial p A) (h1 : A.coeff 1 ≠ 0) : A.Separable :=
  hA.separable_of_isUnit_coeff_one h1.isUnit

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.separable_of_coeff_one_ne_zero {K : Type*} [Field K] [CharP K p]
    {A : K[X]} (hA : IsAdditivePolynomial p A) (h1 : A.coeff 1 ≠ 0) : A.Separable :=
  hA.1.separable_of_coeff_one_ne_zero h1

/-- Helper for Kuhlmann §13.11. -/
theorem IsAdditivePolynomial.separable_sub_C {K : Type*} [Field K] [CharP K p]
    {A : K[X]} (hA : IsAdditivePolynomial p A) (h1 : A.coeff 1 ≠ 0) (c : K) :
    (A - C c).Separable := by
  rw [separable_def', hA.1.derivative_sub_C c]
  exact ⟨0, C (A.coeff 1)⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ h1, map_one]⟩

/-- Every nonzero `p`-polynomial has degree equal to a power of `p`. (Kuhlmann, §13.11) -/
theorem IsPPolynomial.exists_natDegree_eq_pow {R : Type*} [Semiring R]
    {f : R[X]} (hf : IsPPolynomial p f) (hf0 : f ≠ 0) : ∃ i : ℕ, f.natDegree = p ^ i :=
  hf f.natDegree (natDegree_mem_support_of_nonzero hf0)

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.natDegree_pos {R : Type*} [Semiring R] (hp : 0 < p)
    {f : R[X]} (hf : IsPPolynomial p f) (hf0 : f ≠ 0) : 0 < f.natDegree := by
  obtain ⟨i, hi⟩ := hf.exists_natDegree_eq_pow hf0; rw [hi]; exact Nat.pow_pos hp

/-- Helper for Kuhlmann §13.11. -/
theorem IsPPolynomial.sub_C_ne_zero {R : Type*} [Ring R] (hp : 0 < p)
    {f : R[X]} (hf : IsPPolynomial p f) (hf0 : f ≠ 0) (c : R) : f - C c ≠ 0 := by
  intro h
  have h0 : f.natDegree = 0 := by rw [sub_eq_zero.mp h, natDegree_C]
  exact (hf.natDegree_pos hp hf0).ne' h0

/-- A `p`-polynomial whose support is contained in `{p ^ i | i ≤ n}` has degree at most `p ^ n`.
(Kuhlmann, §13.11) -/
theorem natDegree_le_pow_of_support {R : Type*} [Semiring R] {n : ℕ} (hp : 0 < p)
    {f : R[X]} (hf : ∀ m ∈ f.support, ∃ i ≤ n, m = p ^ i) : f.natDegree ≤ p ^ n := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · obtain ⟨i, hi, heq⟩ := hf f.natDegree (natDegree_mem_support_of_nonzero hf0)
    rw [heq]; exact Nat.pow_le_pow_right hp hi

/-- A `p`-polynomial over an integral domain with support in `{p ^ i | i ≤ n}` has at most
`p ^ n` roots counted with multiplicity. (Kuhlmann, §13.11) -/
theorem card_roots_le_pow_of_support {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hp : 0 < p)
    {f : R[X]} (hf : ∀ m ∈ f.support, ∃ i ≤ n, m = p ^ i) : Multiset.card f.roots ≤ p ^ n :=
  (Polynomial.card_roots' f).trans (natDegree_le_pow_of_support hp hf)

/-- Any finite set of roots of a nonzero `p`-polynomial with support in `{p ^ i | i ≤ n}` has
cardinality at most `p ^ n`. (Kuhlmann, §13.11) -/
theorem card_le_pow_of_isRoot {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hp : 0 < p)
    {f : R[X]} (hf0 : f ≠ 0) (hf : ∀ m ∈ f.support, ∃ i ≤ n, m = p ^ i)
    {Z : Finset R} (hZ : ∀ x ∈ Z, f.eval x = 0) : Z.card ≤ p ^ n :=
  (card_le_degree_of_subset_roots fun x hx ↦ (mem_roots hf0).mpr (hZ x hx)).trans
    (natDegree_le_pow_of_support hp hf)

end DerivativeAndRoots

/-! ### `p`-closed fields (Kuhlmann, §13.11) -/

section PClosed

/-- In a `p`-closed field `K`, every nonzero additive `p`-polynomial `A ∈ K[X]` has surjective
evaluation map `K → K` (Kuhlmann, §13.11). -/
theorem IsPClosed.eval_surjective {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    {A : K[X]} (hA : IsAdditivePolynomial p A) (hA0 : A ≠ 0) : Function.Surjective A.eval := by
  intro c
  obtain ⟨x, hx⟩ := hK A hA hA0 c
  exact ⟨x, sub_eq_zero.mp (by simpa only [eval_sub, eval_C] using hx)⟩

/-- Helper for Kuhlmann §13.11. -/
theorem IsPClosed.range_eval_eq_univ {p : ℕ} {K : Type*} [Field K] (hK : IsPClosed p K)
    {A : K[X]} (hA : IsAdditivePolynomial p A) (hA0 : A ≠ 0) : Set.range A.eval = Set.univ :=
  (hK.eval_surjective hA hA0).range_eq

/-- Helper for Kuhlmann §13.11. -/
theorem isPClosed_iff_eval_surjective {p : ℕ} {K : Type*} [Field K] :
    IsPClosed p K ↔
      ∀ A : K[X], IsAdditivePolynomial p A → A ≠ 0 → Function.Surjective A.eval := by
  refine ⟨fun hK A hA hA0 ↦ hK.eval_surjective hA hA0, fun h A hA hA0 c ↦ ?_⟩
  obtain ⟨x, hx⟩ := h A hA hA0 c; exact ⟨x, by simp [hx]⟩

/-- Every `p`-closed field of characteristic `p` is a perfect ring of characteristic `p`, since
`X ^ p` is a nonzero additive `p`-polynomial (Kuhlmann, §13.11). -/
theorem IsPClosed.perfectRing {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (hK : IsPClosed p K) : PerfectRing K p := by
  refine PerfectRing.ofSurjective K p fun c ↦ ?_
  obtain ⟨x, hx⟩ := hK.eval_surjective (isAdditivePolynomial_X_pow hp.out.pos)
    (monic_X_pow p).ne_zero c
  exact ⟨x, by simpa [frobenius_def] using hx⟩

/-- **Kuhlmann, §13.11**: every `p`-closed field of characteristic `p` is perfect. -/
theorem IsPClosed.perfectField {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (hK : IsPClosed p K) : PerfectField K := by
  have : PerfectRing K p := hK.perfectRing
  exact PerfectRing.toPerfectField K p

/-- **Kuhlmann, §13.11**: every `p`-closed field is Artin–Schreier closed, since `X ^ p - X` is
a nonzero additive `p`-polynomial. -/
theorem IsPClosed.isArtinSchreierClosed {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K]
    (hK : IsPClosed p K) : IsArtinSchreierClosed p K := by
  intro c
  obtain ⟨x, hx⟩ := hK.eval_surjective (isAdditivePolynomial_X_pow_sub_X hp.out.pos)
    (X_pow_sub_X_ne_zero hp.out.one_lt) c
  exact ⟨x, by simpa only [eval_sub, eval_pow, eval_X] using hx⟩

end PClosed

end ValuativeRel

/-!
### Summary (Kuhlmann, §13.11 — Additive polynomials and `p`-closed fields)

Proved in this file:
* Definitions `IsPPolynomial`, `IsAdditivePolynomial`, and `IsPClosed`.
* Closure of `IsPPolynomial` / `IsAdditivePolynomial` under `0`, `C c * X ^ p ^ i`, `X ^ p ^ i`,
  `X`, `X ^ p`, `X ^ p - X`, `+`, `-`, `C c * ·`, `Polynomial.map`, and `Polynomial.expand`.
* Additivity and `𝔽_p`-linearity of evaluation (`eval`, `eval₂`, `aeval`), root subgroup
  `IsAdditivePolynomial.rootAddSubgroup` (Corollary 12.3 (a)), and root-shifting lemmas for
  `A - C c`.
* Derivative `A.derivative = C (A.coeff 1)`, separability when `A.coeff 1 ≠ 0` (also for
  `A - C c`), degree bounds (`natDegree_le_pow_of_support`), and root count bounds
  (`card_roots_le_pow_of_support`, `card_le_pow_of_isRoot`).
* Characterization `isPClosed_iff_eval_surjective`, surjectivity / full range of evaluation for
  nonzero additive polynomials, `IsPClosed.perfectField`, and `IsPClosed.isArtinSchreierClosed`.
* Unfinished lemmas: none.
-/
