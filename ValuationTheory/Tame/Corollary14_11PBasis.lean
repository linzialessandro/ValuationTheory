/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_11
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Valuation comparison for the monomials `1, t, …, t^{p-1}`

Helper lemmas for the valuation `p`-basis clause of **Kuhlmann, Corollary 14.11**.
The values of `c^p t^i` and `d^p t^j` are distinct whenever `i ≠ j` lie in
`{0, …, p-1}` and `c, d ≠ 0`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.11.
-/

@[expose] public section

open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

variable (k : Type u) [Field k] {p : ℕ}

/-- The standard monomials `1, t, …, t^{p-1}` in `k(t)`. (Kuhlmann, Corollary 14.11) -/
noncomputable def ratFuncPBasis (i : Fin p) : RatFunc k :=
  RatFunc.X ^ (i : ℕ)

/-- Kuhlmann, Corollary 14.11. -/
theorem ratFuncPBasis_ne_zero (i : Fin p) : ratFuncPBasis k (p := p) i ≠ 0 :=
  pow_ne_zero _ RatFunc.X_ne_zero

/-- The `t`-adic value of `t^i` is `exp (-i)`. (Kuhlmann, Corollary 14.11) -/
theorem valued_ratFunc_X_pow (i : ℕ) :
    (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (RatFunc.X ^ i) =
      WithZero.exp (-(i : ℤ)) := by
  rw [map_pow, valued_ratFunc_X, ← WithZero.exp_nsmul]
  simp

/-- If `i, j < p` and `c, d ≠ 0`, then `v(c^p t^i) = v(d^p t^j)` forces `i = j`.
(Kuhlmann, Corollary 14.11) -/
theorem eq_of_valued_pthPower_mul_ratFuncPBasis_eq [Fact p.Prime]
    {i j : Fin p} {c d : RatFunc k} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (c ^ p * ratFuncPBasis k i) =
      (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (d ^ p * ratFuncPBasis k j)) :
    i = j := by
  have hc0 : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) c ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hc
  have hd0 : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) d ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr hd
  have hXi : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (ratFuncPBasis k i) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (ratFuncPBasis_ne_zero k i)
  have hXj : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (ratFuncPBasis k j) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (ratFuncPBasis_ne_zero k j)
  have hlog := congrArg WithZero.log h
  rw [map_mul, map_mul, map_pow, map_pow, WithZero.log_mul (pow_ne_zero _ hc0) hXi,
    WithZero.log_mul (pow_ne_zero _ hd0) hXj, WithZero.log_pow, WithZero.log_pow] at hlog
  simp only [ratFuncPBasis, valued_ratFunc_X_pow, WithZero.log_exp] at hlog
  have hlog' :
      (p : ℤ) * WithZero.log ((Valued.v : Valuation (RatFunc k) ℤᵐ⁰) c) - i =
        (p : ℤ) * WithZero.log ((Valued.v : Valuation (RatFunc k) ℤᵐ⁰) d) - j := by
    simpa [RatFunc.v_def, nsmul_eq_mul, sub_eq_add_neg] using hlog
  have hdiv : (p : ℤ) ∣ ((j : ℕ) - (i : ℕ) : ℤ) := by
    refine ⟨WithZero.log ((Valued.v : Valuation (RatFunc k) ℤᵐ⁰) d) -
      WithZero.log ((Valued.v : Valuation (RatFunc k) ℤᵐ⁰) c), ?_⟩
    linarith
  have hi : (i : ℕ) < p := i.2
  have hj : (j : ℕ) < p := j.2
  clear hlog' hlog h hc hd hc0 hd0 hXi hXj
  have hdiff : ((j : ℕ) : ℤ) - i = 0 := by
    refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv ?_
    have hi' : (i : ℤ) < p := Int.ofNat_lt.mpr hi
    have hj' : (j : ℤ) < p := Int.ofNat_lt.mpr hj
    have hi0 : (0 : ℤ) ≤ i := Int.natCast_nonneg _
    have hj0 : (0 : ℤ) ≤ j := Int.natCast_nonneg _
    have : (((j : ℕ) : ℤ) - i).natAbs < p := by
      omega
    simpa using this
  exact Fin.ext (by omega)

end ValuativeRel

end
