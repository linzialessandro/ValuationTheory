/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusImage
public import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Valuation comparison under Frobenius

Raising to the `p`-th power identifies values on `K^{1/p}` with values on `K`.
This comparison preserves the valuative order.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Frobenius raises algebraic-closure values to the `p`-th power. (Kuhlmann, Lemma 14.1) -/
theorem valuation_pthRootFieldEquiv (x : pthRootField K) :
    letI := algebraicClosureValuativeRel K
    valuation (AlgebraicClosure K)
        (algebraMap K (AlgebraicClosure K) (pthRootFieldEquiv x)) =
      valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p := by
  let := algebraicClosureValuativeRel K
  have hx : algebraMap K (AlgebraicClosure K) (pthRootFieldEquiv x) =
      (x : AlgebraicClosure K) ^ p :=
    algebraMap_pthRootToBase x
  rw [hx, map_pow]

/-- `p`-th powers reflect the order on a linearly ordered commutative group with
zero. (Kuhlmann, Lemma 14.1) -/
theorem pow_le_pow_iff_of_charP
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} :
    a ^ p ≤ b ^ p ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le
    (Nat.Prime.ne_zero (Fact.out : p.Prime))

/-- Frobenius preserves and reflects valuative comparisons. (Kuhlmann, Lemma 14.1) -/
theorem pthRootFieldEquiv_valuation_le_iff (x y : pthRootField K) :
    letI := algebraicClosureValuativeRel K
    valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ≤
        valuation (AlgebraicClosure K) (y : AlgebraicClosure K) ↔
      valuation K (pthRootFieldEquiv x) ≤
        valuation K (pthRootFieldEquiv y) := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  have hpow :
      valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ≤
          valuation (AlgebraicClosure K) (y : AlgebraicClosure K) ↔
        valuation (AlgebraicClosure K) (x : AlgebraicClosure K) ^ p ≤
          valuation (AlgebraicClosure K) (y : AlgebraicClosure K) ^ p :=
    (pow_le_pow_iff_of_charP (p := p)).symm
  rw [hpow, ← valuation_pthRootFieldEquiv, ← valuation_pthRootFieldEquiv,
    ← mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K),
    ← mapValueGroupWithZero_valuation (A := K) (B := AlgebraicClosure K)]
  exact (mapValueGroupWithZero_strictMono (A := K)
    (B := AlgebraicClosure K)).le_iff_le

end ValuativeRel
