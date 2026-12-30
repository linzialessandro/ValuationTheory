/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.NestedBallStable

/-!
# Radii of nested balls and approximation of `X`

Radii are attained, hence monotone along nested balls. Under `NoAlgLimit`,
`X` is approximated by a constant in the eventual valuation.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

omit [IsHenselian K] in
/-- Radii are monotone along nested balls, since `centre + radius` attains the radius.
(Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.radius_le_of_le (B : NestedBalls K) {k i : K} (hki : B.le k i) :
    valuation K (B.radius k) ≤ valuation K (B.radius i) := by
  have hpt : B.centre k + B.radius k ∈ closedBall (B.centre k) (B.radius k) := by
    change (B.centre k + B.radius k - B.centre k) ≤ᵥ B.radius k
    simp
  have h1 : valuation K (B.centre k + B.radius k - B.centre i) ≤
      valuation K (B.radius i) := (valuation K).vle_iff_le.mp (hki hpt)
  have h2 : valuation K (B.centre k - B.centre i) ≤ valuation K (B.radius i) :=
    (valuation K).vle_iff_le.mp (hki (B.centre_mem k))
  have : B.radius k = (B.centre k + B.radius k - B.centre i) -
      (B.centre k - B.centre i) := by ring
  rw [this]
  exact Valuation.map_sub_le (valuation K) h1 h2

omit [IsHenselian K] in
/-- A ball missing `a` has radius strictly smaller than the distance from its centre to `a`.
(Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.radius_lt_of_not_mem (B : NestedBalls K) {i : K} {a : K}
    (ha : a ∉ closedBall (B.centre i) (B.radius i)) :
    valuation K (B.radius i) < valuation K (B.centre i - a) := by
  have : ¬ (a - B.centre i) ≤ᵥ B.radius i := ha
  have h := lt_of_not_ge fun hle ↦ this ((valuation K).vle_iff_le.mpr hle)
  rwa [← neg_sub (B.centre i) a, Valuation.map_neg] at h

/-- Every point of `K` is missed by some ball, under `NoAlgLimit`. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_not_mem (B : NestedBalls K) (hB : B.NoAlgLimit) (a : K) :
    ∃ i, a ∉ closedBall (B.centre i) (B.radius i) := by
  obtain ⟨i, hi⟩ := hB (algebraMap K (AlgebraicClosure K) a)
  exact ⟨i, fun h ↦ hi ((mem_algClosedBall_algebraMap).mpr h)⟩

/-- The stable valuation of `X - C a` is the eventual distance from `a`. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.stableVal_X_sub_C (B : NestedBalls K) (hB : B.NoAlgLimit) (a : K) :
    ∃ i, a ∉ closedBall (B.centre i) (B.radius i) ∧
      B.stableVal (Polynomial.X - Polynomial.C a) =
        valuation K (B.centre i - a) := by
  obtain ⟨i, hi⟩ := B.exists_not_mem hB a
  refine ⟨i, hi, ?_⟩
  have hne : Polynomial.X - Polynomial.C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hav : B.Avoids i (Polynomial.X - Polynomial.C a) := by
    intro r hr
    let := absoluteValuativeRel K
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, roots_X_sub_C,
      Multiset.mem_singleton] at hr
    subst hr
    exact fun h ↦ hi ((mem_algClosedBall_algebraMap).mp h)
  rw [B.stableVal_eq_of_le hB hne hav (subset_rfl : B.le i i), eval_sub, eval_X, eval_C]

/-- `X` is approximated by the centre of a ball missing `0`. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_stableVal_X_sub_C_lt (B : NestedBalls K) (hB : B.NoAlgLimit) :
    ∃ c : K, B.stableVal (Polynomial.X - Polynomial.C c) < B.stableVal Polynomial.X := by
  obtain ⟨i, hi, hval⟩ := B.stableVal_X_sub_C hB 0
  refine ⟨B.centre i, ?_⟩
  obtain ⟨j, hj, hval0⟩ := B.stableVal_X_sub_C hB (B.centre i)
  -- `w (X) = v (centre i)`
  have hX : B.stableVal Polynomial.X = valuation K (B.centre i) := by
    have := hval
    rw [Polynomial.C_0, sub_zero, sub_zero] at this
    exact this
  rw [hval0, hX]
  have hji : B.le j i := by
    rcases B.nested j i with h | h
    · exact h
    · exact (hj (h (B.centre_mem i))).elim
  have hdist : valuation K (B.centre j - B.centre i) ≤ valuation K (B.radius i) :=
    (valuation K).vle_iff_le.mp (hji (B.centre_mem j))
  have hrad : valuation K (B.radius i) < valuation K (B.centre i - 0) :=
    B.radius_lt_of_not_mem hi
  rw [sub_zero] at hrad
  exact hdist.trans_lt hrad

omit [ValuativeRel K] [IsHenselian K] in
/-- `K(X)` is a proper extension of `K`. (Kuhlmann, Theorem 8.28) -/
lemma ratFunc_algebraMap_not_surjective :
    ¬ Function.Surjective (algebraMap K (RatFunc K)) := by
  intro h
  obtain ⟨c, hc⟩ := h RatFunc.X
  exact RatFunc.transcendental_X (K := K) (hc ▸ isAlgebraic_algebraMap c)

end ValuativeRel
