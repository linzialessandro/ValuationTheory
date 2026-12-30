/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.BallStability
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Constant valuation of split polynomials on balls avoiding roots

If a polynomial splits and a closed ball contains none of its roots,
the valuation of its values is constant on that ball.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.6.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

omit [ValuativeRel K] in

/-- Helper for Kuhlmann §8.6.. -/
lemma eval_eq_leadingCoeff_mul_prod_roots {f : K[X]}
    (hsplit : f.Splits) (x : K) :
    f.eval x =
      f.leadingCoeff * (f.roots.map fun r ↦ x - r).prod := by
  exact hsplit.eval_eq_prod_roots x

/-- Helper for Kuhlmann §8.6.. -/
lemma valuation_eval_eq_of_splits_of_avoids_roots
    {c γ x : K} {f : K[X]} (hf : f ≠ 0) (hsplit : f.Splits)
    (hx : x ∈ closedBall c γ)
    (havoid : ∀ y ∈ closedBall c γ, ¬ f.IsRoot y) :
    valuation K (f.eval x) = valuation K (f.eval c) := by
  have hc : c ∈ closedBall c γ := by
    change (c - c) ≤ᵥ γ
    simp
  have hprod (z : K) (_hz : z ∈ closedBall c γ) :
      valuation K (f.eval z) =
        valuation K f.leadingCoeff *
          (f.roots.map fun r ↦ valuation K (z - r)).prod := by
    rw [eval_eq_leadingCoeff_mul_prod_roots hsplit, map_mul,
      map_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod x hx, hprod c hc]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  have hrroot : f.IsRoot r := (mem_roots hf).mp hr
  have hrball : r ∉ closedBall c γ := fun h ↦ havoid r h hrroot
  exact valuation_sub_eq_of_not_mem_closedBall hx hrball

end ValuativeRel
