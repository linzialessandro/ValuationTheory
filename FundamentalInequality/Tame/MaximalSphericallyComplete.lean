/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.NestedBallAlgLimit
public import FundamentalInequality.Tame.MaximalHenselian
public import FundamentalInequality.Tame.SphericalComplete

/-!
# Maximal valued fields are spherically complete

The converse direction of Kuhlmann, Theorem 8.28: if a nested family of
closed balls has empty intersection, then either `K(X)` or a simple
algebraic extension is a proper immediate extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Theorem 8.28** (converse): a maximal valued field is
spherically complete. -/
theorem IsMaximalField.isSphericallyComplete (hK : IsMaximalField K) :
    IsSphericallyComplete (K := K) := by
  let : IsHenselian K := hK.isHenselian
  intro c γ _hnested hnest
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let B : NestedBalls K :=
    { centre := c
      radius := γ
      nonempty := _hnested
      nested := hnest }
  have hemptyB : (⋂ i, closedBall (B.centre i) (B.radius i)) = ∅ := hempty
  by_cases hno : B.NoAlgLimit
  · let := B.ratFuncValuativeRel hno
    have := B.ratFuncValuativeExtension hno
    have himm := B.isImmediate_ratFunc hno
    exact ratFunc_algebraMap_not_surjective (K := K) (hK (RatFunc K) himm)
  · have hhas : B.HasAlgLimit := B.not_noAlgLimit_iff.mp hno
    obtain ⟨α, hα, hmin⟩ := B.exists_minDegree_algLimit hhas
    let := adjoinSimpleValuativeRel (K := K) α
    have := adjoinSimpleValuativeExtension (K := K) α
    have himm := B.isImmediate_adjoin_algLimit hα hmin
    exact B.adjoin_algLimit_not_surjective hemptyB hα hmin
      (hK K⟮α⟯ himm)

end ValuativeRel
