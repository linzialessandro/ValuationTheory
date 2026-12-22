/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.PolyBall
public import FundamentalInequality.Tame.CoarseningExtension

/-!
# Polynomial valuation on balls, via the algebraic closure

Every polynomial splits over the algebraic closure. Distances from a
closed ball to an exterior root remain constant after extending the
valuation.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.6.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- Closed ball in the algebraic closure. -/
noncomputable def algClosedBall (c γ : K) : Set K̃ :=
  letI := absoluteValuativeRel K
  {z | (z - algebraMap K K̃ c) ≤ᵥ algebraMap K K̃ γ}

lemma mem_algClosedBall_algebraMap {c γ x : K} :
    algebraMap K K̃ x ∈ algClosedBall c γ ↔ x ∈ closedBall c γ := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  change (algebraMap K K̃ x - algebraMap K K̃ c) ≤ᵥ algebraMap K K̃ γ ↔
    (x - c) ≤ᵥ γ
  rw [← map_sub]
  exact ValuativeExtension.vle_iff_vle (A := K) (B := K̃) (x - c) γ

end ValuativeRel
