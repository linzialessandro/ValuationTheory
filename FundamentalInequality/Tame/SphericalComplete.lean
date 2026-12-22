/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.MaximalHenselian
public import FundamentalInequality.Tame.CoarseningImmediate

/-!
# Spherical completeness and maximal fields

A valued field is spherically complete when every nested family of closed
balls has nonempty intersection. Spherical completeness implies
maximality.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Closed ball with centre `c` and radius `valuation γ`. -/
def closedBall (c γ : K) : Set K :=
  {a | (a - c) ≤ᵥ γ}

lemma mem_closedBall {c γ a : K} :
    a ∈ closedBall c γ ↔ (a - c) ≤ᵥ γ :=
  Iff.rfl

/-- Nested family of closed balls indexed by centres. -/
def IsNestedBallFamily (B : K → Set K) : Prop :=
  ∀ c d : K, B c ⊆ B d ∨ B d ⊆ B c

/-- `(K, v)` is spherically complete when every nested family of closed
balls with the finite intersection property, here encoded as a nested
family of nonempty balls, has nonempty intersection. -/
def IsSphericallyComplete : Prop :=
  ∀ (B : K → Set K),
    (∀ c, (B c).Nonempty) →
      IsNestedBallFamily B →
        (⋂ c, B c).Nonempty

/-- Balls cut out by an element of an immediate extension. -/
noncomputable def approxBall {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (x : L) (c : K) : Set K :=
  {a | algebraMap K L (a - c) ≤ᵥ (x - algebraMap K L c)}

end ValuativeRel
