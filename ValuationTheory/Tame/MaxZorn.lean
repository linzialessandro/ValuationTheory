/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionBound
public import Mathlib.Order.Zorn

/-!
# Zorn existence of a maximal ambient immediate extension

Chains of ambient immediate extensions are bounded by their unions.
Zorn's lemma therefore produces a maximal ambient immediate extension
of `(K, v)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

instance : Nonempty (MaxImm (K := K)) :=
  ⟨baseMaxImm⟩

/-- Every nonempty chain of ambient immediate extensions is bounded
above by its union. (Kuhlmann, Theorem 8.22) -/
theorem bddAbove_maxImm_chain {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    BddAbove c :=
  ⟨chainUnionImm hc hne, fun _ hA ↦ le_chainUnionImm hc hne hA⟩

/-- **Kuhlmann, Theorem 8.22** (ambient form): there is a maximal
ambient immediate extension of `(K, v)`. -/
theorem exists_isMax_maxImm :
    ∃ M : MaxImm (K := K), IsMax M :=
  zorn_le_nonempty fun _c hc hne ↦ bddAbove_maxImm_chain hc hne

end ValuativeRel
