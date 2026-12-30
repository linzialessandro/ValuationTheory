/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PolyBall
public import ValuationTheory.Tame.CoarseningExtension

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

/-- Closed ball in the algebraic closure. (Kuhlmann, §8.6.) -/
noncomputable def algClosedBall (c γ : K) : Set K̃ :=
  letI := absoluteValuativeRel K
  {z | (z - algebraMap K K̃ c) ≤ᵥ algebraMap K K̃ γ}

/-- Helper for Kuhlmann §8.6.. -/
lemma mem_algClosedBall_algebraMap {c γ x : K} :
    algebraMap K K̃ x ∈ algClosedBall c γ ↔ x ∈ closedBall c γ := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  change (algebraMap K K̃ x - algebraMap K K̃ c) ≤ᵥ algebraMap K K̃ γ ↔
    (x - c) ≤ᵥ γ
  rw [← map_sub]
  exact ValuativeExtension.vle_iff_vle (A := K) (B := K̃) (x - c) γ

/-- Helper for Kuhlmann §8.6.. -/
lemma valuation_sub_eq_of_not_mem_algClosedBall {c γ x : K} {r : K̃}
    (hx : algebraMap K K̃ x ∈ algClosedBall c γ)
    (hr : r ∉ algClosedBall c γ) :
    letI := absoluteValuativeRel K
    valuation K̃ (algebraMap K K̃ x - r) =
      valuation K̃ (algebraMap K K̃ c - r) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hx' : valuation K̃ (algebraMap K K̃ x - algebraMap K K̃ c) ≤
      valuation K̃ (algebraMap K K̃ γ) :=
    (valuation K̃).vle_iff_le.mp hx
  have hr' : ¬ valuation K̃ (r - algebraMap K K̃ c) ≤
      valuation K̃ (algebraMap K K̃ γ) := by
    intro h
    exact hr ((valuation K̃).vle_iff_le.mpr h)
  have hlt : valuation K̃ (algebraMap K K̃ γ) <
      valuation K̃ (r - algebraMap K K̃ c) :=
    lt_of_not_ge hr'
  have hlt' : valuation K̃ (algebraMap K K̃ x - algebraMap K K̃ c) <
      valuation K̃ (algebraMap K K̃ c - r) := by
    have : valuation K̃ (algebraMap K K̃ c - r) =
        valuation K̃ (r - algebraMap K K̃ c) := by
      rw [← neg_sub, Valuation.map_neg]
    rw [this]
    exact hx'.trans_lt hlt
  have hxr : algebraMap K K̃ x - r =
      (algebraMap K K̃ x - algebraMap K K̃ c) +
        (algebraMap K K̃ c - r) := by
    ring
  rw [hxr]
  exact Valuation.map_add_eq_of_lt_right (valuation K̃) hlt'

/-- Helper for Kuhlmann §8.6.. -/
lemma valuation_eval_eq_of_avoids_alg_roots
    {c γ x : K} {f : K[X]} (hf : f ≠ 0)
    (hx : x ∈ closedBall c γ)
    (havoid : ∀ r ∈ (f.map (algebraMap K K̃)).roots,
      r ∉ algClosedBall c γ) :
    valuation K (f.eval x) = valuation K (f.eval c) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let aK := algebraMap K K̃
  have hsplit : (f.map aK).Splits := IsAlgClosed.splits _
  have hfmap : f.map aK ≠ 0 := map_ne_zero hf
  have hmap (z : K) :
      valuation K̃ (aK (f.eval z)) =
        mapValueGroupWithZero K K̃ (valuation K (f.eval z)) :=
    (mapValueGroupWithZero_valuation (A := K) (B := K̃)
      (f.eval z)).symm
  refine (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).injective ?_
  rw [← hmap, ← hmap]
  have hxA : aK x ∈ algClosedBall c γ :=
    (mem_algClosedBall_algebraMap).mpr hx
  have hcA : aK c ∈ algClosedBall c γ :=
    (mem_algClosedBall_algebraMap).mpr (by
      change (c - c) ≤ᵥ γ
      simp)
  have heval (z : K) :
      aK (f.eval z) =
        aK f.leadingCoeff *
          ((f.map aK).roots.map fun r ↦ aK z - r).prod := by
    have h := hsplit.eval_eq_prod_roots (aK z)
    rw [eval_map_algebraMap, leadingCoeff_map_of_injective
      (algebraMap K K̃).injective] at h
    rw [← eval₂_at_apply]
    exact h
  rw [heval x, heval c, map_mul, map_mul, map_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
  exact valuation_sub_eq_of_not_mem_algClosedBall hxA (havoid r hr)

end ValuativeRel
