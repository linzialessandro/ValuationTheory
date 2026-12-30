/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.SphericalImpliesMaximal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Eventual stability on nested balls

If a nested family of closed balls has empty intersection, polynomial
evaluation has eventually constant valuation along centres of small
balls.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4 and
  §8.6.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Centres and radii of a nested family of closed balls. -/
structure NestedBalls (K : Type u) [Field K] [ValuativeRel K] where
  centre : K → K
  radius : K → K
  nonempty : ∀ i, (closedBall (centre i) (radius i)).Nonempty
  nested : IsNestedBallFamily fun i ↦ closedBall (centre i) (radius i)

/-- Helper for Kuhlmann §8.4. -/
lemma NestedBalls.centre_mem (B : NestedBalls K) (i : K) :
    B.centre i ∈ closedBall (B.centre i) (B.radius i) := by
  change (B.centre i - B.centre i) ≤ᵥ B.radius i
  simp

/-- Helper for Kuhlmann §8.4. -/
lemma NestedBalls.smaller_or (B : NestedBalls K) (i j : K) :
    closedBall (B.centre i) (B.radius i) ⊆
        closedBall (B.centre j) (B.radius j) ∨
      closedBall (B.centre j) (B.radius j) ⊆
        closedBall (B.centre i) (B.radius i) :=
  B.nested i j

/-- A finite set of candidate intersection points misses some ball. (Kuhlmann, §8.4) -/
lemma exists_min_nested_ball (B : NestedBalls K) {t : Finset K}
    (ht : t.Nonempty) :
    ∃ i ∈ t, ∀ j ∈ t,
      closedBall (B.centre i) (B.radius i) ⊆
        closedBall (B.centre j) (B.radius j) := by
  classical
  revert ht
  refine Finset.induction_on t ?_ ?_
  · intro ht
    exact (Finset.not_nonempty_empty ht).elim
  · intro a s _ ih ht
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmin⟩ := ih hs
      rcases B.nested a i with h | h
      · refine ⟨a, Finset.mem_insert_self a s, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact subset_rfl
        · exact h.trans (hmin j hj)
      · refine ⟨i, Finset.mem_insert_of_mem hi, fun j hj ↦ ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact hmin j hj
    · have : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst this
      exact ⟨a, Finset.mem_insert_self a ∅, fun j hj ↦ by
        have : j = a := by simpa using hj
        rw [this]⟩

/-- Helper for Kuhlmann §8.4. -/
lemma NestedBalls.exists_ball_avoiding_finset (B : NestedBalls K)
    (hempty : (⋂ i, closedBall (B.centre i) (B.radius i)) = ∅)
    (s : Finset K) :
    ∃ i, ∀ x ∈ s, x ∉ closedBall (B.centre i) (B.radius i) := by
  classical
  by_cases hs : s.Nonempty
  · have hmiss : ∀ x ∈ s, ∃ i,
        x ∉ closedBall (B.centre i) (B.radius i) := by
      intro x hx
      have : x ∉ ⋂ i, closedBall (B.centre i) (B.radius i) := by
        rw [hempty]
        exact Set.notMem_empty x
      simpa [Set.mem_iInter] using this
    let idx : K → K := fun x ↦
      if hx : x ∈ s then Classical.choose (hmiss x hx) else 0
    let t : Finset K := s.image idx
    have ht : t.Nonempty := hs.image _
    obtain ⟨i, hi, hmin⟩ := exists_min_nested_ball B ht
    refine ⟨i, fun x hx hmem ↦ ?_⟩
    have hxmiss : x ∉ closedBall (B.centre (idx x)) (B.radius (idx x)) := by
      have := Classical.choose_spec (hmiss x hx)
      simpa [idx, hx] using this
    exact hxmiss (hmin (idx x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩) hmem)
  · refine ⟨0, fun x hx ↦ (hs ⟨x, hx⟩).elim⟩

/-- Helper for Kuhlmann §8.4. -/
lemma NestedBalls.exists_ball_avoiding_roots (B : NestedBalls K)
    (hempty : (⋂ i, closedBall (B.centre i) (B.radius i)) = ∅)
    {f : K[X]} (hf : f ≠ 0) :
    ∃ i, ∀ x ∈ closedBall (B.centre i) (B.radius i), ¬ f.IsRoot x := by
  classical
  let s := f.roots.toFinset
  obtain ⟨i, hi⟩ := B.exists_ball_avoiding_finset hempty s
  refine ⟨i, fun x hx hroot ↦ ?_⟩
  have : x ∈ s := by
    simpa [s, mem_roots hf] using hroot
  exact hi x this hx

/-- Helper for Kuhlmann §8.4. -/
lemma valuation_sub_eq_of_not_mem_closedBall {c γ r x : K}
    (hx : x ∈ closedBall c γ) (hr : r ∉ closedBall c γ) :
    valuation K (x - r) = valuation K (c - r) := by
  have hx' : valuation K (x - c) ≤ valuation K γ :=
    (valuation K).vle_iff_le.mp hx
  have hr' : ¬ valuation K (r - c) ≤ valuation K γ := by
    intro h
    exact hr ((valuation K).vle_iff_le.mpr h)
  have hlt : valuation K γ < valuation K (r - c) :=
    lt_of_not_ge hr'
  have : valuation K (x - c) < valuation K (c - r) := by
    have : valuation K (c - r) = valuation K (r - c) := by
      rw [← neg_sub, Valuation.map_neg]
    rw [this]
    exact hx'.trans_lt hlt
  have hxr : x - r = (x - c) + (c - r) := by ring
  rw [hxr]
  exact Valuation.map_add_eq_of_lt_right (valuation K) this

end ValuativeRel
