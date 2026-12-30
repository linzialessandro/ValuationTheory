/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.SphericalComplete

/-!
# Spherical completeness implies maximality

The approximation balls of an element of an immediate extension form a
nested family. A common centre is necessarily equal to that element.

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

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma algebraMap_vle_iff {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (a b : K) :
    algebraMap K L a ≤ᵥ algebraMap K L b ↔ a ≤ᵥ b :=
  ValuativeExtension.vle_iff_vle (A := K) (B := L) a b

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma exists_radius_of_isImmediate {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (himm : IsImmediate K L) (x : L) (c : K) (hx : x ≠ algebraMap K L c) :
    ∃ γ : K, ∀ a : K,
      algebraMap K L (a - c) ≤ᵥ (x - algebraMap K L c) ↔
        (a - c) ≤ᵥ γ := by
  have hne : x - algebraMap K L c ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨δ, hδ⟩ := himm.1 (valuation L (x - algebraMap K L c))
  obtain ⟨γ, hγ⟩ := valuation_surjective (K := K) δ
  refine ⟨γ, fun a ↦ ?_⟩
  have hγv : valuation L (algebraMap K L γ) =
      valuation L (x - algebraMap K L c) := by
    rw [← mapValueGroupWithZero_valuation, hγ, hδ]
  constructor
  · intro h
    have hv : valuation L (algebraMap K L (a - c)) ≤
        valuation L (x - algebraMap K L c) :=
      (valuation L).vle_iff_le.mp h
    have : valuation K (a - c) ≤ valuation K γ := by
      have hmap := mapValueGroupWithZero_strictMono (A := K) (B := L)
      apply hmap.le_iff_le.mp
      rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        hγv]
      exact hv
    exact (valuation K).vle_iff_le.mpr this
  · intro h
    have hv : valuation K (a - c) ≤ valuation K γ :=
      (valuation K).vle_iff_le.mp h
    have : valuation L (algebraMap K L (a - c)) ≤
        valuation L (x - algebraMap K L c) := by
      rw [← mapValueGroupWithZero_valuation, ← hγv,
        ← mapValueGroupWithZero_valuation]
      exact (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le.mpr
        hv
    exact (valuation L).vle_iff_le.mpr this

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma valuation_sub_le_max {L : Type u} [Field L] [ValuativeRel L]
    (x y : L) :
    valuation L (x - y) ≤ max (valuation L x) (valuation L y) := by
  simpa [sub_eq_add_neg, Valuation.map_neg] using
    Valuation.map_add_le_max' (valuation L) x (-y)

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma approxBall_nested {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (x : L) :
    IsNestedBallFamily (approxBall (K := K) x) := by
  intro c d
  rcases le_total (valuation L (x - algebraMap K L c))
      (valuation L (x - algebraMap K L d)) with h | h
  · refine Or.inl fun a ha ↦ ?_
    have ha' : valuation L (algebraMap K L (a - c)) ≤
        valuation L (x - algebraMap K L c) :=
      (valuation L).vle_iff_le.mp ha
    have hdc : valuation L (algebraMap K L (c - d)) ≤
        valuation L (x - algebraMap K L d) := by
      have : algebraMap K L (c - d) =
          (x - algebraMap K L d) - (x - algebraMap K L c) := by
        simp [map_sub]
      rw [this]
      refine (valuation_sub_le_max _ _).trans ?_
      exact max_le le_rfl h
    have : valuation L (algebraMap K L (a - d)) ≤
        valuation L (x - algebraMap K L d) := by
      have had : algebraMap K L (a - d) =
          algebraMap K L (a - c) + algebraMap K L (c - d) := by
        simp [map_sub]
      rw [had]
      refine (Valuation.map_add_le_max' (valuation L) _ _).trans ?_
      exact max_le (ha'.trans h) hdc
    exact (valuation L).vle_iff_le.mpr this
  · refine Or.inr fun a ha ↦ ?_
    have ha' : valuation L (algebraMap K L (a - d)) ≤
        valuation L (x - algebraMap K L d) :=
      (valuation L).vle_iff_le.mp ha
    have hcd : valuation L (algebraMap K L (d - c)) ≤
        valuation L (x - algebraMap K L c) := by
      have : algebraMap K L (d - c) =
          (x - algebraMap K L c) - (x - algebraMap K L d) := by
        simp [map_sub]
      rw [this]
      refine (valuation_sub_le_max _ _).trans ?_
      exact max_le le_rfl h
    have : valuation L (algebraMap K L (a - c)) ≤
        valuation L (x - algebraMap K L c) := by
      have hac : algebraMap K L (a - c) =
          algebraMap K L (a - d) + algebraMap K L (d - c) := by
        simp [map_sub]
      rw [hac]
      refine (Valuation.map_add_le_max' (valuation L) _ _).trans ?_
      exact max_le (ha'.trans h) hcd
    exact (valuation L).vle_iff_le.mpr this

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma approxBall_nonempty {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (x : L) (c : K) :
    (approxBall (K := K) x c).Nonempty :=
  ⟨c, by
    change algebraMap K L (c - c) ≤ᵥ (x - algebraMap K L c)
    simp⟩

end ValuativeRel
