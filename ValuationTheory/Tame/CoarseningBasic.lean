/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierPersistence

/-!
# Coarsenings of valuations (Kuhlmann, §14.6)

Every coarsening of a valuation is the coarsening by a convex subgroup of the
value group. Consequently a coarsening of a henselian valuation is henselian.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

/-- `x` is a unit for the valuative relation `w`. (Kuhlmann, §14.6) -/
def IsUnitFor (w : ValuativeRel K) (x : K) : Prop :=
  w.vle x 1 ∧ w.vle 1 x

/-- Helper for Kuhlmann §14.6. -/
lemma isUnitFor_one (w : ValuativeRel K) : IsUnitFor w (1 : K) :=
  ⟨w.vle_refl _, w.vle_refl _⟩

/-- Helper for Kuhlmann §14.6. -/
lemma IsUnitFor.ne_zero {w : ValuativeRel K} {x : K} (hx : IsUnitFor w x) :
    x ≠ 0 := fun h0 ↦ w.not_vle_one_zero (h0 ▸ hx.2)

/-- Helper for Kuhlmann §14.6. -/
lemma IsUnitFor.mul {w : ValuativeRel K} {x y : K}
    (hx : IsUnitFor w x) (hy : IsUnitFor w y) : IsUnitFor w (x * y) := by
  refine ⟨?_, ?_⟩
  · have h1 : w.vle (x * y) (1 * y) := w.mul_vle_mul_left hx.1 y
    have h2 : w.vle (1 * y) (1 * 1) := by
      simpa using w.mul_vle_mul_left hy.1 1
    simpa using w.vle_trans h1 h2
  · have h1 : w.vle (1 * 1) (1 * y) := by
      simpa using w.mul_vle_mul_left hy.2 1
    have h2 : w.vle (1 * y) (x * y) := w.mul_vle_mul_left hx.2 y
    simpa using w.vle_trans h1 h2

/-- Helper for Kuhlmann §14.6. -/
lemma IsUnitFor.inv {w : ValuativeRel K} {x : K} (hx : IsUnitFor w x) :
    IsUnitFor w x⁻¹ := by
  have hx0 := hx.ne_zero
  have hxinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
  constructor
  · have h : w.vle (1 * x⁻¹) (x * x⁻¹) := w.mul_vle_mul_left hx.2 x⁻¹
    simpa [hxinv] using h
  · have h : w.vle (x * x⁻¹) (1 * x⁻¹) := w.mul_vle_mul_left hx.1 x⁻¹
    simpa [hxinv] using h

/-- The subgroup of `v`-value-group units that are units for the coarsening `w`.
(Kuhlmann, §14.6) -/
noncomputable def coarseningKernel (v w : ValuativeRel K) (_h : IsCoarsening v w) :
    letI := v; Subgroup (ValueGroupWithZero K)ˣ :=
  letI := v
  { carrier := {g | ∃ x : K, valuation K x = (g : ValueGroupWithZero K) ∧ IsUnitFor w x}
    one_mem' := ⟨1, by simp, isUnitFor_one w⟩
    mul_mem' := by
      rintro g₁ g₂ ⟨x, hx, hxu⟩ ⟨y, hy, hyu⟩
      exact ⟨x * y, by simp [hx, hy], hxu.mul hyu⟩
    inv_mem' := by
      rintro g ⟨x, hx, hxu⟩
      refine ⟨x⁻¹, ?_, hxu.inv⟩
      simp [hx] }

/-- Helper for Kuhlmann §14.6. -/
lemma isUnitFor_of_valuation_eq {v w : ValuativeRel K} (h : IsCoarsening v w)
    {x y : K} (hv : letI := v; valuation K x = valuation K y)
    (hx : IsUnitFor w x) : IsUnitFor w y :=
  letI := v
  have hxy : v.vle x y ∧ v.vle y x :=
    ⟨((valuation K).vle_iff_le).mpr (le_of_eq hv),
      ((valuation K).vle_iff_le).mpr (le_of_eq hv.symm)⟩
  ⟨w.vle_trans (h _ _ hxy.2) hx.1, w.vle_trans hx.2 (h _ _ hxy.1)⟩

/-- Helper for Kuhlmann §14.6. -/
lemma mem_coarseningKernel_iff {v w : ValuativeRel K} (h : IsCoarsening v w)
    {g : letI := v; (ValueGroupWithZero K)ˣ} :
    letI := v
    g ∈ coarseningKernel v w h ↔
      ∀ x : K, valuation K x = (g : ValueGroupWithZero K) → IsUnitFor w x :=
  letI := v
  by
    constructor
    · rintro ⟨y, hy, hyu⟩ x hx
      exact isUnitFor_of_valuation_eq h (hy.trans hx.symm) hyu
    · intro hall
      obtain ⟨x, hx⟩ := valuation_surjective (K := K) (g : ValueGroupWithZero K)
      exact ⟨x, hx, hall x hx⟩

/-- Helper for Kuhlmann §14.6. -/
lemma isConvexSubgroup_coarseningKernel {v w : ValuativeRel K}
    (h : IsCoarsening v w) :
    letI := v; IsConvexSubgroup (coarseningKernel v w h) :=
  letI := v
  by
    intro g hg x hx1 hxg
    obtain ⟨a, ha, hau⟩ := hg
    obtain ⟨b, hb⟩ := valuation_surjective (K := K) (x : ValueGroupWithZero K)
    have hb1 : v.vle 1 b := ((valuation K).vle_iff_le).mpr (by
      rw [hb]; exact hx1)
    have hba : v.vle b a := ((valuation K).vle_iff_le).mpr (by
      rw [ha, hb]; exact hxg)
    exact ⟨b, hb, ⟨w.vle_trans (h _ _ hba) hau.1, h _ _ hb1⟩⟩

/-- Helper for Kuhlmann §14.6. -/
lemma w_vle_one_iff_exists_kernel {v w : ValuativeRel K} (h : IsCoarsening v w)
    {z : K} (hz : z ≠ 0) :
    letI := v
    w.vle z 1 ↔ ∃ u ∈ coarseningKernel v w h,
      valuation K z ≤ (u : ValueGroupWithZero K) :=
  letI := v
  by
    constructor
    · intro hw
      by_cases hwu : w.vle 1 z
      · exact ⟨Units.mk0 (valuation K z) ((Valuation.ne_zero_iff _).mpr hz),
          ⟨z, rfl, hw, hwu⟩, le_rfl⟩
      · have hvlt : valuation K z < 1 :=
          lt_of_not_ge fun hle ↦
            hwu (h _ _ (((valuation K).vle_iff_le).mpr hle))
        exact ⟨1, Subgroup.one_mem _, hvlt.le⟩
    · rintro ⟨u, hu, hle⟩
      obtain ⟨t, ht, htu⟩ := hu
      exact w.vle_trans
        (h _ _ (((valuation K).vle_iff_le).mpr (by simpa [ht] using hle))) htu.1

/-- A coarsening `w` of `v` coincides with the coarsening by its kernel. (Kuhlmann, §14.6) -/
theorem eq_coarseningByConvexSubgroup_of_isCoarsening
    {v w : ValuativeRel K} (h : IsCoarsening v w) :
    letI := v; w = coarseningByConvexSubgroup (coarseningKernel v w h) :=
  letI := v
  by
    ext x y
    constructor
    · intro hxy
      by_cases hx : x = 0
      · exact Or.inl hx
      by_cases hy : y = 0
      · exact (hx ((@vle_zero_iff K _ w x).mp (hy ▸ hxy))).elim
      · have hz : w.vle (x * y⁻¹) 1 := by
          simpa [mul_inv_cancel₀ hy] using w.mul_vle_mul_left hxy y⁻¹
        obtain ⟨u, hu, hle⟩ :=
          (w_vle_one_iff_exists_kernel h (mul_ne_zero hx (inv_ne_zero hy))).mp hz
        refine Or.inr ⟨hy, u, hu, ?_⟩
        have hle' :
            valuation K x * (valuation K y)⁻¹ ≤ (u : ValueGroupWithZero K) := by
          simpa [map_mul, map_inv₀] using hle
        have hmul := (mul_inv_le_iff₀ (zero_lt_iff.mpr
          ((Valuation.ne_zero_iff _).mpr hy))).mp hle'
        rwa [mul_comm] at hmul
    · intro hxy
      rcases hxy with hx | ⟨_, u, hu, hle⟩
      · simp [hx]
      · obtain ⟨t, ht, htu⟩ := hu
        have hv : v.vle x (y * t) := ((valuation K).vle_iff_le).mpr (by
          rw [map_mul, ht]; exact hle)
        have hyt : w.vle (y * t) y := by
          simpa [mul_comm] using w.mul_vle_mul_left htu.1 y
        exact w.vle_trans (h _ _ hv) hyt

variable [v : ValuativeRel K]

/-- A coarsening of a henselian valuation is henselian (Kuhlmann, §14.6). -/
theorem isHenselian_of_isCoarsening [IsHenselian K] {w : ValuativeRel K}
    (h : IsCoarsening v w) : @IsHenselian K _ w :=
  letI := v
  (eq_coarseningByConvexSubgroup_of_isCoarsening (v := v) h) ▸
    isHenselian_coarseningByConvexSubgroup (coarseningKernel v w h)

end ValuativeRel
