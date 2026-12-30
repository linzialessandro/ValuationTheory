/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningBasic
public import ValuationTheory.Tame.AlgebraicallyMaximal

/-!
# Immediate extensions under coarsening (Kuhlmann, §14.6)

An extension that is immediate for a coarsening `w` of `v` is immediate
for `v`. Consequently separable-algebraic maximality is inherited by
every coarsening.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1
  (Lemma 6.1) and §14.6, Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

/-- Helper for Kuhlmann Lemma 6.1. -/
lemma isCoarsening_refl {K : Type u} [Field K] (v : ValuativeRel K) :
    IsCoarsening v v :=
  fun _ _ h ↦ h

/-- Helper for Kuhlmann Lemma 6.1. -/
lemma IsCoarsening.trans {K : Type u} [Field K] {v w u : ValuativeRel K}
    (hvw : IsCoarsening v w) (hwu : IsCoarsening w u) :
    IsCoarsening v u :=
  fun x y h ↦ hwu x y (hvw x y h)

/-- Helper for Kuhlmann Lemma 6.1. -/
lemma valuation_lt_of_coarsening_lt {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : IsCoarsening v w) {x y : K}
    (hlt : letI := w; valuation K x < valuation K y) :
    letI := v; valuation K x < valuation K y := by
  have hnw : ¬ w.vle y x := by
    let := w
    exact fun hwle ↦ (not_le_of_gt hlt) (((valuation K).vle_iff_le).mp hwle)
  have hnv : ¬ v.vle y x := fun hvle ↦ hnw (h y x hvle)
  let := v
  exact lt_of_not_ge fun hle ↦ hnv (((valuation K).vle_iff_le).mpr hle)

/-- **Kuhlmann, Lemma 6.1**: immediacy is equivalent to approximation. -/
theorem isImmediate_iff_forall_exists_valuation_sub_lt
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    IsImmediate K L ↔
      ∀ a : L, a ≠ 0 → ∃ c : K,
        valuation L (a - algebraMap K L c) < valuation L a := by
  constructor
  · intro himm a ha
    obtain ⟨γ, hγ⟩ := himm.1 (valuation L a)
    obtain ⟨c0, hc0⟩ := valuation_surjective (K := K) γ
    have hc0ne : c0 ≠ 0 := by
      intro h0
      have : valuation L a = 0 := by
        rw [← hγ, ← hc0, h0, map_zero, map_zero]
      exact ha ((Valuation.zero_iff _).mp this)
    have hmap : valuation L (algebraMap K L c0) = valuation L a := by
      rw [← mapValueGroupWithZero_valuation (A := K) (B := L), hc0, hγ]
    let u : L := a * (algebraMap K L c0)⁻¹
    have hu : valuation L u = 1 := by
      rw [map_mul, map_inv₀, hmap, mul_inv_cancel₀
        ((Valuation.ne_zero_iff _).mpr ha)]
    have huO : u ∈ 𝒪[L] :=
      (Valuation.mem_valuationSubring_iff _ _).mpr (le_of_eq hu)
    obtain ⟨r, hr⟩ := himm.2 (IsLocalRing.residue 𝒪[L] ⟨u, huO⟩)
    obtain ⟨d, hd⟩ := IsLocalRing.residue_surjective r
    have hres : IsLocalRing.residue 𝒪[L]
        (⟨u, huO⟩ - algebraMap 𝒪[K] 𝒪[L] d) = 0 := by
      rw [map_sub, ← hr, ← hd]
      change (algebraMap 𝓀[K] 𝓀[L]) (IsLocalRing.residue 𝒪[K] d) -
        IsLocalRing.residue 𝒪[L] (algebraMap 𝒪[K] 𝒪[L] d) = 0
      rw [IsLocalRing.ResidueField.algebraMap_residue, sub_self]
    have hlt : valuation L (u - algebraMap K L d) < 1 :=
      (mem_maximalIdeal_iff_valuation_lt_one _).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hres)
    refine ⟨c0 * (d : K), ?_⟩
    have hc0L : algebraMap K L c0 ≠ 0 :=
      (map_ne_zero (algebraMap K L)).mpr hc0ne
    have hdiff : a - algebraMap K L (c0 * (d : K)) =
        algebraMap K L c0 * (u - algebraMap K L (d : K)) := by
      simp [u, map_mul, mul_sub, mul_left_comm, mul_inv_cancel₀ hc0L]
    rw [hdiff, map_mul, hmap]
    simpa using mul_lt_mul_of_pos_left hlt
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
  · intro happ
    refine ⟨fun γ ↦ ?_, fun ζ ↦ ?_⟩
    · obtain ⟨a, ha⟩ := valuation_surjective (K := L) γ
      by_cases h0 : a = 0
      · exact ⟨0, by simpa [h0] using ha⟩
      · obtain ⟨c, hc⟩ := happ a h0
        refine ⟨valuation K c, ?_⟩
        have hval : valuation L (algebraMap K L c) = valuation L a := by
          have hsub := Valuation.map_sub_eq_of_lt_left (valuation L) hc
          -- `v (a - (a - c)) = v a`, hence `v c = v a`
          simpa using hsub
        rw [mapValueGroupWithZero_valuation, hval, ha]
    · obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective ζ
      by_cases hz : IsLocalRing.residue 𝒪[L] x = 0
      · exact ⟨0, by simp [← hx, hz]⟩
      · have hx1 : valuation L (x : L) = 1 := by
          have hle : valuation L (x : L) ≤ 1 := x.2
          have hnlt : ¬ valuation L (x : L) < 1 := fun hlt ↦
            hz ((IsLocalRing.residue_eq_zero_iff _).mpr
              ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt))
          exact le_antisymm hle (le_of_not_gt hnlt)
        have hx0 : (x : L) ≠ 0 :=
          (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
        obtain ⟨c, hc⟩ := happ (x : L) hx0
        have hc1 : valuation L (algebraMap K L c) = 1 := by
          have hsub := Valuation.map_sub_eq_of_lt_left (valuation L) hc
          rw [hx1] at hsub
          simpa using hsub
        have hcO : c ∈ 𝒪[K] := by
          have hleL : valuation L (algebraMap K L c) ≤ 1 := le_of_eq hc1
          have : valuation K c ≤ 1 := by
            rwa [← mapValueGroupWithZero_valuation (A := K) (B := L),
              ← map_one (mapValueGroupWithZero K L),
              (mapValueGroupWithZero_strictMono
                (A := K) (B := L)).le_iff_le] at hleL
          exact (Valuation.mem_valuationSubring_iff _ _).mpr this
        refine ⟨IsLocalRing.residue 𝒪[K] ⟨c, hcO⟩, ?_⟩
        have hsub : valuation L ((x : L) - algebraMap K L c) < 1 := by
          rwa [hx1] at hc
        have hxO : (x : L) - algebraMap K L c ∈ 𝒪[L] :=
          (Valuation.mem_valuationSubring_iff _ _).mpr (le_of_lt hsub)
        have hres0 : IsLocalRing.residue 𝒪[L]
            ⟨(x : L) - algebraMap K L c, hxO⟩ = 0 :=
          (IsLocalRing.residue_eq_zero_iff _).mpr
            ((mem_maximalIdeal_iff_valuation_lt_one _).mpr hsub)
        have hxeq : x = algebraMap 𝒪[K] 𝒪[L] ⟨c, hcO⟩ +
            ⟨(x : L) - algebraMap K L c, hxO⟩ := by
          ext; simp
        rw [← hx, hxeq, map_add, hres0, add_zero]
        exact (IsLocalRing.ResidueField.algebraMap_residue
          (R := 𝒪[K]) (S := 𝒪[L]) ⟨c, hcO⟩).symm

end ValuativeRel
