/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Valuation.RankOne

/-!
# Rank and nontriviality along a valuative extension

Two lifting lemmas intended for Mathlib, next to `ValuativeExtension`:

* `ValuativeRel.IsNontrivial.of_valuativeExtension` uses only
  `mapValueGroupWithZero` from `Mathlib.RingTheory.Valuation.ValuativeRel.Basic`.
* `ValuativeRel.IsRankLeOne.of_finiteDimensional` needs finiteness of the value-group
  index (`ramificationIdx_ne_zero`, Kuhlmann, Lemma 6.13), so it cannot land in
  `ValuativeRel.Basic` before the ramification index.

Mathlib already has `ValuativeRel.IsRankLeOne.of_valuativeExtension`, which travels in
the opposite direction (rank at most one on `L` implies rank at most one on `K`).
The name `IsNontrivial.of_valuativeExtension` is therefore not a counterpart of that
lemma. Neither lifting lemma is a numbered result in Kuhlmann.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.13, for finiteness of
  the ramification index used by `IsRankLeOne.of_finiteDimensional`.
-/

@[expose] public section

open ValuativeRel ValuativeExtension

/-- Rank at most one lifts along a finite valuative extension: the image of the
value group has finite index, and a finite-index extension of a mul-archimedean
group remains mul-archimedean. Finiteness of the index is Kuhlmann, Lemma 6.13. -/
theorem _root_.ValuativeRel.IsRankLeOne.of_finiteDimensional
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [FiniteDimensional K L] [IsRankLeOne K] : IsRankLeOne L := by
  rw [ValuativeRel.isRankLeOne_iff_mulArchimedean] at *
  refine ⟨fun x {y} hy => ?_⟩
  have he : ramificationIdx K L ≠ 0 := ramificationIdx_ne_zero (K := K) (L := L)
  have hepos : 0 < ramificationIdx K L := Nat.pos_of_ne_zero he
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, zero_le⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact not_lt_zero hy
  have hy_pow_lt : 1 < y ^ ramificationIdx K L :=
    one_lt_pow₀ hy hepos.ne.symm
  let H := (Units.map (mapValueGroupWithZero K L).toMonoidHom).range
  have hxe : (Units.mk0 x hx) ^ ramificationIdx K L ∈ H := Subgroup.pow_index_mem H _
  have hye : (Units.mk0 y hy0) ^ ramificationIdx K L ∈ H := Subgroup.pow_index_mem H _
  obtain ⟨v, hv⟩ := hye
  have hv1 : 1 < (v : ValueGroupWithZero K) := by
    have hv' : mapValueGroupWithZero K L (v : ValueGroupWithZero K) =
        y ^ ramificationIdx K L := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hv
    have hlt : mapValueGroupWithZero K L (1 : ValueGroupWithZero K) <
        mapValueGroupWithZero K L (v : ValueGroupWithZero K) := by
      simpa [map_one, hv'] using hy_pow_lt
    exact (mapValueGroupWithZero_strictMono (A := K) (B := L)).lt_iff_lt.mp hlt
  obtain ⟨u, hu⟩ := hxe
  obtain ⟨n, hn⟩ := MulArchimedean.arch (u : ValueGroupWithZero K) hv1
  have hx_le' : x ^ ramificationIdx K L ≤ (y ^ n) ^ ramificationIdx K L := by
    have hφ : mapValueGroupWithZero K L (u : ValueGroupWithZero K) ≤
        mapValueGroupWithZero K L ((v : ValueGroupWithZero K) ^ n) :=
      (mapValueGroupWithZero_strictMono (A := K) (B := L)).le_iff_le.mpr hn
    have hu' : mapValueGroupWithZero K L (u : ValueGroupWithZero K) =
        x ^ ramificationIdx K L := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu
    have hv' : mapValueGroupWithZero K L (v : ValueGroupWithZero K) =
        y ^ ramificationIdx K L := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hv
    have : x ^ ramificationIdx K L ≤ (y ^ ramificationIdx K L) ^ n := by
      simpa [hu', hv', map_pow] using hφ
    simpa [← pow_mul, mul_comm n] using this
  refine ⟨n, ?_⟩
  by_contra h
  have hlt : y ^ n < x := lt_of_not_ge h
  have : (y ^ n) ^ ramificationIdx K L < x ^ ramificationIdx K L :=
    pow_lt_pow_left₀ (ha := (zero_le : 0 ≤ y ^ n)) hlt he
  exact this.not_ge hx_le'

/-- Nontriviality of the value group lifts along a valuative extension.
This is not a numbered result in Kuhlmann. -/
theorem _root_.ValuativeRel.IsNontrivial.of_valuativeExtension
    (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsNontrivial K] : IsNontrivial L := by
  obtain ⟨γ, hγ0, hγ1⟩ := IsNontrivial.condition (R := K)
  refine ⟨mapValueGroupWithZero K L γ, ?_, ?_⟩
  · intro h
    exact hγ0 ((map_eq_zero (mapValueGroupWithZero K L)).mp h)
  · intro h
    apply hγ1
    exact (mapValueGroupWithZero_strictMono (A := K) (B := L)).injective (by simpa using h)
