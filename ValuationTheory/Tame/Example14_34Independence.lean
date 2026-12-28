/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Defect
public import ValuationTheory.Tame.Example14_34Completion
public import ValuationTheory.Tame.ArtinSchreierCompletion
public import ValuationTheory.Henselian.Henselization
public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.RankOne

/-!
# Independence for a fixed valuation (Kuhlmann, Proposition 14.18)

Proposition 14.18 says that no element of an independent Artin–Schreier defect
extension is approximation-equivalent to a purely inseparable element. The
library proof assumes `[IsHenselian K]`. Example 14.34 needs the same fact for a
chosen valuation on the algebraic closure of a possibly non-henselian field.

When the base is henselian, the chosen valuation is the unique extension, so the
existing theorem applies after identifying algebraic closures. In rank at most
one the henselization embeds into the completion, the base is dense in its
henselization, and approximation statements transfer.

The printed citation Corollary 15.27 in Example 14.34 is Proposition 14.17.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.3,
  Proposition 14.18, and §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section AlgClosureTransport

variable {K : Type u} [Field K]
  [ValuativeRel (AlgebraicClosure K)]

local notation "K̃" => AlgebraicClosure K

/-- An intermediate field of `K̃ / K` has `K̃` as an algebraic closure. -/
instance intermediateField_isAlgClosure (M : IntermediateField K K̃) :
    IsAlgClosure M K̃ where
  isAlgClosed := inferInstance
  isAlgebraic := Algebra.IsAlgebraic.tower_top (K := K) (L := M) (A := K̃)

/-- Algebraic closures of an intermediate field and of `K` are isomorphic. -/
noncomputable def intermediateAlgClosureEquiv (M : IntermediateField K K̃) :
    AlgebraicClosure M ≃ₐ[M] K̃ :=
  IsAlgClosure.equiv M (AlgebraicClosure M) K̃

/-- Transport the ambient valuation on `K̃` to `AlgebraicClosure M`. -/
@[instance_reducible]
noncomputable def intermediateAlgClosureValuativeRel
    (M : IntermediateField K K̃) : ValuativeRel (AlgebraicClosure M) :=
  ValuativeRel.comap (intermediateAlgClosureEquiv (K := K) M).toRingHom

theorem intermediateAlgClosure_valuativeExtension
    (M : IntermediateField K K̃)
    [ValuativeRel M] [ValuativeExtension M K̃] :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    ValuativeExtension M (AlgebraicClosure M) := by
  let := intermediateAlgClosureValuativeRel (K := K) M
  refine ⟨fun x y ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff]
  have hx : intermediateAlgClosureEquiv (K := K) M
      (algebraMap M (AlgebraicClosure M) x) = algebraMap M K̃ x :=
    (intermediateAlgClosureEquiv (K := K) M).commutes x
  have hy : intermediateAlgClosureEquiv (K := K) M
      (algebraMap M (AlgebraicClosure M) y) = algebraMap M K̃ y :=
    (intermediateAlgClosureEquiv (K := K) M).commutes y
  change (intermediateAlgClosureEquiv (K := K) M
      (algebraMap M (AlgebraicClosure M) x) ≤ᵥ
    intermediateAlgClosureEquiv (K := K) M
      (algebraMap M (AlgebraicClosure M) y)) ↔ x ≤ᵥ y
  rw [hx, hy]
  exact ValuativeExtension.vle_iff_vle (A := M) (B := K̃) x y

end AlgClosureTransport

section HenselianCompare

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
  [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]

local notation "K̃" => AlgebraicClosure K

/-- On a henselian field, any extension of the valuation to `K̃` is the unique
absolute extension (Kuhlmann, Theorem 9.1). -/
theorem valuativeRel_eq_absoluteValuativeRel_of_isHenselian :
    (inferInstance : ValuativeRel K̃) = absoluteValuativeRel K := by
  have hVE : ValuativeExtension K K̃ := inferInstance
  let w : extensions K K̃ := ⟨(inferInstance : ValuativeRel K̃), hVE⟩
  exact congrArg Subtype.val
    ((IsHenselian.subsingleton_extensions (K := K) (L := K̃)).elim w
      (defaultExtension K))

end HenselianCompare

section DensityDistance

variable {K : Type u} [Field K]
  [ValuativeRel (AlgebraicClosure K)]

local notation "K̃" => AlgebraicClosure K

/-- If `M` is dense in `N` for the ambient valuation, distances from an element
outside `N` to `M` and to `N` coincide. -/
theorem distanceOver_eq_of_dense
    {M N : IntermediateField K K̃} (hMN : M ≤ N) {a : K̃} (ha : a ∉ N)
    (hdense : ∀ n : N, ∀ γ : (ValueGroupWithZero K̃)ˣ,
      ∃ m : M, valuation K̃ (n.1 - m.1) < (γ : ValueGroupWithZero K̃)) :
    distanceOver M a = distanceOver N a := by
  refine le_antisymm ?_ ?_
  · intro γ hγ n
    have hn0 : a - n.1 ≠ 0 := fun h0 ↦ ha (by
      rw [sub_eq_zero] at h0; exact h0 ▸ n.2)
    let δ : (ValueGroupWithZero K̃)ˣ :=
      Units.mk0 (valuation K̃ (a - n.1)) ((Valuation.ne_zero_iff _).mpr hn0)
    obtain ⟨m, hm⟩ := hdense n δ
    have : valuation K̃ (a - m.1) = valuation K̃ (a - n.1) := by
      rw [show a - m.1 = (a - n.1) + (n.1 - m.1) by ring]
      exact Valuation.map_add_eq_of_lt_left (valuation K̃) hm
    exact (hγ m).trans_eq this
  · intro γ hγ m
    exact hγ ⟨m.1, hMN m.2⟩

/-- Density preserves approximation equivalence for elements outside the larger
field. -/
theorem approxEquivOver_of_dense
    {M N : IntermediateField K K̃} (hMN : M ≤ N) {ϑ η : K̃}
    (hϑ : ϑ ∉ N)
    (hdense : ∀ n : N, ∀ γ : (ValueGroupWithZero K̃)ˣ,
      ∃ m : M, valuation K̃ (n.1 - m.1) < (γ : ValueGroupWithZero K̃))
    (h : ApproxEquivOver M ϑ η) : ApproxEquivOver N ϑ η := by
  have hdist := distanceOver_eq_of_dense hMN hϑ hdense
  refine ⟨?_, fun n ↦ ?_⟩
  · have hmem : valuation K̃ (ϑ - η) ∈ distanceOver M ϑ := h.1
    rwa [hdist] at hmem
  · have hn0 : ϑ - n.1 ≠ 0 := fun h0 ↦ hϑ (by
      rw [sub_eq_zero] at h0; exact h0 ▸ n.2)
    let δ : (ValueGroupWithZero K̃)ˣ :=
      Units.mk0 (valuation K̃ (ϑ - n.1)) ((Valuation.ne_zero_iff _).mpr hn0)
    obtain ⟨m, hm⟩ := hdense n δ
    have heq : valuation K̃ (ϑ - m.1) = valuation K̃ (ϑ - n.1) := by
      rw [show ϑ - m.1 = (ϑ - n.1) + (n.1 - m.1) by ring]
      exact Valuation.map_add_eq_of_lt_left (valuation K̃) hm
    exact (h.2 m).trans_eq heq

end DensityDistance

section RankOneAlg

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- An algebraic extension of a rank-at-most-one field is rank-at-most-one. -/
theorem isRankLeOne_of_algebraic [IsRankLeOne K] [Algebra.IsAlgebraic K L] :
    IsRankLeOne L := by
  rw [isRankLeOne_iff_mulArchimedean]
  refine ⟨fun x {y} hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := valuation_surjective (K := L) x
  obtain ⟨b, rfl⟩ := valuation_surjective (K := L) y
  have hb0 : b ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hy; exact not_lt_zero hy
  let F : IntermediateField K L := K⟮a, b⟯
  have : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin_pair
      (Algebra.IsIntegral.isIntegral a) (Algebra.IsIntegral.isIntegral b)
  let := ValuativeRel.comap (algebraMap F L)
  have : ValuativeExtension K F := valuativeExtension_of_intermediateField F
  have : ValuativeExtension F L := ValuativeExtension.of_comap F L
  have : IsRankLeOne F := IsRankLeOne.of_finiteDimensional (K := K) (L := F)
  have : MulArchimedean (ValueGroupWithZero F) := inferInstance
  let aF : F := ⟨a, mem_adjoin_pair_left K a b⟩
  let bF : F := ⟨b, mem_adjoin_pair_right K a b⟩
  have hyF : 1 < valuation F bF :=
    (mapValueGroupWithZero_strictMono (A := F) (B := L)).lt_iff_lt.mp (by
      rw [map_one, mapValueGroupWithZero_valuation]; exact hy)
  obtain ⟨n, hn⟩ := MulArchimedean.arch (valuation F aF) hyF
  refine ⟨n, ?_⟩
  have := (mapValueGroupWithZero_strictMono (A := F) (B := L)).monotone hn
  rwa [map_pow, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at this

end RankOneAlg

end ValuativeRel
