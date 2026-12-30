/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ImmediateCompositum

/-!
# Infinite immediate compositum with a defectless extension
(Kuhlmann, Lemma 6.8)

If `F/K` is an arbitrary immediate algebraic extension and `L/K` is
finite defectless, then `F.L/L` is immediate, `F.L/F` is defectless,
and `F` is linearly disjoint from `L` over `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.8
  and §14.6, Lemma 14.26.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- A subextension of an immediate intermediate field is immediate. (Kuhlmann, Lemma 6.8) -/
theorem isImmediateIntermediate_of_le {A B : IntermediateField K K̃}
    (hAB : A ≤ B) (hB : IsImmediateIntermediate (K := K) B) :
    IsImmediateIntermediate (K := K) A := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap A K̃)
  let := ValuativeRel.comap (algebraMap B K̃)
  have := valuativeExtension_of_intermediateField A
  have := valuativeExtension_of_intermediateField B
  let : Algebra A B := (inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower K A B :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe hAB
  have happ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := B)).mp hB
  refine (isImmediate_iff_forall_exists_valuation_sub_lt
    (K := K) (L := A)).mpr fun a ha ↦ ?_
  obtain ⟨c, hc⟩ := happ (algebraMap A B a)
    ((map_ne_zero (algebraMap A B)).mpr ha)
  refine ⟨c, ?_⟩
  have hmono := mapValueGroupWithZero_strictMono (A := A) (B := B)
  refine hmono.lt_iff_lt.mp ?_
  rw [mapValueGroupWithZero_valuation,
    mapValueGroupWithZero_valuation, map_sub,
    ← IsScalarTower.algebraMap_apply K A B]
  exact hc

/-- Composition of immediate extensions of intermediate fields. (Kuhlmann, Lemma 6.8) -/
theorem isImmediateLe_comp {A B C : IntermediateField K K̃}
    (hAB : A ≤ B) (hBC : B ≤ C)
    (hA : IsImmediateLe hAB) (hB : IsImmediateLe hBC) :
    IsImmediateLe (hAB.trans hBC) := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap A K̃)
  let := ValuativeRel.comap (algebraMap B K̃)
  let := ValuativeRel.comap (algebraMap C K̃)
  let : Algebra A B := (inclusion hAB).toRingHom.toAlgebra
  let : Algebra B C := (inclusion hBC).toRingHom.toAlgebra
  let : Algebra A C :=
    (inclusion (hAB.trans hBC)).toRingHom.toAlgebra
  have : IsScalarTower A B C :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe hAB
  have := valExtOfLe hBC
  have := valExtOfLe (hAB.trans hBC)
  have he : ramificationIdx A C = 1 := by
    rw [← ramificationIdx_mul_ramificationIdx (K := A) (F := B)
      (L := C),
      (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        hA).1,
      (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        hB).1, one_mul]
  have hf : inertiaDeg A C = 1 := by
    rw [← inertiaDeg_mul_inertiaDeg (K := A) (F := B) (L := C),
      (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        hA).2,
      (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        hB).2, one_mul]
  exact
    isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨he, hf⟩

omit [ValuativeRel K] [IsHenselian K] in
private theorem exists_finite_le_of_mem_sup
    (F L : IntermediateField K K̃) [FiniteDimensional K L]
    {x : K̃} (hx : x ∈ (F ⊔ L : IntermediateField K K̃)) :
    ∃ F0 : IntermediateField K K̃,
      F0 ≤ F ∧ FiniteDimensional K F0 ∧
        x ∈ (F0 ⊔ L : IntermediateField K K̃) := by
  obtain ⟨c, hc⟩ := exists_sum_basis_of_mem_sup F L hx
  let F0 : IntermediateField K K̃ :=
    adjoin K (Set.range fun i ↦ (c i : K̃))
  have hF0F : F0 ≤ F :=
    adjoin_le_iff.mpr fun y hy ↦ by
      obtain ⟨i, rfl⟩ := hy
      exact (c i).2
  have hfin : FiniteDimensional K F0 :=
    finiteDimensional_adjoin fun y hy ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  refine ⟨F0, hF0F, hfin, ?_⟩
  rw [hc]
  refine sum_mem fun i _ ↦ mul_mem ?_ ?_
  · exact (le_sup_left : F0 ≤ F0 ⊔ L)
      (subset_adjoin K _ ⟨i, rfl⟩)
  · exact (le_sup_right : L ≤ F0 ⊔ L)
      (Module.finBasis K L i).2

/-- Infinite case of **Kuhlmann, Lemma 6.8**: the compositum of an
arbitrary immediate algebraic extension with a finite defectless
extension is immediate over the defectless extension. -/
theorem isImmediate_sup_of_isImmediate_of_isDefectlessIn
    (F L : IntermediateField K K̃) [FiniteDimensional K L]
    (hF : IsImmediateIntermediate (K := K) F)
    (hL : letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L K̃)
      IsDefectlessIn K L) :
    let M := F ⊔ L
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    letI := ValuativeRel.comap (algebraMap M K̃)
    letI : Algebra L M :=
      (inclusion (le_sup_right : L ≤ M)).toRingHom.toAlgebra
    haveI : ValuativeExtension L M :=
      valExtOfLe (le_sup_right : L ≤ M)
    IsImmediate L M := by
  let M := F ⊔ L
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  let := ValuativeRel.comap (algebraMap M K̃)
  have := valuativeExtension_of_intermediateField L
  have := valuativeExtension_of_intermediateField M
  let : Algebra L M :=
    (inclusion (le_sup_right : L ≤ M)).toRingHom.toAlgebra
  have := valExtOfLe (le_sup_right : L ≤ M)
  refine (isImmediate_iff_forall_exists_valuation_sub_lt
    (K := L) (L := M)).mpr fun a ha ↦ ?_
  obtain ⟨F0, hF0F, hfin, haF0⟩ :=
    exists_finite_le_of_mem_sup F L a.2
  have := hfin
  have hF0 : IsImmediateIntermediate (K := K) F0 :=
    isImmediateIntermediate_of_le hF0F hF
  let M0 := F0 ⊔ L
  have hM0M : M0 ≤ M :=
    sup_le (hF0F.trans le_sup_left) le_sup_right
  let := ValuativeRel.comap (algebraMap M0 K̃)
  have := valuativeExtension_of_intermediateField M0
  let : Algebra L M0 :=
    (inclusion (le_sup_right : L ≤ M0)).toRingHom.toAlgebra
  have := valExtOfLe (le_sup_right : L ≤ M0)
  have himm0 :=
    isImmediate_sup_of_finite_isImmediate_of_isDefectlessIn
      F0 L hF0 hL
  let a0 : M0 := ⟨a.1, haF0⟩
  have ha0 : a0 ≠ 0 := by
    intro h0
    exact ha (Subtype.ext (by simpa [a0] using congrArg Subtype.val h0))
  obtain ⟨c, hc⟩ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := L) (L := M0)).mp himm0 a0 ha0
  refine ⟨c, ?_⟩
  let : Algebra M0 M := (inclusion hM0M).toRingHom.toAlgebra
  have : IsScalarTower L M0 M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe hM0M
  have hmono :=
    mapValueGroupWithZero_strictMono (A := M0) (B := M)
  have hlt := hmono hc
  rw [mapValueGroupWithZero_valuation,
    mapValueGroupWithZero_valuation, map_sub] at hlt
  have haM : algebraMap M0 M a0 = a := Subtype.ext rfl
  have hcM : algebraMap M0 M (algebraMap L M0 c) =
      algebraMap L M c :=
    (IsScalarTower.algebraMap_apply L M0 M c).symm
  rwa [haM, hcM] at hlt

end ValuativeRel
