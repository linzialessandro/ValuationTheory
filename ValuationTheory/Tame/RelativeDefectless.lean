/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.RelativePthRoot
public import ValuationTheory.Tame.Lemma14_1

/-!
# Defectlessness over an intermediate field

The `p`-th root defectlessness hypothesis for an intermediate field `F` is
equivalent to defectlessness of every finite intermediate field between `F` and
the relative `p`-th root field inside `AlgebraicClosure K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [ValuativeRel K] in
/-- Defectlessness is unchanged by transporting an intermediate field along the
algebraic-closure equivalence. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_mapIntermediateAlgebraicClosure
    (F : IntermediateField K (AlgebraicClosure K))
    [ValuativeRel F]
    (L : IntermediateField F (AlgebraicClosure F)) :
    IsDefectlessIn F L ↔
      IsDefectlessIn F (mapIntermediateAlgebraicClosure F L) :=
  isDefectlessIn_congr (mapIntermediateAlgebraicClosureEquiv F L)

/-- Every finite intermediate field between `F` and its relative `p`-th root
field is defectless over `F`. (Kuhlmann, Lemma 14.1) -/
def IsDefectlessInRelativePthRoot
    (F : IntermediateField K (AlgebraicClosure K)) [ValuativeRel F] : Prop :=
  ∀ (L : IntermediateField F (AlgebraicClosure K)) [FiniteDimensional F L],
    L ≤ relativePthRootField (p := p) F → IsDefectlessIn F L

omit [ValuativeRel K] in
/-- The transported copy of `F^{1/p}` is the relative `p`-th root field. (Kuhlmann, Lemma 14.1) -/
theorem map_pthRootField_eq_relative
    (F : IntermediateField K (AlgebraicClosure K)) :
    (pthRootField F).map (algebraicClosureEquivIntermediate F).toAlgHom =
      relativePthRootField (p := p) F := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (algebraicClosureEquivIntermediate_mem_pthRootField F y).mp hy
  · intro hx
    refine ⟨(algebraicClosureEquivIntermediate F).symm x, ?_, ?_⟩
    · have := (algebraicClosureEquivIntermediate_mem_pthRootField F
        ((algebraicClosureEquivIntermediate F).symm x)).mpr
      apply this
      simpa using hx
    · exact (algebraicClosureEquivIntermediate F).apply_symm_apply x

omit [ValuativeRel K] in
/-- The absolute `p`-th root hypothesis for `F` implies the relative one. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessInRelativePthRoot_of_pthRootField
    (F : IntermediateField K (AlgebraicClosure K)) [ValuativeRel F]
    (h : letI : CharP F p := charP_intermediateField F
      IsDefectlessInPthRootField (K := F) (p := p)) :
    IsDefectlessInRelativePthRoot (p := p) F := by
  let : CharP F p := charP_intermediateField F
  intro L _ hL
  let L₀ : IntermediateField F (AlgebraicClosure F) :=
    L.comap (algebraicClosureEquivIntermediate F).toAlgHom
  have hmap : mapIntermediateAlgebraicClosure F L₀ = L := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨(algebraicClosureEquivIntermediate F).symm x, ?_, ?_⟩
      · change algebraicClosureEquivIntermediate F
            ((algebraicClosureEquivIntermediate F).symm x) ∈ L
        simpa using hx
      · exact (algebraicClosureEquivIntermediate F).apply_symm_apply x
  have hle : L₀ ≤ pthRootField F := by
    intro y hy
    have hyL : algebraicClosureEquivIntermediate F y ∈ L := hy
    have hyR : algebraicClosureEquivIntermediate F y ∈
        relativePthRootField (p := p) F :=
      hL hyL
    exact (algebraicClosureEquivIntermediate_mem_pthRootField F y).mpr hyR
  have : FiniteDimensional F L₀ := by
    let e := mapIntermediateAlgebraicClosureEquiv F L₀
    have : FiniteDimensional F (mapIntermediateAlgebraicClosure F L₀) := by
      rwa [hmap]
    exact LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  have hdef : IsDefectlessIn F L₀ := h L₀ hle
  have := (isDefectlessIn_mapIntermediateAlgebraicClosure F L₀).mp hdef
  rwa [hmap] at this

end ValuativeRel
