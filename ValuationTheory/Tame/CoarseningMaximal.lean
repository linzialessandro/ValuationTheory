/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningExtension

/-!
# Maximality under coarsening (Kuhlmann, §14.6)

A finite separable immediate extension for a coarsening is immediate for
the original valuation. Hence separable-algebraic maximality is inherited
by every coarsening.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [v : ValuativeRel K] [hv : IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- Helper for Kuhlmann Proposition 14.27. -/
lemma isCoarsening_comap_absolute
    {w : ValuativeRel K} (h : IsCoarsening v w)
    (hw : @IsHenselian K _ w) (L : IntermediateField K K̃) :
    IsCoarsening
      (@ValuativeRel.comap L K̃ _ _
        (@absoluteValuativeRel K _ v hv) (algebraMap L K̃))
      (@ValuativeRel.comap L K̃ _ _
        (@absoluteValuativeRel K _ w hw) (algebraMap L K̃)) := by
  intro x y hxy
  have habs := isCoarsening_absoluteValuativeRel (v := v) (hv := hv) h hw
  rw [@ValuativeRel.comap_vle_iff L K̃ _ _
    (@absoluteValuativeRel K _ v hv)] at hxy
  rw [@ValuativeRel.comap_vle_iff L K̃ _ _
    (@absoluteValuativeRel K _ w hw)]
  exact habs (x : K̃) (y : K̃) hxy

/-- An intermediate field that is immediate for a coarsening is immediate
for the original valuation (Kuhlmann, §14.6). -/
theorem isImmediateIntermediate_of_coarsening
    {w : ValuativeRel K} (h : IsCoarsening v w)
    (hw : @IsHenselian K _ w) {L : IntermediateField K K̃}
    (himm : @IsImmediateIntermediate K _ w hw L) :
    @IsImmediateIntermediate K _ v hv L := by
  let := v
  let := hv
  let vA := absoluteValuativeRel K
  let wA := @absoluteValuativeRel K _ w hw
  let vL := @ValuativeRel.comap L K̃ _ _ vA (algebraMap L K̃)
  let wL := @ValuativeRel.comap L K̃ _ _ wA (algebraMap L K̃)
  have hVL : @ValuativeExtension K L _ _ v vL _ := by
    let := vA
    have := absoluteValuativeExtension K
    let := vL
    exact valuativeExtension_of_intermediateField L
  have hWL : @ValuativeExtension K L _ _ w wL _ := by
    let := w; let := hw; let := wA
    have := absoluteValuativeExtension K
    let := wL
    exact valuativeExtension_of_intermediateField L
  have hcw : IsCoarsening vL wL :=
    isCoarsening_comap_absolute h hw L
  let := vA
  let := vL
  let := hVL
  change IsImmediate K L
  refine (isImmediate_iff_forall_exists_valuation_sub_lt
    (K := K) (L := L)).mpr fun a ha ↦ ?_
  obtain ⟨c, hc⟩ := by
    let := w; let := hw; let := wA; let := wL; let := hWL
    have himm' : IsImmediate K L := himm
    exact (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := L)).mp himm' a ha
  refine ⟨c, valuation_lt_of_coarsening_lt hcw hc⟩

/-- Separable-algebraic maximality is inherited by every coarsening
(Kuhlmann, §14.6, used in Proposition 14.27). -/
theorem IsSeparableAlgebraicallyMaximal.of_coarsening
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {w : ValuativeRel K} (h : IsCoarsening v w)
    (hw : @IsHenselian K _ w) :
    @IsSeparableAlgebraicallyMaximal K _ w hw := by
  intro L hsep himm
  exact hmax L hsep
    (isImmediateIntermediate_of_coarsening (v := v) (hv := hv) h hw himm)

/-- If `(K, v)` is separable-algebraically maximal, then `K` is
separable-algebraically closed in every maximal immediate algebraic
extension. (Kuhlmann, Proposition 14.27) -/
theorem sepClosed_of_maximal_isImmediate
    (hmax : IsSeparableAlgebraicallyMaximal K)
    {W : IntermediateField K K̃}
    (hW : Maximal (IsImmediateIntermediate (K := K)) W) :
    ∀ x : K̃, x ∈ W → IsSeparable K x →
      x ∈ (⊥ : IntermediateField K K̃) := by
  intro x hxW hxsep
  let E : IntermediateField K K̃ := K⟮x⟯
  have hEW : E ≤ W := adjoin_simple_le_iff.mpr hxW
  have hEsep : E ≤ separableClosure K K̃ :=
    adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hxsep)
  have himmW : IsImmediateIntermediate (K := K) W := hW.prop
  have himmE : IsImmediateIntermediate (K := K) E := by
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap E K̃)
    let := ValuativeRel.comap (algebraMap W K̃)
    have := valuativeExtension_of_intermediateField E
    have := valuativeExtension_of_intermediateField W
    let : Algebra E W := (inclusion hEW).toRingHom.toAlgebra
    have : IsScalarTower K E W := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have := valExtOfLe hEW
    have happ := (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := W)).mp himmW
    refine (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := E)).mpr fun a ha ↦ ?_
    obtain ⟨c, hc⟩ := happ (algebraMap E W a)
      ((map_ne_zero (algebraMap E W)).mpr ha)
    refine ⟨c, ?_⟩
    have hmono := mapValueGroupWithZero_strictMono (A := E) (B := W)
    refine hmono.lt_iff_lt.mp ?_
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_sub, ← IsScalarTower.algebraMap_apply K E W]
    exact hc
  have hEbot : E = ⊥ := hmax E hEsep himmE
  exact hEbot ▸ mem_adjoin_simple_self K x

end ValuativeRel
