/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ImmediateCompositumInfinite
public import ValuationTheory.Tame.Lemma14_1Helpers
public import ValuationTheory.Ostrowski.Invariants

/-!
# Defectlessness and linear disjointness in Lemma 6.8

If `F/K` is immediate and `L/K` is finite defectless, then `F.L/F` is
finite defectless and `[F.L : F] = [L : K]`.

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

omit [ValuativeRel K] [IsHenselian K] in
/-- The compositum `F ⊔ L` is finite over `F` when `L/K` is finite. (Kuhlmann, Lemma 6.8) -/
theorem finiteDimensional_extendScalars_sup_left_of_finite
    (L F : IntermediateField K K̃) [FiniteDimensional K L] :
    FiniteDimensional F
      (extendScalars (le_sup_left : F ≤ F ⊔ L)) :=
  (finiteDimensional_extendScalars_sup_right F L).equiv
    { toFun := fun x ↦
        ⟨x.1, (SetLike.ext_iff.mp (sup_comm (a := L) (b := F)) _).mp x.2⟩
      invFun := fun x ↦
        ⟨x.1, (SetLike.ext_iff.mp (sup_comm (a := F) (b := L)) _).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

omit [ValuativeRel K] [IsHenselian K] in
private theorem finrank_sup_le_extendScalars
    (F L : IntermediateField K K̃) [FiniteDimensional K L] :
    Module.finrank F
        (extendScalars (le_sup_left : F ≤ F ⊔ L)) ≤
      Module.finrank K L := by
  let N := extendScalars (le_sup_left : F ≤ F ⊔ L)
  have : FiniteDimensional F N :=
    finiteDimensional_extendScalars_sup_left_of_finite L F
  have hspan := span_basis_extendScalars_sup F L
  have hcard : Fintype.card (Fin (Module.finrank K L)) =
      Module.finrank K L := Fintype.card_fin _
  refine (finrank_le_of_span_eq_top hspan).trans ?_
  simp [hcard]

/-- **Kuhlmann, Lemma 6.8**: if `F/K` is immediate and `L/K` is finite
defectless, then `F.L/F` is defectless and `[F.L : F] = [L : K]`. -/
theorem finrank_sup_eq_and_isDefectlessIn_of_isImmediate
    (F L : IntermediateField K K̃) [FiniteDimensional K L]
    (hF : IsImmediateIntermediate (K := K) F)
    (hL : letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L K̃)
      IsDefectlessIn K L) :
    let M := F ⊔ L
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap F K̃)
    letI := ValuativeRel.comap (algebraMap M K̃)
    letI : Algebra F M :=
      (inclusion (le_sup_left : F ≤ M)).toRingHom.toAlgebra
    haveI : FiniteDimensional F
        (extendScalars (le_sup_left : F ≤ M)) :=
      finiteDimensional_extendScalars_sup_left_of_finite L F
    Module.finrank F (extendScalars (le_sup_left : F ≤ M)) =
        Module.finrank K L ∧
      (letI := ValuativeRel.comap
          (algebraMap (extendScalars (le_sup_left : F ≤ M)) K̃)
       IsDefectlessIn F
          (extendScalars (le_sup_left : F ≤ M))) := by
  let M := F ⊔ L
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap F K̃)
  let := ValuativeRel.comap (algebraMap L K̃)
  let := ValuativeRel.comap (algebraMap M K̃)
  have := valuativeExtension_of_intermediateField F
  have := valuativeExtension_of_intermediateField L
  have := valuativeExtension_of_intermediateField M
  let : Algebra F M :=
    (inclusion (le_sup_left : F ≤ M)).toRingHom.toAlgebra
  let : Algebra L M :=
    (inclusion (le_sup_right : L ≤ M)).toRingHom.toAlgebra
  have : IsScalarTower K F M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := valExtOfLe (le_sup_left : F ≤ M)
  have := valExtOfLe (le_sup_right : L ≤ M)
  have : FiniteDimensional F
      (extendScalars (le_sup_left : F ≤ M)) :=
    finiteDimensional_extendScalars_sup_left_of_finite L F
  have : FiniteDimensional F M :=
    FiniteDimensional.of_injective
      (show M →ₗ[F] extendScalars (le_sup_left : F ≤ M) from
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl })
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.1) h))
  have himmM : IsImmediate L M :=
    isImmediate_sup_of_isImmediate_of_isDefectlessIn F L hF hL
  have he : ramificationIdx F M = ramificationIdx K L :=
    ramificationIdx_eq_of_isImmediate hF himmM
  have hf : inertiaDeg F M = inertiaDeg K L :=
    inertiaDeg_eq_of_isImmediate hF himmM
  have : Subsingleton (extensions K L) :=
    IsHenselian.subsingleton_extensions
  have hefL : ramificationIdx K L * inertiaDeg K L =
      Module.finrank K L :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := K) (L := L)).mp hL
  have hle : Module.finrank F M ≤ Module.finrank K L := by
    have hN := finrank_sup_le_extendScalars F L
    let e : M ≃ₗ[F] extendScalars (le_sup_left : F ≤ M) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rwa [e.finrank_eq]
  have hge : Module.finrank K L ≤ Module.finrank F M := by
    have := ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := M)
    rwa [he, hf, hefL] at this
  have hdeg : Module.finrank F M = Module.finrank K L :=
    le_antisymm hle hge
  have : IsHenselian F := IsHenselian.of_algebraic (K := K) (L := F)
  have hdefM : IsDefectlessIn F M := by
    have : Subsingleton (extensions F M) :=
      IsHenselian.subsingleton_extensions
    refine (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := F) (L := M)).mpr ?_
    rw [he, hf, hefL, hdeg]
  refine ⟨?_, ?_⟩
  · let e : M ≃ₗ[F] extendScalars (le_sup_left : F ≤ M) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rwa [← e.finrank_eq]
  · let N := extendScalars (le_sup_left : F ≤ M)
    let e : M ≃ₐ[F] N :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have : FiniteDimensional F N :=
      e.toLinearEquiv.finiteDimensional
    exact (isDefectlessIn_congr e).mp hdefM

end ValuativeRel
