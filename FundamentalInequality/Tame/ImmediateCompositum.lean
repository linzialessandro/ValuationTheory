/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.CoarseningDefectless
public import FundamentalInequality.Tame.DefectlessInfinite
public import FundamentalInequality.Tame.Lemma14_1Full

/-!
# Immediate compositum with a defectless extension (Kuhlmann, Lemma 6.8)

If `F/K` is finite and immediate and `L/K` is finite defectless, then
`F.L/L` is immediate.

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
private theorem finrank_sup_le_of_finite
    (F L : IntermediateField K K̃) [FiniteDimensional K L]
    [FiniteDimensional K F] :
    Module.finrank F
        (extendScalars (le_sup_left : F ≤ F ⊔ L)) ≤
      Module.finrank K L := by
  let N := extendScalars (le_sup_left : F ≤ F ⊔ L)
  have : FiniteDimensional F N :=
    finiteDimensional_extendScalars_sup_left F L
  have hspan := span_basis_extendScalars_sup F L
  have hcard : Fintype.card (Fin (Module.finrank K L)) =
      Module.finrank K L := Fintype.card_fin _
  refine (finrank_le_of_span_eq_top hspan).trans ?_
  simp [hcard]

/-- Finite case of **Kuhlmann, Lemma 6.8**: compositum of a finite
immediate extension with a finite defectless extension is immediate
over the defectless extension. -/
theorem isImmediate_sup_of_finite_isImmediate_of_isDefectlessIn
    (F L : IntermediateField K K̃)
    [FiniteDimensional K F] [FiniteDimensional K L]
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
  have : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_sup F L
  have : FiniteDimensional F M := FiniteDimensional.right K F M
  have : FiniteDimensional L M := FiniteDimensional.right K L M
  have hsubL : Subsingleton (extensions K L) :=
    IsHenselian.subsingleton_extensions
  have hefL : ramificationIdx K L * inertiaDeg K L =
      Module.finrank K L :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := K) (L := L)).mp hL
  have hle_deg : Module.finrank F M ≤ Module.finrank K L := by
    have hN := finrank_sup_le_of_finite F L
    let e : M ≃ₗ[F] extendScalars (le_sup_left : F ≤ M) :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rwa [e.finrank_eq]
  have heF : ramificationIdx K F = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
      hF).1
  have hfF : inertiaDeg K F = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
      hF).2
  have he_tower_L :=
    (ramificationIdx_mul_ramificationIdx
      (K := K) (F := L) (L := M)).symm
  have he_tower_F :=
    (ramificationIdx_mul_ramificationIdx
      (K := K) (F := F) (L := M)).symm
  have hf_tower_L :=
    (inertiaDeg_mul_inertiaDeg (K := K) (F := L) (L := M)).symm
  have hf_tower_F :=
    (inertiaDeg_mul_inertiaDeg (K := K) (F := F) (L := M)).symm
  rw [heF, one_mul] at he_tower_F
  rw [hfF, one_mul] at hf_tower_F
  have hfund : ramificationIdx F M * inertiaDeg F M ≤
      Module.finrank F M :=
    ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := M)
  have he_ge : ramificationIdx K L ≤ ramificationIdx K M := by
    rw [he_tower_L]
    exact Nat.le_mul_of_pos_right _
      (Nat.pos_of_ne_zero
        (ramificationIdx_ne_zero (K := L) (L := M)))
  have hf_ge : inertiaDeg K L ≤ inertiaDeg K M := by
    rw [hf_tower_L]
    exact Nat.le_mul_of_pos_right _
      (inertiaDeg_pos (K := L) (L := M))
  have hprod_ge : ramificationIdx K L * inertiaDeg K L ≤
      ramificationIdx K M * inertiaDeg K M :=
    Nat.mul_le_mul he_ge hf_ge
  have hprod_le : ramificationIdx K M * inertiaDeg K M ≤
      Module.finrank K L := by
    have : ramificationIdx F M * inertiaDeg F M ≤
        Module.finrank K L := hfund.trans hle_deg
    rwa [← he_tower_F, ← hf_tower_F] at this
  have hprod : ramificationIdx K M * inertiaDeg K M =
      Module.finrank K L :=
    le_antisymm hprod_le (hefL ▸ hprod_ge)
  have heq : ramificationIdx K M = ramificationIdx K L ∧
      inertiaDeg K M = inertiaDeg K L := by
    have heL0 : ramificationIdx K L ≠ 0 :=
      ramificationIdx_ne_zero (K := K) (L := L)
    have hfL0 : inertiaDeg K L ≠ 0 :=
      (inertiaDeg_pos (K := K) (L := L)).ne'
    have heM0 : ramificationIdx K M ≠ 0 :=
      ramificationIdx_ne_zero (K := K) (L := M)
    have hfM0 : inertiaDeg K M ≠ 0 :=
      (inertiaDeg_pos (K := K) (L := M)).ne'
    constructor
    · apply le_antisymm ?_ he_ge
      exact Nat.le_of_mul_le_mul_right
        (by
          have : ramificationIdx K M * inertiaDeg K L ≤
              ramificationIdx K L * inertiaDeg K L := by
            calc ramificationIdx K M * inertiaDeg K L
                ≤ ramificationIdx K M * inertiaDeg K M :=
                  Nat.mul_le_mul_left _ hf_ge
              _ = ramificationIdx K L * inertiaDeg K L := by
                  rw [hprod, hefL]
          exact this)
        (Nat.pos_of_ne_zero hfL0)
    · apply le_antisymm ?_ hf_ge
      exact Nat.le_of_mul_le_mul_left
        (by
          have : ramificationIdx K L * inertiaDeg K M ≤
              ramificationIdx K L * inertiaDeg K L := by
            calc ramificationIdx K L * inertiaDeg K M
                ≤ ramificationIdx K M * inertiaDeg K M :=
                  Nat.mul_le_mul_right _ he_ge
              _ = ramificationIdx K L * inertiaDeg K L := by
                  rw [hprod, hefL]
          exact this)
        (Nat.pos_of_ne_zero heL0)
  have heLM : ramificationIdx L M = 1 := by
    have := he_tower_L
    rw [heq.1] at this
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero
        (ramificationIdx_ne_zero (K := K) (L := L)))
      (by rw [mul_one]; exact this.symm)
  have hfLM : inertiaDeg L M = 1 := by
    have := hf_tower_L
    rw [heq.2] at this
    exact Nat.eq_of_mul_eq_mul_left
      (inertiaDeg_pos (K := K) (L := L))
      (by rw [mul_one]; exact this.symm)
  exact isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
    ⟨heLM, hfLM⟩

end ValuativeRel
