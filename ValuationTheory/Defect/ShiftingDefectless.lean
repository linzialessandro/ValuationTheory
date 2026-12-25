/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefect
public import ValuationTheory.Defect.HenselizationFinite

/-!
# Defectless fields under ramification subextensions (Kuhlmann, Theorem 11.79)

Let `(K, v)` be a henselian valued field with algebraic closure `K̃` and absolute ramification
field `K^r = ValuativeRel.absoluteRamificationField K`. For any intermediate field `L ≤ K^r` of
`K̃ / K`, carrying the unique extension of `v`, `(L, v)` is a defectless field if and only if
`(K, v)` is.

## Main results

* `ValuativeRel.isDefectless_iff_of_le_absoluteRamificationField` : **Kuhlmann, Theorem 11.79**
  (henselian specialization): for `L ≤ K^r`, `IsDefectless L ↔ IsDefectless K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Theorem 11.79.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Theorem 11.79** (henselian specialization, as Lemma 11.78 in `ShiftingDefect.lean`):
for a henselian valued field `(K, v)` and an intermediate field `L ≤ K^r` of `K̃ / K`, carrying
the unique extension of `v`, `(L, v)` is a defectless field if and only if `(K, v)` is. Kuhlmann
allows any normal `Ω / K` over any valued field; here `Ω = K̃`. The separably and inseparably
defectless variants of the book are not formalized (the repository does not define these
notions). -/
theorem isDefectless_iff_of_le_absoluteRamificationField (L : IntermediateField K K̃)
    (hL : L ≤ absoluteRamificationField K) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    IsDefectless L ↔ IsDefectless K := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L K̃)
  constructor
  · intro _
    refine ⟨fun E _ ↦ ?_⟩
    have : FiniteDimensional L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      finiteDimensional_extendScalars_sup L E
    exact (isDefectlessIn_sup_iff L E hL).mp
      (IsDefectless.isDefectlessIn (K := L)
        (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)))
  · intro _
    refine ⟨fun M _ ↦ ?_⟩
    have : Module.IsTorsionFree L M :=
      DivisionSemiring.to_moduleIsTorsionFree (𝕜 := L) (M := M)
    have : Module.IsTorsionFree L K̃ :=
      DivisionSemiring.to_moduleIsTorsionFree (𝕜 := L) (M := K̃)
    let φ : M →ₐ[L] K̃ := IsAlgClosed.lift
    let M' : IntermediateField L K̃ := φ.fieldRange
    let e : M ≃ₐ[L] M' := AlgEquiv.ofInjectiveField φ
    have : FiniteDimensional L M' := e.toLinearEquiv.finiteDimensional
    obtain ⟨E, -, hEfin, hM'_le⟩ :=
      exists_finiteDimensional_le_and_le_sup (⊤ : IntermediateField K K̃) L M' (by simp)
    let EL : IntermediateField L K̃ := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
    have hM'_EL : M' ≤ EL := hM'_le
    let : Algebra M' EL := RingHom.toAlgebra (IntermediateField.inclusion hM'_EL).toRingHom
    have : IsScalarTower L M' EL := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional L EL := finiteDimensional_extendScalars_sup L E
    have hEL_def : IsDefectlessIn L EL :=
      (isDefectlessIn_sup_iff L E hL).mpr (IsDefectless.isDefectlessIn_intermediateField E)
    exact (isDefectlessIn_congr e).mpr (IsDefectlessIn.of_tower L M' EL hEL_def)

end ValuativeRel
