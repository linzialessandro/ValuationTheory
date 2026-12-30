/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1LayerTransport
public import ValuationTheory.Tame.Lemma14_1Converse
public import ValuationTheory.Defect.ShiftingDefectTower

/-!
# Helpers for the converse of Lemma 14.1

Finite-dimensionality, pure inseparability, and compositum facts for
intermediate fields of iterated `p`-th root extensions.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- If `L / K` is finite, then `L` viewed over an intermediate field is finite.
(Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_extendScalars_of_finiteDimensional
    {F L : IntermediateField K K̃} (hFL : F ≤ L) [FiniteDimensional K L] :
    FiniteDimensional F (IntermediateField.extendScalars hFL) := by
  have : FiniteDimensional K (IntermediateField.extendScalars hFL) :=
    (show IntermediateField.extendScalars hFL ≃ₐ[K] L from
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun y ↦ ⟨y.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }).symm.toLinearEquiv.finiteDimensional
  exact FiniteDimensional.right K F _

/-- The compositum of a (possibly infinite) field with a finite field is finite
over the first field. (Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_extendScalars_sup_right
    (E F : IntermediateField K K̃) [FiniteDimensional K F] :
    FiniteDimensional E
      (IntermediateField.extendScalars (le_sup_right : E ≤ F ⊔ E)) :=
  finiteDimensional_extendScalars_sup E F

/-- A subextension of a finite intermediate field is finite. (Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_of_le {F L : IntermediateField K K̃} (hFL : F ≤ L)
    [FiniteDimensional K L] : FiniteDimensional K F :=
  FiniteDimensional.of_injective (IntermediateField.inclusion hFL).toLinearMap
    (IntermediateField.inclusion hFL).injective

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- An intermediate field of a purely inseparable extension is purely inseparable.
(Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_intermediateField (p : ℕ) [Fact p.Prime] [CharP K p]
    {L : IntermediateField K K̃} [IsPurelyInseparable K L]
    (F : IntermediateField K K̃) (hFL : F ≤ L) :
    IsPurelyInseparable K F := by
  have : CharP K̃ p := charP_algebraicClosure (K := K) (p := p)
  have : ExpChar F p :=
    expChar_of_injective_algebraMap (algebraMap K F).injective p
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K p
    (⟨x.1, hFL x.2⟩ : L)
  refine ⟨n, y, ?_⟩
  apply Subtype.ext
  exact congrArg (fun z : L ↦ (z : K̃)) hy

/-- Viewing a purely inseparable intermediate field over a subfield remains
purely inseparable. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_extendScalars (p : ℕ) [Fact p.Prime] [CharP K p]
    {F L : IntermediateField K K̃} (hFL : F ≤ L)
    [IsPurelyInseparable K L] :
    IsPurelyInseparable F (IntermediateField.extendScalars hFL) := by
  have : CharP K̃ p := charP_algebraicClosure (K := K) (p := p)
  have : ExpChar (IntermediateField.extendScalars hFL) p :=
    expChar_of_injective_algebraMap
      (algebraMap F (IntermediateField.extendScalars hFL)).injective p
  rw [isPurelyInseparable_iff_pow_mem F p]
  intro x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K p
    (⟨x.1, x.2⟩ : L)
  refine ⟨n, ⟨algebraMap K K̃ y, F.algebraMap_mem y⟩, ?_⟩
  apply Subtype.ext
  exact congrArg (fun z : L ↦ (z : K̃)) hy

/-- A finite purely inseparable intermediate field of an iterate is purely
inseparable over the base. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_of_le_pthRootIterate
    {n : ℕ} (L : IntermediateField K K̃)
    (hL : L ≤ pthRootIterate (K := K) (p := p) n) :
    IsPurelyInseparable K L :=
  have : IsPurelyInseparable K (pthRootIterate (K := K) (p := p) n) :=
    isPurelyInseparable_pthRootIterate (K := K) (p := p) n
  isPurelyInseparable_intermediateField p L hL

/-- The compositum of an iterate with a finite field inside the next iterate
stays inside the next iterate. (Kuhlmann, Lemma 14.1) -/
theorem sup_le_pthRootIterate_succ
    {n : ℕ} {F : IntermediateField K K̃}
    (hF : F ≤ pthRootIterate (K := K) (p := p) (n + 1)) :
    pthRootIterate (K := K) (p := p) n ⊔ F ≤
      pthRootIterate (K := K) (p := p) (n + 1) :=
  sup_le (pthRootIterate_le_succ (K := K) (p := p) n) hF

/-- Intersection of a finite field with an iterate is finite over the base.
(Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_inf_pthRootIterate
    {n : ℕ} (L : IntermediateField K K̃) [FiniteDimensional K L] :
    FiniteDimensional K
      (L ⊓ pthRootIterate (K := K) (p := p) n : IntermediateField K K̃) :=
  finiteDimensional_of_le inf_le_left

end ValuativeRel
