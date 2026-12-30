/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxZorn

/-!
# Transitivity of immediate extensions

The composite of two immediate valuative extensions is immediate.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeExtension

/-- Helper for Kuhlmann §6.1.. -/
lemma residue_algebraMap_comp {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [ValuativeExtension A B] [ValuativeExtension B C]
    [ValuativeExtension A C] :
    algebraMap 𝓀[A] 𝓀[C] =
      (algebraMap 𝓀[B] 𝓀[C]).comp (algebraMap 𝓀[A] 𝓀[B]) := by
  ext x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  change IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[C])
      (IsLocalRing.residue 𝒪[A] a) =
    IsLocalRing.ResidueField.map (algebraMap 𝒪[B] 𝒪[C])
      (IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B])
        (IsLocalRing.residue 𝒪[A] a))
  simp [IsLocalRing.ResidueField.map_residue,
    ← IsScalarTower.algebraMap_apply 𝒪[A] 𝒪[B] 𝒪[C]]

/-- The composite of immediate extensions is immediate. (Kuhlmann, §6.1.) -/
theorem isImmediate_trans {A B C : Type u} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [ValuativeExtension A B] [ValuativeExtension B C]
    [ValuativeExtension A C]
    (hAB : IsImmediate A B) (hBC : IsImmediate B C) :
    IsImmediate A C :=
  ⟨by
      rw [← mapValueGroupWithZero_comp (K := A) (F := B) (L := C)]
      exact hBC.1.comp hAB.1,
    by
      rw [residue_algebraMap_comp (A := A) (B := B) (C := C)]
      exact hBC.2.comp hAB.2⟩

end ValuativeExtension
