/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxField

/-!
# Realizing an immediate extension above a power-set realization

An immediate extension of a realized field embeds into the power-set
ambient while preserving the existing carrier, and therefore yields a
larger realization.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Realize `L` inside the power-set ambient, extending the carrier of
`A`. (Kuhlmann, Theorem 8.22) -/
noncomputable def realizeMaxImm (A : MaxImm (K := K))
    {L : Type u} [Field L] [Algebra A.carrier L]
    [ValuativeRel L] [ValuativeExtension A.carrier L]
    (himm : IsImmediate A.carrier L)
    (j : L ↪ MaxAmbient K)
    (_hj : ∀ x : A.carrier, j (algebraMap A.carrier L x) = x.1) :
    MaxImm (K := K) :=
  let e : L ≃ Set.range j.toFun := Equiv.ofInjective j.toFun j.injective
  letI : Field (Set.range j.toFun) := e.symm.field
  let eRing : L ≃+* Set.range j.toFun :=
    { toEquiv := e
      map_add' := fun x y ↦ by
        apply e.symm.injective
        have : e x + e y = e (x + y) := by
          change e (e.symm (e x) + e.symm (e y)) = e (x + y)
          simp
        exact (congrArg e.symm this).symm.trans (by simp)
      map_mul' := fun x y ↦ by
        apply e.symm.injective
        have : e x * e y = e (x * y) := by
          change e (e.symm (e x) * e.symm (e y)) = e (x * y)
          simp
        exact (congrArg e.symm this).symm.trans (by simp) }
  let algebraL : Algebra K L :=
    ((algebraMap A.carrier L).comp (algebraMap K A.carrier)).toAlgebra
  letI := algebraL
  have : IsScalarTower K A.carrier L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension K L :=
    ⟨fun x y ↦
      (ValuativeExtension.vle_iff_vle (A := A.carrier) (B := L)
        (algebraMap K A.carrier x) (algebraMap K A.carrier y)).trans
        (ValuativeExtension.vle_iff_vle (A := K) (B := A.carrier) x y)⟩
  have himmK : IsImmediate K L :=
    isImmediate_trans A.isImmediate himm
  let algebra : Algebra K (Set.range j.toFun) :=
    (eRing.toRingHom.comp (algebraMap K L)).toAlgebra
  let valuationRel : ValuativeRel (Set.range j.toFun) :=
    ValuativeRel.comap eRing.symm.toRingHom
  letI := algebra
  letI := valuationRel
  have hvle (x y : L) : eRing x ≤ᵥ eRing y ↔ x ≤ᵥ y := by
    change (ValuativeRel.comap eRing.symm.toRingHom).vle
        (eRing x) (eRing y) ↔ x ≤ᵥ y
    rw [ValuativeRel.comap_vle_iff]
    simp
  let algebraLR : Algebra L (Set.range j.toFun) :=
    eRing.toRingHom.toAlgebra
  letI := algebraLR
  have : ValuativeExtension L (Set.range j.toFun) := ⟨hvle⟩
  have : IsScalarTower K L (Set.range j.toFun) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension K (Set.range j.toFun) :=
    ⟨fun x y ↦ by
      have hx : algebraMap K (Set.range j.toFun) x =
          eRing (algebraMap K L x) := rfl
      have hy : algebraMap K (Set.range j.toFun) y =
          eRing (algebraMap K L y) := rfl
      rw [hx, hy, hvle]
      exact ValuativeExtension.vle_iff_vle (A := K) (B := L) x y⟩
  have himmRange := isImmediate_of_ringEquiv eRing hvle
  have himmN : IsImmediate K (Set.range j.toFun) :=
    isImmediate_trans himmK himmRange
  { carrier := Set.range j.toFun
    field := inferInstance
    algebra := algebra
    valuationRel := valuationRel
    valuativeExt := inferInstance
    immediate := himmN }

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma subset_realizeMaxImm (A : MaxImm (K := K))
    {L : Type u} [Field L] [Algebra A.carrier L]
    [ValuativeRel L] [ValuativeExtension A.carrier L]
    (himm : IsImmediate A.carrier L)
    (j : L ↪ MaxAmbient K)
    (hj : ∀ x : A.carrier, j (algebraMap A.carrier L x) = x.1) :
    A.carrier ⊆ (realizeMaxImm A himm j hj).carrier :=
  fun x hx ↦ ⟨algebraMap A.carrier L ⟨x, hx⟩, hj ⟨x, hx⟩⟩

end ValuativeRel
