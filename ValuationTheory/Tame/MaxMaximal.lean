/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxRealize

/-!
# Poset-maximal realizations are maximal valued fields

A maximal element of the power-set poset admits no proper immediate
extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open Cardinal ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- A valued field is maximal when every immediate extension is trivial. (Kuhlmann, Theorem 8.22) -/
def IsMaximalField (F : Type u) [Field F] [ValuativeRel F] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra F L] [ValuativeRel L]
    [ValuativeExtension F L],
    IsImmediate F L → Function.Surjective (algebraMap F L)

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma le_realizeMaxImm (A : MaxImm (K := K))
    {L : Type u} [Field L] [Algebra A.carrier L]
    [ValuativeRel L] [ValuativeExtension A.carrier L]
    (himm : IsImmediate A.carrier L)
    (j : L ↪ MaxAmbient K)
    (hj : ∀ x : A.carrier, j (algebraMap A.carrier L x) = x.1) :
    A ≤ realizeMaxImm A himm j hj := by
  let algebraL : Algebra K L :=
    ((algebraMap A.carrier L).comp (algebraMap K A.carrier)).toAlgebra
  let := algebraL
  have : IsScalarTower K A.carrier L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let N := realizeMaxImm A himm j hj
  let e : L ≃ N.carrier := Equiv.ofInjective j.toFun j.injective
  let eRing : L ≃+* N.carrier :=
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
  have hincl (x : A.carrier) :
      MaxImm.incl (subset_realizeMaxImm A himm j hj) x =
        eRing (algebraMap A.carrier L x) :=
    Subtype.ext (hj x).symm
  refine ⟨subset_realizeMaxImm A himm j hj, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [hincl, hincl, hincl, map_add, map_add]
  · intro x y
    rw [hincl, hincl, hincl, map_mul, map_mul]
  · intro c
    rw [hincl]
    apply Subtype.ext
    change j (algebraMap A.carrier L (algebraMap K A.carrier c)) =
      j (algebraMap K L c)
    rw [← IsScalarTower.algebraMap_apply]
  · intro x y
    let := N.valuationRel
    have hvle (u v : L) : eRing u ≤ᵥ eRing v ↔ u ≤ᵥ v := by
      change (ValuativeRel.comap eRing.symm.toRingHom).vle
          (eRing u) (eRing v) ↔ u ≤ᵥ v
      rw [ValuativeRel.comap_vle_iff]
      simp
    rw [hincl, hincl, hvle]
    exact ValuativeExtension.vle_iff_vle (A := A.carrier) (B := L) x y

/-- A poset-maximal power-set realization is a maximal valued field. (Kuhlmann, Theorem 8.22) -/
theorem isMaximalField_of_isMax {A : MaxImm (K := K)} (hA : IsMax A) :
    IsMaximalField A.carrier := by
  intro L _ _ _ _ himm
  let algebraL : Algebra K L :=
    ((algebraMap A.carrier L).comp (algebraMap K A.carrier)).toAlgebra
  let := algebraL
  have : IsScalarTower K A.carrier L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : ValuativeExtension K L :=
    ⟨fun x y ↦
      (ValuativeExtension.vle_iff_vle (A := A.carrier) (B := L)
        (algebraMap K A.carrier x) (algebraMap K A.carrier y)).trans
        (ValuativeExtension.vle_iff_vle (A := K) (B := A.carrier) x y)⟩
  have himmK : IsImmediate K L := isImmediate_trans A.isImmediate himm
  have hcard : Cardinal.mk L ≤ Cardinal.mk (GravettAmbient K) := by
    rw [card_gravettAmbient]
    exact card_le_of_isImmediate himmK
  obtain ⟨j, hj⟩ := exists_embedding_extend_maxAmbient hcard
    ⟨Subtype.val, Subtype.val_injective⟩
    ⟨algebraMap A.carrier L, (algebraMap A.carrier L).injective⟩
  let N := realizeMaxImm A himm j hj
  have hle : A ≤ N := le_realizeMaxImm A himm j hj
  have hge : N ≤ A := hA hle
  intro z
  have hzN : j z ∈ N.carrier := ⟨z, rfl⟩
  have hzA : j z ∈ A.carrier := hge.choose hzN
  refine ⟨⟨j z, hzA⟩, ?_⟩
  apply j.injective
  exact hj ⟨j z, hzA⟩

/-- **Kuhlmann, Theorem 8.22**: every valued field admits a maximal
immediate extension. -/
theorem exists_maximal_immediate_extension :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : ValuativeRel M)
      (_ : ValuativeExtension K M),
      IsImmediate K M ∧ IsMaximalField M := by
  obtain ⟨A, hA⟩ := exists_isMax_maxImm (K := K)
  exact ⟨A.carrier, A.field, A.algebra, A.valuationRel, A.valuativeExt,
    A.isImmediate, isMaximalField_of_isMax hA⟩

end ValuativeRel
