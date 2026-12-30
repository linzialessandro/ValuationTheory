/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.GravettBound
public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Immediate extensions realized in Gravett's ambient type

Every immediate extension of `(K, v)` embeds into a fixed type of
cardinality `|Kv|^|vK|`. This file records such realizations, which form
the poset used to produce maximal immediate extensions.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Lemma 8.21 and Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open Cardinal ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Ambient type of cardinality `|Kv|^|vK|`. (Kuhlmann, Lemma 8.21) -/
abbrev GravettAmbient (K : Type u) [Field K] [ValuativeRel K] :=
  (ValueGroupWithZero K)ˣ → 𝓀[K]

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma card_gravettAmbient :
    Cardinal.mk (GravettAmbient K) =
      Cardinal.mk 𝓀[K] ^ Cardinal.mk (ValueGroupWithZero K)ˣ := by
  rw [GravettAmbient, Cardinal.mk_arrow]
  simp

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma exists_embedding_gravettAmbient {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (himm : IsImmediate K L) :
    Nonempty (L ↪ GravettAmbient K) :=
  (Cardinal.le_def _ _).mp <| by
    rw [card_gravettAmbient]
    exact card_le_of_isImmediate himm

/-- An immediate extension of `K` realized as a subset of the ambient type. -/
structure AmbientImm where
  carrier : Set (GravettAmbient K)
  field : Field carrier
  algebra : letI := field; Algebra K carrier
  valuationRel : letI := field; ValuativeRel carrier
  valuativeExt :
    letI := field
    letI := algebra
    letI := valuationRel
    ValuativeExtension K carrier
  immediate :
    letI := field
    letI := algebra
    letI := valuationRel
    letI := valuativeExt
    IsImmediate K carrier

namespace AmbientImm

instance (A : AmbientImm (K := K)) : Field A.carrier := A.field
instance (A : AmbientImm (K := K)) : Algebra K A.carrier := A.algebra
instance (A : AmbientImm (K := K)) : ValuativeRel A.carrier := A.valuationRel
instance (A : AmbientImm (K := K)) : ValuativeExtension K A.carrier :=
  A.valuativeExt

/-- Kuhlmann, §8.5, Lemma 8.21 and Theorem 8.22. -/
lemma isImmediate (A : AmbientImm (K := K)) : IsImmediate K A.carrier :=
  A.immediate

end AmbientImm

/-- A valuation-preserving ring equivalence makes the target an immediate
extension of the source. (Kuhlmann, Lemma 8.21) -/
theorem isImmediate_of_ringEquiv {A B : Type*} [Field A] [Field B]
    [ValuativeRel A] [ValuativeRel B] (e : A ≃+* B)
    (he : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) :
    letI : Algebra A B := e.toRingHom.toAlgebra
    haveI : ValuativeExtension A B := ⟨fun x y ↦ he x y⟩
    IsImmediate A B := by
  let : Algebra A B := e.toRingHom.toAlgebra
  have : ValuativeExtension A B := ⟨fun x y ↦ he x y⟩
  refine ⟨fun γ ↦ ?_, fun ζ ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := valuation_surjective (K := B) γ
    refine ⟨valuation A (e.symm y), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change valuation B (e (e.symm y)) = valuation B y
    rw [e.apply_symm_apply]
  · obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective ζ
    have hy : e.symm y.1 ∈ 𝒪[A] := by
      change valuation A (e.symm y.1) ≤ 1
      have hle : e.symm y.1 ≤ᵥ (1 : A) := by
        have := he (e.symm y.1) 1
        rw [e.apply_symm_apply, map_one] at this
        exact this.mp ((valuation B).vle_iff_le.mpr y.2)
      exact (valuation A).vle_iff_le.mp hle
    refine ⟨IsLocalRing.residue 𝒪[A] ⟨e.symm y.1, hy⟩, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[A] 𝒪[B])
        (IsLocalRing.residue 𝒪[A] ⟨e.symm y.1, hy⟩) =
      IsLocalRing.residue 𝒪[B] y
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    apply Subtype.ext
    change e (e.symm y.1) = y.1
    exact e.apply_symm_apply y.1

/-- The base field realized inside the ambient type via Gravett's map. (Kuhlmann, Lemma 8.21) -/
noncomputable def baseAmbientImm : AmbientImm (K := K) :=
  let ι : K ↪ GravettAmbient K := ⟨gravettMap, gravettMap_injective⟩
  let e : K ≃ Set.range ι.toFun := Equiv.ofInjective ι.toFun ι.injective
  letI : Field (Set.range ι.toFun) := e.symm.field
  let eRing : K ≃+* Set.range ι.toFun :=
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
  let algebra : Algebra K (Set.range ι.toFun) := eRing.toRingHom.toAlgebra
  let valuationRel : ValuativeRel (Set.range ι.toFun) :=
    ValuativeRel.comap eRing.symm.toRingHom
  letI := algebra
  letI := valuationRel
  have hvle (x y : K) : eRing x ≤ᵥ eRing y ↔ x ≤ᵥ y := by
    change (ValuativeRel.comap eRing.symm.toRingHom).vle
        (eRing x) (eRing y) ↔ x ≤ᵥ y
    rw [ValuativeRel.comap_vle_iff]
    simp
  have himm := isImmediate_of_ringEquiv eRing hvle
  { carrier := Set.range ι.toFun
    field := inferInstance
    algebra := algebra
    valuationRel := valuationRel
    valuativeExt := ⟨hvle⟩
    immediate := himm }

end ValuativeRel
