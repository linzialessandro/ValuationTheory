/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaximalImmediateAmbient
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Power-set ambient for maximal immediate extensions

Immediate extensions have cardinality at most `|Kv|^|vK|`. Realizing them
inside the power set of Gravett's ambient type leaves enough room to
extend embeddings, which is needed to pass from poset maximality to
maximality of the valued field.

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

/-- Power set of Gravett's ambient type. (Kuhlmann, Lemma 8.21) -/
abbrev MaxAmbient (K : Type u) [Field K] [ValuativeRel K] :=
  Set (GravettAmbient K)

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma card_maxAmbient :
    Cardinal.mk (MaxAmbient K) = 2 ^ Cardinal.mk (GravettAmbient K) :=
  Cardinal.mk_set

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma gravett_lt_maxAmbient :
    Cardinal.mk (GravettAmbient K) < Cardinal.mk (MaxAmbient K) := by
  rw [card_maxAmbient]
  simpa using Cardinal.cantor (Cardinal.mk (GravettAmbient K))

/-- Helper for Kuhlmann Lemma 8.21. -/
lemma exists_embedding_maxAmbient {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (himm : IsImmediate K L) :
    Nonempty (L ↪ MaxAmbient K) :=
  (Cardinal.le_def _ _).mp <|
    (card_le_of_isImmediate himm).trans <| by
      rw [← card_gravettAmbient]
      exact (gravett_lt_maxAmbient (K := K)).le

/-- An immediate extension of `K` realized inside the power-set ambient. -/
structure MaxImm where
  carrier : Set (MaxAmbient K)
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

namespace MaxImm

instance (A : MaxImm (K := K)) : Field A.carrier := A.field
instance (A : MaxImm (K := K)) : Algebra K A.carrier := A.algebra
instance (A : MaxImm (K := K)) : ValuativeRel A.carrier := A.valuationRel
instance (A : MaxImm (K := K)) : ValuativeExtension K A.carrier :=
  A.valuativeExt

/-- Kuhlmann, §8.5, Lemma 8.21 and Theorem 8.22. -/
lemma isImmediate (A : MaxImm (K := K)) : IsImmediate K A.carrier :=
  A.immediate

end MaxImm

/-- The base field realized inside the power-set ambient. (Kuhlmann, Lemma 8.21) -/
noncomputable def baseMaxImm : MaxImm (K := K) :=
  let ι0 : K ↪ GravettAmbient K := ⟨gravettMap, gravettMap_injective⟩
  let ι : K ↪ MaxAmbient K :=
    ι0.trans ⟨fun x ↦ ({x} : Set (GravettAmbient K)),
      fun _ _ h ↦ Set.singleton_injective h⟩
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
