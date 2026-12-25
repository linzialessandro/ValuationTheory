/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Conjugacy
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure

/-!
# Finiteness of valuation extensions for finite field extensions

For a finite field extension `L/K` (`[FiniteDimensional K L]`), this file proves that a valuation
subring `A` of `K` has only finitely many valuation subrings of `L` lying over it, and equivalently
that a valuative relation on `K` admits only finitely many extensions to `L`.

We also record the transport equivalences on `ValuationSubring.lyingOver` and
`ValuativeRel.extensions` induced by a `K`-algebra equivalence `L ≃ₐ[K] L'`.

## Main results

* `ValuationSubring.restrictLyingOver_surjective` : for a tower of field extensions `K → L → N`,
  restricting valuation subrings from `N` to `L` surjects `A.lyingOver N` onto `A.lyingOver L`.
* `ValuationSubring.instFiniteLyingOver` : `Finite (A.lyingOver L)` for `[FiniteDimensional K L]`.
* `ValuativeRel.instFiniteExtensions` : `Finite (ValuativeRel.extensions K L)` for
  `[FiniteDimensional K L]`.
* `ValuationSubring.lyingOverEquivOfAlgEquiv`, `ValuativeRel.extensionsEquivOfAlgEquiv` :
  transport of extensions along a `K`-algebra isomorphism `L ≃ₐ[K] L'`.

## Implementation notes

Finiteness is proved in full universe generality (`K : Type u`, `L : Type v`) by embedding `L` into
the normal closure `N = IntermediateField.normalClosure K L (AlgebraicClosure K)`. Since `L/K` is
finite, `N/K` is finite and normal, so `N ≃ₐ[K] N` is finite and acts transitively on
`A.lyingOver N` (Kuhlmann, Theorem 6.52); hence `A.lyingOver N` is finite, and surjectivity of
restriction from `N` to `L` yields finiteness of `A.lyingOver L`. The sharper cardinality bound
`Nat.card (extensions K L) ≤ Module.finrank K L` is deduced from Ostrowski's sum in
`ValuationTheory.Ostrowski.Sum`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6 (Theorem 6.52, Corollary 6.56) and
  §7.9.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuationSubring

section Restriction

variable {K L N : Type*} [Field K] [Field L] [Field N] [Algebra K L] [Algebra L N] [Algebra K N]
  [IsScalarTower K L N]

/-- Restricting a valuation subring of `N` lying over `A` along `algebraMap L N` gives a valuation
subring of `L` lying over `A`. -/
def restrictLyingOver (A : ValuationSubring K) (C : A.lyingOver N) : A.lyingOver L :=
  ⟨C.1.comap (algebraMap L N), by
    rw [mem_lyingOver, comap_comap, ← IsScalarTower.algebraMap_eq K L N]
    exact C.2⟩

@[simp]
theorem coe_restrictLyingOver (A : ValuationSubring K) (C : A.lyingOver N) :
    (restrictLyingOver (L := L) A C : ValuationSubring L) = C.1.comap (algebraMap L N) :=
  rfl

/-- For a tower of field extensions `K → L → N`, restriction surjects `A.lyingOver N` onto
`A.lyingOver L` (existence of extensions from `L` to `N`). -/
theorem restrictLyingOver_surjective (A : ValuationSubring K) :
    Function.Surjective (restrictLyingOver (L := L) (N := N) A) := by
  intro B
  obtain ⟨C, hC⟩ := exists_comap_eq (algebraMap L N) B.1
  have hCA : C ∈ A.lyingOver N := by
    rw [mem_lyingOver, IsScalarTower.algebraMap_eq K L N, ← comap_comap, hC]
    exact B.2
  exact ⟨⟨C, hCA⟩, Subtype.ext hC⟩

end Restriction

section Finite

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- For a finite normal extension `N/K`, `A.lyingOver N` is finite, because the finite group
`N ≃ₐ[K] N` acts transitively on it. -/
private theorem finite_lyingOver_of_normal [FiniteDimensional K L] [Normal K L]
    (A : ValuationSubring K) : Finite (A.lyingOver L) := by
  obtain ⟨B₀⟩ := instNonemptyLyingOver A L
  have hsurj : Function.Surjective (fun σ : L ≃ₐ[K] L ↦ σ • B₀) :=
    fun B ↦ MulAction.exists_smul_eq (L ≃ₐ[K] L) B₀ B
  exact Finite.of_surjective _ hsurj

/-- For a finite field extension `L/K`, any valuation subring `A` of `K` has only finitely many
valuation subrings of `L` lying over it
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.56 / §7.9). -/
instance instFiniteLyingOver [FiniteDimensional K L] (A : ValuationSubring K) :
    Finite (A.lyingOver L) := by
  let N : IntermediateField K (AlgebraicClosure K) :=
    IntermediateField.normalClosure K L (AlgebraicClosure K)
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let ψ : L →ₐ[K] N := φ.codRestrict N.toSubalgebra fun x ↦ φ.fieldRange_le_normalClosure ⟨x, rfl⟩
  let : Algebra L N := ψ.toRingHom.toAlgebra
  have : IsScalarTower K L N := .of_algebraMap_eq fun k ↦ by
    change algebraMap K N k = ψ (algebraMap K L k)
    exact (ψ.commutes k).symm
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have : Normal K N := normalClosure.normal K L (AlgebraicClosure K)
  have : Finite (A.lyingOver N) := finite_lyingOver_of_normal A
  exact Finite.of_surjective (restrictLyingOver (L := L) (N := N) A)
    (restrictLyingOver_surjective A)

end Finite

section Transport

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']

/-- A `K`-algebra equivalence `e : L ≃ₐ[K] L'` induces a bijection `A.lyingOver L ≃ A.lyingOver L'`
by pullback along `e.symm`. -/
def lyingOverEquivOfAlgEquiv (A : ValuationSubring K) (e : L ≃ₐ[K] L') :
    A.lyingOver L ≃ A.lyingOver L' where
  toFun B := ⟨B.1.comap e.symm.toRingHom, by
    rw [mem_lyingOver, comap_comap]
    have hcomp : e.symm.toRingHom.comp (algebraMap K L') = algebraMap K L := by
      ext k; exact e.symm.commutes k
    rw [hcomp]
    exact B.2⟩
  invFun B' := ⟨B'.1.comap e.toRingHom, by
    rw [mem_lyingOver, comap_comap]
    have hcomp : e.toRingHom.comp (algebraMap K L) = algebraMap K L' := by
      ext k; exact e.commutes k
    rw [hcomp]
    exact B'.2⟩
  left_inv B := Subtype.ext <| by
    dsimp only
    rw [comap_comap]
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by ext x; simp
    rw [hid]
    ext x
    simp
  right_inv B' := Subtype.ext <| by
    dsimp only
    rw [comap_comap]
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id L' := by ext x; simp
    rw [hid]
    ext x
    simp

@[simp]
theorem coe_lyingOverEquivOfAlgEquiv_apply (A : ValuationSubring K) (e : L ≃ₐ[K] L')
    (B : A.lyingOver L) :
    (lyingOverEquivOfAlgEquiv A e B : ValuationSubring L') = B.1.comap e.symm.toRingHom :=
  rfl

@[simp]
theorem coe_lyingOverEquivOfAlgEquiv_symm_apply (A : ValuationSubring K) (e : L ≃ₐ[K] L')
    (B' : A.lyingOver L') :
    ((lyingOverEquivOfAlgEquiv A e).symm B' : ValuationSubring L) = B'.1.comap e.toRingHom :=
  rfl

end Transport

end ValuationSubring

namespace ValuativeRel

section Finite

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]

/-- For a finite field extension `L/K`, a valuative relation on `K` admits only finitely many
extensions to `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Corollary 6.56 / §7.9). -/
instance instFiniteExtensions [FiniteDimensional K L] : Finite (extensions K L) :=
  (extensionsEquivLyingOver K L).finite_iff.mpr inferInstance

end Finite

section Transport

variable {K L L' : Type*} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
  [ValuativeRel K]

/-- A `K`-algebra equivalence `e : L ≃ₐ[K] L'` induces a bijection
`extensions K L ≃ extensions K L'` by pulling back valuative relations along `e.symm`. -/
noncomputable def extensionsEquivOfAlgEquiv (e : L ≃ₐ[K] L') :
    extensions K L ≃ extensions K L' where
  toFun w := ⟨@ValuativeRel.comap L' L _ _ w.1 e.symm.toRingHom, by
    let := w.1
    have : ValuativeExtension K L := w.2
    let := @ValuativeRel.comap L' L _ _ w.1 e.symm.toRingHom
    refine ⟨fun x y ↦ ?_⟩
    rw [@comap_vle_iff L' L _ _ w.1]
    change w.1.vle (e.symm (algebraMap K L' x)) (e.symm (algebraMap K L' y)) ↔ _
    rw [e.symm.commutes, e.symm.commutes]
    exact ValuativeExtension.vle_iff_vle x y⟩
  invFun w' := ⟨@ValuativeRel.comap L L' _ _ w'.1 e.toRingHom, by
    let := w'.1
    have : ValuativeExtension K L' := w'.2
    let := @ValuativeRel.comap L L' _ _ w'.1 e.toRingHom
    refine ⟨fun x y ↦ ?_⟩
    rw [@comap_vle_iff L L' _ _ w'.1]
    change w'.1.vle (e (algebraMap K L x)) (e (algebraMap K L y)) ↔ _
    rw [e.commutes, e.commutes]
    exact ValuativeExtension.vle_iff_vle x y⟩
  left_inv w := Subtype.ext <| by
    dsimp only
    rw [@comap_comap L L' L _ _ _ w.1 e.symm.toRingHom e.toRingHom]
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id L := by ext x; simp
    rw [hid]
    exact @comap_id L _ w.1
  right_inv w' := Subtype.ext <| by
    dsimp only
    rw [@comap_comap L' L L' _ _ _ w'.1 e.toRingHom e.symm.toRingHom]
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id L' := by ext x; simp
    rw [hid]
    exact @comap_id L' _ w'.1

@[simp]
theorem coe_extensionsEquivOfAlgEquiv_apply (e : L ≃ₐ[K] L') (w : extensions K L) :
    (extensionsEquivOfAlgEquiv e w : ValuativeRel L') =
      @ValuativeRel.comap L' L _ _ w.1 e.symm.toRingHom :=
  rfl

@[simp]
theorem coe_extensionsEquivOfAlgEquiv_symm_apply (e : L ≃ₐ[K] L') (w' : extensions K L') :
    ((extensionsEquivOfAlgEquiv e).symm w' : ValuativeRel L) =
      @ValuativeRel.comap L L' _ _ w'.1 e.toRingHom :=
  rfl

end Transport

end ValuativeRel
