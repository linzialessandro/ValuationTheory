/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemmaGeneral

/-!
# Infinite forms of Ostrowski's corollaries (Kuhlmann, Cor. 11.18–11.19)

**Corollary 11.18** in the book is an equality of supernatural numbers for an algebraic extension
that is normal or has a unique valuation extension, of arbitrary degree. Finite normal extensions
are `ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal`. This file adds the finite
unique-extension case and the arbitrary-degree case, expressed on finite subextensions: in a
normal algebraic extension those subextensions are cofinal, so they are the data of the
supernatural identity. Mathlib at this pin has no supernatural-number type.

**Corollary 11.19** for an immediate algebraic extension of a henselian field, of arbitrary
degree, is the statement that every finite subextension has degree a power of the residue
characteristic exponent. The clause about immediate algebraic approximation types needs
Kuhlmann's Chapter 8, which is not formalized here.

## Main results

* `ValuativeExtension.exists_finrank_eq_pow_mul_of_subsingleton` :
  **Kuhlmann, Corollary 11.18** (finite, unique extension).
* `ValuativeExtension.exists_finrank_eq_pow_mul_of_subsingleton_intermediate` :
  **Kuhlmann, Corollary 11.18** (arbitrary degree, unique extension).
* `ValuativeExtension.exists_finrank_eq_pow_mul_natCard_of_normal_intermediate` :
  **Kuhlmann, Corollary 11.18** (arbitrary degree, normal).
* `ValuativeExtension.exists_finrank_eq_pow_of_isImmediate_of_isHenselian_intermediate` :
  **Kuhlmann, Corollary 11.19** (arbitrary-degree immediate algebraic extensions).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.3, Corollaries 11.18
  and 11.19.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeExtension

section SubsingletonFinite

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [ValuativeRel K] [wL : ValuativeRel L] [hKL : ValuativeExtension K L]

/-- **Kuhlmann, Corollary 11.18** (finite unique-extension case): if `v` extends uniquely from `K`
to a finite extension `L`, then `[L : K] = p ^ n * e(L/K) * f(L/K)` for
`p = ringExpChar 𝓀[K]`. -/
theorem exists_finrank_eq_pow_mul_of_subsingleton [Subsingleton (ValuativeRel.extensions K L)] :
    ∃ n : ℕ, Module.finrank K L =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K L * inertiaDeg K L := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let eLE : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := eLE.toLinearEquiv.finiteDimensional
  let vL : ValuativeRel.extensions K L := ⟨wL, hKL⟩
  let vE : ValuativeRel.extensions K E := ValuativeRel.extensionsEquivOfAlgEquiv eLE vL
  have : Subsingleton (ValuativeRel.extensions K E) :=
    ⟨fun a b ↦ (ValuativeRel.extensionsEquivOfAlgEquiv eLE).symm.injective
      (Subsingleton.elim _ _)⟩
  have hloc : ValuativeRel.localDegree E vE = Module.finrank K E :=
    ValuativeRel.localDegree_eq_finrank_of_subsingleton E vE
  obtain ⟨n, hn⟩ := ValuativeRel.exists_localDegree_eq_pow_mul E vE
  rw [hloc, ValuativeRel.extensionRamificationIdx_extensionsEquivOfAlgEquiv eLE vL,
    ValuativeRel.extensionInertiaDeg_extensionsEquivOfAlgEquiv eLE vL] at hn
  have he : ValuativeRel.extensionRamificationIdx vL = ramificationIdx K L := rfl
  have hf : ValuativeRel.extensionInertiaDeg vL = inertiaDeg K L := rfl
  rw [he, hf, ← eLE.toLinearEquiv.finrank_eq] at hn
  exact ⟨n, hn⟩

end SubsingletonFinite

section ImmediateSub

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [wL : ValuativeRel L] [ValuativeExtension K L]

/-- A subextension of an immediate valuative extension is immediate. -/
private theorem isImmediate_intermediate (himm : IsImmediate K L) (E : IntermediateField K L) :
    letI := ValuativeRel.comap (algebraMap E L)
    haveI : ValuativeExtension K E := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
        ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
    haveI : ValuativeExtension E L := of_comap E L
    IsImmediate K E := by
  let := ValuativeRel.comap (algebraMap E L)
  have hKE : ValuativeExtension K E := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
  have hEL : ValuativeExtension E L := of_comap E L
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  constructor
  · intro γ
    obtain ⟨δ, hδ⟩ := himm.1 (mapValueGroupWithZero E L γ)
    refine ⟨δ, (mapValueGroupWithZero_strictMono (A := E) (B := L)).injective ?_⟩
    rw [← hδ]
    exact congrArg (fun f : _ →*₀ _ ↦ f δ)
      (mapValueGroupWithZero_comp (K := K) (F := E) (L := L))
  · intro α
    obtain ⟨β, hβ⟩ := himm.2 (algebraMap 𝓀[E] 𝓀[L] α)
    refine ⟨β, (algebraMap 𝓀[E] 𝓀[L]).injective ?_⟩
    rw [← hβ, ← IsScalarTower.algebraMap_apply 𝓀[K] 𝓀[E] 𝓀[L]]

end ImmediateSub

section Corollaries

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [wL : ValuativeRel L] [hKL : ValuativeExtension K L]

/-- **Kuhlmann, Corollary 11.18** (arbitrary degree, unique extension): if `v` extends uniquely
from `K` to an algebraic extension `L`, then every finite intermediate field `E` satisfies
`[E : K] = p ^ n * e(E/K) * f(E/K)`. -/
theorem exists_finrank_eq_pow_mul_of_subsingleton_intermediate
    [Algebra.IsAlgebraic K L] [Subsingleton (ValuativeRel.extensions K L)]
    (E : IntermediateField K L) [FiniteDimensional K E] :
    letI := ValuativeRel.comap (algebraMap E L)
    haveI : ValuativeExtension K E := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
        ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
    ∃ n : ℕ, Module.finrank K E =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K E * inertiaDeg K E := by
  let := ValuativeRel.comap (algebraMap E L)
  have hKE : ValuativeExtension K E := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
  have : Subsingleton (ValuativeRel.extensions K E) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    obtain ⟨u0⟩ := ValuativeRel.instNonemptyExtensions K L
    have hres (w : ValuativeRel.extensions K E) :
        ValuativeRel.restrictExtension K E L u0 = w := by
      let := w.1
      have : ValuativeExtension K E := w.2
      obtain ⟨u⟩ := ValuativeRel.instNonemptyExtensions E L
      let := u.1
      have : ValuativeExtension E L := u.2
      have hcomp : ValuativeExtension K L := comp (K := K) (F := E) (L := L)
      have hu : (⟨u.1, hcomp⟩ : ValuativeRel.extensions K L) = u0 :=
        Subsingleton.elim _ _
      have hval : u0.1 = u.1 := (congrArg Subtype.val hu).symm
      apply Subtype.ext
      ext a b
      rw [ValuativeRel.coe_restrictExtension, hval,
        @ValuativeRel.comap_vle_iff E L _ _ u.1 (algebraMap E L)]
      exact u.2.vle_iff_vle a b
    exact (hres w₁).symm.trans (hres w₂)
  exact exists_finrank_eq_pow_mul_of_subsingleton (K := K) (L := E)

/-- **Kuhlmann, Corollary 11.18** (arbitrary degree, normal case): if `L/K` is normal algebraic,
then every finite normal intermediate field `E` satisfies
`[E : K] = p ^ n * e(E/K) * f(E/K) * g(E/K)`. -/
theorem exists_finrank_eq_pow_mul_natCard_of_normal_intermediate
    [Normal K L]
    (E : IntermediateField K L) [FiniteDimensional K E] [Normal K E] :
    letI := ValuativeRel.comap (algebraMap E L)
    haveI : ValuativeExtension K E := ⟨fun a b ↦ by
      rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
        ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
    ∃ n : ℕ, Module.finrank K E =
      ringExpChar 𝓀[K] ^ n * ramificationIdx K E * inertiaDeg K E *
        Nat.card (ValuativeRel.extensions K E) := by
  let := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension K E := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
  exact exists_finrank_eq_pow_mul_natCard_of_normal (K := K) (L := E)

/-- **Kuhlmann, Corollary 11.19** (arbitrary-degree immediate extensions): if `K` is henselian and
`L/K` is an immediate algebraic extension, then every finite intermediate field `E` has degree a
power of `ringExpChar 𝓀[K]`. -/
theorem exists_finrank_eq_pow_of_isImmediate_of_isHenselian_intermediate
    [Algebra.IsAlgebraic K L] [ValuativeRel.IsHenselian K] (himm : IsImmediate K L)
    (E : IntermediateField K L) [FiniteDimensional K E] :
    ∃ n : ℕ, Module.finrank K E = ringExpChar 𝓀[K] ^ n := by
  let := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension K E := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L, vle_iff_vle]⟩
  have : ValuativeExtension E L := of_comap E L
  have himmE : IsImmediate K E := isImmediate_intermediate (K := K) (L := L) himm E
  exact exists_finrank_eq_pow_of_isImmediate_of_isHenselian (K := K) (L := E) himmE

end Corollaries

end ValuativeExtension
