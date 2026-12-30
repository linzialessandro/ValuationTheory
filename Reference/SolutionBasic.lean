/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Reference.Defs
public import ValuationTheory
public import ValuationTheory.Henselian.IsHenselization
public import ValuationTheory.Henselian.UniqueExtension
public import ValuationTheory.Ostrowski.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Solution proofs: ramification, henselianity, Ostrowski

Same statements as `Reference.ChallengeBasic`, proved from the library.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeRel Valuation Reference

namespace Challenge

variable {K L : Type*} [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

/-- Index: Lemma 6.13. The identity extension has ramification index `1`. -/
theorem ramificationIdx_self (K : Type*) [Field K] [ValuativeRel K] :
    ramificationIdx K K = 1 :=
  ValuativeExtension.ramificationIdx_self K

/-- Index: Lemma 6.13. The identity extension has inertia degree `1`. -/
theorem inertiaDeg_self (K : Type*) [Field K] [ValuativeRel K] :
    inertiaDeg K K = 1 :=
  ValuativeExtension.inertiaDeg_self K

/-- Index: Lemma 6.13. Immediate extensions are exactly those with `e = f = 1`. -/
theorem isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one :
    IsImmediate K L ↔ ramificationIdx K L = 1 ∧ inertiaDeg K L = 1 :=
  ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one

/-- Index: Lemma 6.12. Valuation-independent products are linearly independent. -/
theorem valuation_independence {I J : Type*} [Finite I] [Finite J]
    (z : I → L) (u : J → L) (hz_nz : ∀ i, z i ≠ 0)
    (hz_dist : ∀ i i', i ≠ i' → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      valuation L (algebraMap K L c * z i) ≠ valuation L (algebraMap K L d * z i'))
    (hu : ∀ j, valuation L (u j) = 1)
    (hindep : LinearIndependent 𝓀[K] (fun j ↦ residueOfValOne (hu j))) :
    LinearIndependent K (fun p : I × J ↦ z p.1 * u p.2) :=
  ValuativeExtension.valuation_independence z u hz_nz hz_dist hu hindep

/-- Index: Lemma 6.13. Fundamental inequality `e(L/K) f(L/K) ≤ [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_le_finrank [FiniteDimensional K L] :
    ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L :=
  ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank

/-- Index: Lemma 6.13. Classical alias of the fundamental inequality. -/
theorem fundamental_inequality [FiniteDimensional K L] :
    ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L :=
  ValuativeExtension.fundamental_inequality

/-- Index: Theorem 9.1. Hensel's lemma on `𝒪[K]` is unique extension. -/
theorem isHenselian_iff_hasUniqueExtensions (K : Type*) [Field K] [ValuativeRel K] :
    Reference.IsHenselian K ↔ Reference.HasUniqueExtensions K := by
  constructor
  · intro h
    have : ValuativeRel.IsHenselian K := ⟨h.henselianLocalRing⟩
    exact (ValuativeRel.isHenselian_iff_hasUniqueExtensions K).mp this
  · intro h
    have : ValuativeRel.IsHenselian K :=
      (ValuativeRel.isHenselian_iff_hasUniqueExtensions K).mpr h
    exact ⟨this.henselianLocalRing⟩

/-- Index: Theorem 7.39. A henselization maps uniquely into every henselian
valuative extension. -/
theorem henselization_existsUnique_algHom {K : Type*} {H : Type*} {F : Type*}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [wH : ValuativeRel H] [wF : ValuativeRel F]
    [Reference.IsHenselization K H] [ValuativeExtension K F]
    [Reference.IsHenselian F] :
    ∃! φ : H →ₐ[K] F, Reference.comap φ.toRingHom = wH := by
  have : ValuativeRel.IsHenselian F := ⟨inferInstance⟩
  have : ValuativeRel.IsHenselization K H :=
    { isSeparable := Reference.IsHenselization.isSeparable (K := K) (H := H)
      isHenselian :=
        ⟨(Reference.IsHenselization.isHenselian (K := K) (H := H)).henselianLocalRing⟩
      eq_top_of_isHenselian := fun E hE ↦ by
        let : ValuativeRel E := Reference.comap (algebraMap E H)
        exact Reference.IsHenselization.eq_top_of_isHenselian E
          ⟨hE.henselianLocalRing⟩ }
  simpa [Reference.comap, ValuativeRel.comap] using
    ValuativeRel.IsHenselization.existsUnique_algHom (K := K) (H := H) (F := F)

/-- Ramification index of one extension of the valuative relation. -/
noncomputable def extensionRamificationIdx {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] (w : Reference.extensions K L) : ℕ :=
  letI := w.1
  haveI : ValuativeExtension K L := w.2
  ramificationIdx K L

/-- Inertia degree of one extension of the valuative relation. -/
noncomputable def extensionInertiaDeg {K L : Type*} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] (w : Reference.extensions K L) : ℕ :=
  letI := w.1
  haveI : ValuativeExtension K L := w.2
  inertiaDeg K L

/-- Index: Theorem 7.49. Ostrowski's sum `∑ e(w) f(w) ≤ [L : K]`. -/
theorem sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank
    (K : Type*) (L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    [FiniteDimensional K L] [Fintype (Reference.extensions K L)] :
    ∑ w : Reference.extensions K L,
        extensionRamificationIdx w * extensionInertiaDeg w ≤
      Module.finrank K L := by
  have hext :
      (Reference.extensions K L : Type _) = ValuativeRel.extensions K L :=
    rfl
  have : Fintype (ValuativeRel.extensions K L) := hext ▸ inferInstance
  have hsum :
      ∑ w : Reference.extensions K L,
          extensionRamificationIdx w * extensionInertiaDeg w =
        ∑ w : ValuativeRel.extensions K L,
          ValuativeRel.extensionRamificationIdx w *
            ValuativeRel.extensionInertiaDeg w := by
    refine Fintype.sum_equiv (Equiv.cast hext) _ _ ?_
    intro w
    rfl
  rw [hsum]
  exact
    ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank
      K L

/-- Index: Corollary 7.50. For a finite normal valuative extension,
`e f g ≤ [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank
    (K : Type*) (L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    [FiniteDimensional K L] [Normal K L] [w₀ : ValuativeRel L]
    [h₀ : ValuativeExtension K L] :
    ramificationIdx K L * inertiaDeg K L *
        Nat.card (Reference.extensions K L) ≤
      Module.finrank K L := by
  have hext : Reference.extensions K L = ValuativeRel.extensions K L := rfl
  have hcard :
      Nat.card (Reference.extensions K L) =
        Nat.card (ValuativeRel.extensions K L) := by
    rw [hext]
  rw [hcard]
  exact ValuativeRel.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank
    (K := K) (L := L)

end Challenge
