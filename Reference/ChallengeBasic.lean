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
# Challenge statements: ramification, henselianity, Ostrowski

Independent statements of the Stage 1–5 flagships. Proofs are `sorry`.
Each docstring cites the Kuhlmann index entry.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemmas 6.12–6.13,
  Theorem 7.49, Corollary 7.50, Theorem 9.1, Theorem 7.39.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeRel Valuation Reference

namespace Challenge

variable {K L : Type*} [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

/-- Index: Lemma 6.13. The identity extension has ramification index `1`. -/
theorem ramificationIdx_self (K : Type*) [Field K] [ValuativeRel K] :
    ramificationIdx K K = 1 := by
  sorry

/-- Index: Lemma 6.13. The identity extension has inertia degree `1`. -/
theorem inertiaDeg_self (K : Type*) [Field K] [ValuativeRel K] :
    inertiaDeg K K = 1 := by
  sorry

/-- Index: Lemma 6.13. Immediate extensions are exactly those with `e = f = 1`. -/
theorem isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one :
    IsImmediate K L ↔ ramificationIdx K L = 1 ∧ inertiaDeg K L = 1 := by
  sorry

/-- Index: Lemma 6.12. Valuation-independent products are linearly independent. -/
theorem valuation_independence {I J : Type*} [Finite I] [Finite J]
    (z : I → L) (u : J → L) (hz_nz : ∀ i, z i ≠ 0)
    (hz_dist : ∀ i i', i ≠ i' → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      valuation L (algebraMap K L c * z i) ≠ valuation L (algebraMap K L d * z i'))
    (hu : ∀ j, valuation L (u j) = 1)
    (hindep : LinearIndependent 𝓀[K] (fun j ↦ residueOfValOne (hu j))) :
    LinearIndependent K (fun p : I × J ↦ z p.1 * u p.2) := by
  sorry

/-- Index: Lemma 6.13. Fundamental inequality `e(L/K) f(L/K) ≤ [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_le_finrank [FiniteDimensional K L] :
    ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L := by
  sorry

/-- Index: Lemma 6.13. Classical alias of the fundamental inequality. -/
theorem fundamental_inequality [FiniteDimensional K L] :
    ramificationIdx K L * inertiaDeg K L ≤ Module.finrank K L := by
  sorry

/-- Index: Theorem 9.1. Hensel's lemma on `𝒪[K]` is unique extension. -/
theorem isHenselian_iff_hasUniqueExtensions (K : Type*) [Field K] [ValuativeRel K] :
    Reference.IsHenselian K ↔ Reference.HasUniqueExtensions K := by
  sorry

/-- Index: Theorem 7.39. A henselization maps uniquely into every henselian
valuative extension. -/
theorem henselization_existsUnique_algHom {K : Type*} {H : Type*} {F : Type*}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [wH : ValuativeRel H] [wF : ValuativeRel F]
    [Reference.IsHenselization K H] [ValuativeExtension K F]
    [Reference.IsHenselian F] :
    ∃! φ : H →ₐ[K] F, Reference.comap φ.toRingHom = wH := by
  sorry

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
  sorry

/-- Index: Corollary 7.50. For a finite normal valuative extension,
`e f g ≤ [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank
    (K : Type*) (L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    [FiniteDimensional K L] [Normal K L] [w₀ : ValuativeRel L]
    [h₀ : ValuativeExtension K L] :
    ramificationIdx K L * inertiaDeg K L *
        Nat.card (Reference.extensions K L) ≤
      Module.finrank K L := by
  sorry

end Challenge
