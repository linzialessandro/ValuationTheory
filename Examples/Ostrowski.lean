/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import Examples.ArtinSchreierDefect.ResidueGeneral
import Examples.PadicSqrtP.Stage3
import ValuationTheory.Ostrowski.Equality
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Examples of Ostrowski's fundamental inequality (Stage 5)

Worked checks exercising Stage 5 (`ValuationTheory.Ostrowski.Finite`, `Invariants`,
`DoubleCoset`, `LocalDegree`, `Sum`, `IdealBridge`, and `Equality`):

* Finiteness of `extensions K L`, `Nat.card (extensions K L) ≤ [L : K]`, Ostrowski's fundamental
  inequality `∑ w, e(w) * f(w) ≤ [L : K]` (Kuhlmann, Theorem 7.49), and the normal-extension bound
  `e * f * g ≤ [L : K]` (Corollary 7.50) for arbitrary-rank valuations.
* Strict inequality in Ostrowski's sum on the Artin–Schreier defect family for every prime `p`:
  `∑ᶠ w, e(w) * f(w) = 1 < p = [L : K]`, reusing `Examples/ArtinSchreierDefect`.
* Equality in Ostrowski's sum for `ℚ_[p](√p) / ℚ_[p]` (reusing `Examples/PadicSqrtP`) and for any
  finite separable extension over a field whose valuation ring is a DVR (such as `ℚ_[p]`).
-/

-- Arbitrary-rank Ostrowski fundamental inequality (Kuhlmann, Theorem 7.49) and cardinality bound.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] :
    Finite (ValuativeRel.extensions K L) ∧
      Nat.card (ValuativeRel.extensions K L) ≤ Module.finrank K L ∧
      (∑ᶠ w : ValuativeRel.extensions K L,
        ValuativeRel.extensionRamificationIdx w * ValuativeRel.extensionInertiaDeg w) ≤
        Module.finrank K L :=
  ⟨inferInstance,
    ValuativeRel.natCard_extensions_le_finrank K L,
    ValuativeRel.finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L⟩

-- Kuhlmann, Corollary 7.50: `e * f * g ≤ [L : K]` for a finite normal valuative extension.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L *
        Nat.card (ValuativeRel.extensions K L) ≤
      Module.finrank K L :=
  ValuativeRel.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank K L

-- Strict inequality in Ostrowski's sum (defect extension): for every prime `p`, the
-- Artin–Schreier defect extension `Extension p / Hull p` has `∑ᶠ w, e(w) * f(w) = 1 < p = [L : K]`.
example (p : ℕ) [Fact p.Prime] :
    (∑ᶠ w : ValuativeRel.extensions (ArtinSchreierDefect.Hull p)
        (ArtinSchreierDefect.General.Extension p),
      ValuativeRel.extensionRamificationIdx w * ValuativeRel.extensionInertiaDeg w) <
      Module.finrank (ArtinSchreierDefect.Hull p) (ArtinSchreierDefect.General.Extension p) := by
  let K := ArtinSchreierDefect.Hull p
  let L := ArtinSchreierDefect.General.Extension p
  have : Subsingleton (ValuativeRel.extensions K L) :=
    ⟨fun w₁ w₂ ↦ Subtype.ext
      ((ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₁.1, w₁.2⟩).trans
        (ArtinSchreierDefect.General.extension_eq_spectral p ⟨w₂.1, w₂.2⟩).symm)⟩
  let : Fintype (ValuativeRel.extensions K L) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,
    ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton,
    ArtinSchreierDefect.General.concrete_ramificationIdx p,
    ArtinSchreierDefect.General.concrete_inertiaDeg p,
    ArtinSchreierDefect.extension_degree p, one_mul]
  exact (Fact.out : p.Prime).one_lt

-- Equality in Ostrowski's sum for `ℚ_[p](√p) / ℚ_[p]`: `∑ᶠ w, e(w) * f(w) = [L : K] = 2`.
example (p : ℕ) [Fact p.Prime] :
    (∑ᶠ w : ValuativeRel.extensions (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p),
      ValuativeRel.extensionRamificationIdx w * ValuativeRel.extensionInertiaDeg w) =
      Module.finrank (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p) := by
  have : Subsingleton (ValuativeRel.extensions (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p)) :=
    ValuativeRel.IsHenselian.subsingleton_extensions
  let : Fintype (ValuativeRel.extensions (PadicSqrtP.Base p) (PadicSqrtP.RootExtension p)) :=
    Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,
    ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton]
  exact PadicSqrtP.stage3_ramificationIdx_mul_inertiaDeg_eq_finrank p

-- DVR equality (separable case): for any finite separable extension `L/K` over a DVR,
-- `∑ w, e(w) * f(w) = [L : K]`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [ValuativeRel K]
    [IsDiscreteValuationRing (ValuativeRel.valuation K).valuationSubring]
    [Fintype (ValuativeRel.extensions K L)] :
    ∑ w : ValuativeRel.extensions K L,
      ValuativeRel.extensionRamificationIdx w * ValuativeRel.extensionInertiaDeg w =
      Module.finrank K L :=
  ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank_of_isSeparable K L
