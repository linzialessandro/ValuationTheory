/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import ValuationTheory.Henselian.UniqueExtension
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Examples of henselian valued fields and unique valuation extensions

Worked checks exercising `ValuationTheory.Henselian.Decomposition` and
`ValuationTheory.Henselian.UniqueExtension`:
* decomposition-group criterion for normal extensions (Kuhlmann, Theorem 6.52 and §7.1, (7.1)),
* `AlgebraicClosure K` (and any separably closed valued field) has unique extensions and is
  henselian (Kuhlmann, Lemma 7.33 and Theorem 9.1),
* `ℚ_[p]` has a unique extension of its `p`-adic valuation to every algebraic extension, and every
  algebraic extension of `ℚ_[p]` is henselian.
-/

-- Decomposition-group criterion for a purely inseparable normal extension: every K-automorphism
-- lies in the decomposition subgroup (equivalently preserves the valuative relation).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [Normal K L] [IsPurelyInseparable K L]
    [ValuativeRel K] [w : ValuativeRel L] [ValuativeExtension K L] :
    (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup K = ⊤ ∧
      ∀ σ : L ≃ₐ[K] L, ValuativeRel.comap (σ : L →+* L) = w :=
  ⟨(ValuativeRel.subsingleton_extensions_iff_decompositionSubgroup_eq_top).mp inferInstance,
    (ValuativeRel.subsingleton_extensions_iff_forall_comap_eq).mp inferInstance⟩

-- Kuhlmann, Lemma 7.33: an algebraically closed valued field (in particular `AlgebraicClosure K`
-- equipped with any valuative relation) has unique extensions to every algebraic extension and is
-- henselian.
example (K : Type*) [Field K] [ValuativeRel (AlgebraicClosure K)] :
    ValuativeRel.HasUniqueExtensions (AlgebraicClosure K) ∧
      ValuativeRel.IsHenselian (AlgebraicClosure K) :=
  ⟨ValuativeRel.HasUniqueExtensions.of_isSepClosed _,
    ValuativeRel.IsHenselian.of_isSepClosed _⟩

-- Kuhlmann, Theorem 9.1: `ℚ_[p]` is henselian (as a nonarchimedean local field), hence admits a
-- unique extension of its `p`-adic valuative relation to every algebraic extension (in any
-- universe), and every algebraic extension of `ℚ_[p]` is again henselian.
example (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L] :
    Subsingleton (ValuativeRel.extensions ℚ_[p] L) :=
  ValuativeRel.IsHenselian.subsingleton_extensions

example (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [Algebra ℚ_[p] L]
    [Algebra.IsAlgebraic ℚ_[p] L] [ValuativeRel L] [ValuativeExtension ℚ_[p] L] :
    ValuativeRel.IsHenselian L :=
  ValuativeRel.IsHenselian.of_algebraic (K := ℚ_[p])
