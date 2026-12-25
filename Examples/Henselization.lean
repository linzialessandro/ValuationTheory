/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import ValuationTheory.Henselian.Immediate
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Examples of decomposition fields and henselizations

Worked checks exercising Stage 4D (`DecompositionField`, `DecompositionFieldProps`,
`Henselization`, `UniversalProperty`, `IsHenselization`, `Approximation`, `ImmediateFinite`,
and `Immediate`):
* a henselian field such as `ℚ_[p]` equals its own henselization (`henselization w = ⊥`,
  `IsHenselization ℚ_[p] ℚ_[p]`, and unique valued isomorphism
  `Henselization ℚ_[p] ≃ₐ[ℚ_[p]] ℚ_[p]`; Kuhlmann, Corollary 7.37),
* the universal property of the henselization (Kuhlmann, Theorem 7.39) applied to the `p`-adic
  valuation on `ℚ` mapping uniquely into `ℚ_[p]`,
* the canonical henselization `ValuativeRel.Henselization K` is an immediate, separable algebraic,
  henselian valuative extension (Kuhlmann, Theorem 7.42), unique up to unique valuation-preserving
  `K`-algebra isomorphism.
-/

-- Kuhlmann, Corollary 7.37: `ℚ_[p]` is henselian, so its henselization inside
-- `AlgebraicClosure ℚ_[p]` is `⊥`, `ℚ_[p]` is its own henselization, and `Henselization ℚ_[p]`
-- is uniquely valued-isomorphic to `ℚ_[p]`.
example (p : ℕ) [Fact p.Prime] (w : ValuativeRel.extensions ℚ_[p] (AlgebraicClosure ℚ_[p])) :
    ValuativeRel.henselization w = ⊥ :=
  (ValuativeRel.isHenselian_iff_henselization_eq_bot w).mp inferInstance

example (p : ℕ) [Fact p.Prime] : ValuativeRel.IsHenselization ℚ_[p] ℚ_[p] :=
  (ValuativeRel.isHenselization_self_iff_isHenselian ℚ_[p]).mpr inferInstance

noncomputable example (p : ℕ) [Fact p.Prime] :
    ValuativeRel.Henselization ℚ_[p] ≃ₐ[ℚ_[p]] ℚ_[p] :=
  have : ValuativeRel.IsHenselization ℚ_[p] ℚ_[p] :=
    (ValuativeRel.isHenselization_self_iff_isHenselian ℚ_[p]).mpr inferInstance
  ValuativeRel.IsHenselization.equiv

-- Kuhlmann, Theorem 7.39: universal property applied to `ℚ` (with the `p`-adic valuation pulled
-- back from `ℚ_[p]`) into the henselian extension `ℚ_[p]`.
example (p : ℕ) [Fact p.Prime] :
    letI : ValuativeRel ℚ := ValuativeRel.comap (algebraMap ℚ ℚ_[p])
    ∃! φ : ValuativeRel.Henselization ℚ →ₐ[ℚ] ℚ_[p],
      ValuativeRel.comap φ.toRingHom =
        (inferInstance : ValuativeRel (ValuativeRel.Henselization ℚ)) := by
  let : ValuativeRel ℚ := ValuativeRel.comap (algebraMap ℚ ℚ_[p])
  have : ValuativeExtension ℚ ℚ_[p] := ValuativeExtension.of_comap ℚ ℚ_[p]
  exact ValuativeRel.IsHenselization.existsUnique_algHom

-- Kuhlmann, Theorem 7.42: for any valued field `K`, its canonical henselization is immediate,
-- separable algebraic, and henselian.
example (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeExtension.IsImmediate K (ValuativeRel.Henselization K) ∧
      Algebra.IsSeparable K (ValuativeRel.Henselization K) ∧
      ValuativeRel.IsHenselian (ValuativeRel.Henselization K) :=
  ⟨ValuativeRel.Henselization.isImmediate K, inferInstance, inferInstance⟩

-- Uniqueness of henselizations up to unique valuation-preserving `K`-algebra equivalence.
example (K H₁ H₂ : Type*) [Field K] [Field H₁] [Field H₂] [Algebra K H₁] [Algebra K H₂]
    [ValuativeRel K] [w₁ : ValuativeRel H₁] [ValuativeRel H₂]
    [ValuativeRel.IsHenselization K H₁] [ValuativeRel.IsHenselization K H₂]
    (e : H₁ ≃ₐ[K] H₂) (he : ValuativeRel.comap e.toRingHom = w₁) :
    e = ValuativeRel.IsHenselization.equiv :=
  ValuativeRel.IsHenselization.algEquiv_eq_equiv e he
