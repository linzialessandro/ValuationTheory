/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Reference.Defs
public import ValuationTheory.Defect.Basic
public import ValuationTheory.Henselian.Defs
public import ValuationTheory.Henselian.HenselianPart
public import ValuationTheory.Henselian.Henselization
public import ValuationTheory.Tame.Example14_54Base
public import ValuationTheory.Tame.Maximal
public import ValuationTheory.Tame.Unramified
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.ValuativeRel

/-!
# Sanity lemmas for library definitions used by flagship statements

These lemmas show that the notions appearing in the challenge are not
degenerate: identity invariants are `1`, `ℚ_[p]` is henselian, a henselian
valuation is its own henselian part, a henselian field has trivial
henselization, Laurent series are maximal, and `K^i` is tame.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1, §7.8, §9.14,
  §13.1, Theorem 13.3, Example 14.54.
-/

public section

/-- Index: Lemma 6.13. The identity extension has `e = 1`. -/
theorem sanity_ramificationIdx_self (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeExtension.ramificationIdx K K = 1 :=
  ValuativeExtension.ramificationIdx_self K

/-- Index: Lemma 6.13. The identity extension has `f = 1`. -/
theorem sanity_inertiaDeg_self (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeExtension.inertiaDeg K K = 1 :=
  ValuativeExtension.inertiaDeg_self K

/-- Index: §6.1. The identity extension is immediate. -/
theorem sanity_isImmediate_self (K : Type*) [Field K] [ValuativeRel K] :
    ValuativeExtension.IsImmediate K K :=
  (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    (K := K) (L := K)).mpr ⟨sanity_ramificationIdx_self K, sanity_inertiaDeg_self K⟩

/-- Index: Theorem 9.1. A `p-adic` local field is henselian. -/
theorem sanity_isHenselian_padic (p : ℕ) [Fact p.Prime] :
    ValuativeRel.IsHenselian ℚ_[p] :=
  inferInstance

/-- Index: Theorem 13.2. The base field is a tame extension of itself. -/
theorem sanity_isTame_bot {K : Type*} [Field K] [ValuativeRel K]
    [ValuativeRel.IsHenselian K] :
    ValuativeRel.IsTame K (⊥ : IntermediateField K (AlgebraicClosure K)) :=
  (ValuativeRel.isTame_iff_le_absoluteRamificationField _).mpr bot_le

/-- Index: Theorem 13.3. The absolute inertia field `K^i` is tame. -/
theorem sanity_isTame_absoluteInertiaField {K : Type*} [Field K] [ValuativeRel K]
    [ValuativeRel.IsHenselian K] :
    ValuativeRel.IsTame K (ValuativeRel.absoluteInertiaField K) :=
  ValuativeRel.isTame_absoluteInertiaField

/-- Index: Theorem 13.2. The absolute ramification field `K^r` is tame. -/
theorem sanity_isTame_absoluteRamificationField {K : Type*} [Field K]
    [ValuativeRel K] [ValuativeRel.IsHenselian K] :
    ValuativeRel.IsTame K (ValuativeRel.absoluteRamificationField K) :=
  ValuativeRel.isTame_absoluteRamificationField

/-- Index: equation (11.1). The defect of the base field is `1`. -/
theorem sanity_defect_bot {K : Type*} [Field K] [ValuativeRel K]
    (v : ValuativeRel.extensions K
      (⊥ : IntermediateField K (AlgebraicClosure K))) :
    ValuativeRel.defect (⊥ : IntermediateField K (AlgebraicClosure K)) v = 1 :=
  ValuativeRel.defect_bot v

/-- Index: §9.14. The henselian part of a henselian valuation is that valuation. -/
theorem sanity_henselianPart_of_isHenselian {K : Type*} [Field K]
    [v : ValuativeRel K] [ValuativeRel.IsHenselian K] :
    ValuativeRel.henselianPart v = v := by
  refine ValuativeRel.isCoarsening_antisymm ?_
    (ValuativeRel.isCoarsening_henselianPart v)
  exact ValuativeRel.henselianPart_isCoarsening_of_isHenselian v v
    (ValuativeRel.isCoarsening_refl v) inferInstance

/-- Index: Corollary 7.37. A henselian field has trivial henselization. -/
theorem sanity_henselization_eq_bot_of_isHenselian {K : Type*} [Field K]
    [ValuativeRel K] [ValuativeRel.IsHenselian K] :
    ValuativeRel.henselization (ValuativeRel.defaultExtension K) = ⊥ :=
  (ValuativeRel.isHenselian_iff_henselization_eq_bot
    (ValuativeRel.defaultExtension K)).mp inferInstance

/-- Index: Corollary 7.37. A henselian field has henselization of degree `1`. -/
theorem sanity_henselization_finrank_of_isHenselian {K : Type*} [Field K]
    [ValuativeRel K] [ValuativeRel.IsHenselian K] :
    Module.finrank K (ValuativeRel.Henselization K) = 1 := by
  have hbot := sanity_henselization_eq_bot_of_isHenselian (K := K)
  change Module.finrank K
    (ValuativeRel.henselization (ValuativeRel.defaultExtension K)) = 1
  rw [hbot, IntermediateField.finrank_bot]

/-- Index: Example 14.54. For any field `k`, `k((t))` is maximal. -/
theorem sanity_isMaximalField_laurentSeries (k : Type*) [Field k] :
    letI := ValuativeRel.laurentSeriesValuativeRel k
    ValuativeRel.IsMaximalField (LaurentSeries k) :=
  ValuativeRel.isMaximalField_laurentSeries k
