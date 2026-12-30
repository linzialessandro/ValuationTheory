/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Reference.Defs
public import ValuationTheory.Defect.Basic
public import ValuationTheory.Henselian.Defs
public import ValuationTheory.Tame.Maximal
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.ValuativeRel

/-!
# Sanity lemmas for library definitions used by flagship statements

These lemmas show that the notions appearing in the challenge are not
degenerate: identity invariants are `1`, `ℚ_[p]` is henselian, and the
trivial tame extension is the base field.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.1, §7.8, §13.1.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeRel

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
theorem sanity_isTame_bot {K : Type*} [Field K] [ValuativeRel K] [IsHenselian K] :
    IsTame K (⊥ : IntermediateField K (AlgebraicClosure K)) :=
  (isTame_iff_le_absoluteRamificationField _).mpr bot_le

/-- Index: equation (11.1). The defect of the base field is `1`. -/
theorem sanity_defect_bot {K : Type*} [Field K] [ValuativeRel K]
    (v : extensions K (⊥ : IntermediateField K (AlgebraicClosure K))) :
    defect (⊥ : IntermediateField K (AlgebraicClosure K)) v = 1 :=
  defect_bot v
