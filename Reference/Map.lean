/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Lean.Elab.Command
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Reference.Solution
public import ValuationTheory
public import ValuationTheory.Henselian.IsHenselization
public import ValuationTheory.Henselian.UniqueExtension
public import ValuationTheory.Ostrowski.Sum
public import ValuationTheory.Defect.Basic
public import ValuationTheory.Tame.Maximal
public import ValuationTheory.Tame.Theorem14_47
public import ValuationTheory.Tame.Theorem14_49

/-!
# Map challenge statements to library declarations

Each pair is checked for definitional equality of types (and of bodies, for
definitions). This is the fallback when comparator cannot run, and a
cross-check when it can.
-/

set_option linter.hashCommand false

open Lean Elab Command Meta

/-- Check that two constants have definitionally equal types. -/
elab "#check_type_defeq " a:ident b:ident : command => do
  let env ← getEnv
  let some ca := env.find? a.getId | throwError "missing {a.getId}"
  let some cb := env.find? b.getId | throwError "missing {b.getId}"
  let ok ← liftTermElabM <| isDefEq ca.type cb.type
  unless ok do
    throwError "type mismatch: {a.getId} vs {b.getId}"

/-- Check that two definitions have definitionally equal values. -/
elab "#check_value_defeq " a:ident b:ident : command => do
  let env ← getEnv
  let some ca := env.find? a.getId | throwError "missing {a.getId}"
  let some cb := env.find? b.getId | throwError "missing {b.getId}"
  let va ← match ca.value? with
    | some v => pure v
    | none => throwError "no value for {a.getId}"
  let vb ← match cb.value? with
    | some v => pure v
    | none => throwError "no value for {b.getId}"
  let ok ← liftTermElabM <| isDefEq va vb
  unless ok do
    throwError "value mismatch: {a.getId} vs {b.getId}"

/-- Unfolded inertia degrees agree. -/
theorem map_inertiaDeg_eq {K L : Type*} [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] :
    Reference.inertiaDeg K L = ValuativeExtension.inertiaDeg K L :=
  rfl

/-- Unfolded ramification indices agree. -/
theorem map_ramificationIdx_eq {K L : Type*} [Field K] [Field L] [ValuativeRel K]
    [ValuativeRel L] [Algebra K L] [ValuativeExtension K L] :
    Reference.ramificationIdx K L = ValuativeExtension.ramificationIdx K L :=
  rfl
#check_type_defeq Challenge.ramificationIdx_self ValuativeExtension.ramificationIdx_self
#check_type_defeq Challenge.inertiaDeg_self ValuativeExtension.inertiaDeg_self
/-- Index: Lemma 6.12. The restated independence theorem matches the library. -/
theorem map_valuation_independence {K L : Type*} [Field K] [Field L]
    [ValuativeRel K] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
    {I J : Type*} [Finite I] [Finite J]
    (z : I → L) (u : J → L) (hz_nz : ∀ i, z i ≠ 0)
    (hz_dist : ∀ i i', i ≠ i' → ∀ c d : K, c ≠ 0 → d ≠ 0 →
      ValuativeRel.valuation L (algebraMap K L c * z i) ≠
        ValuativeRel.valuation L (algebraMap K L d * z i'))
    (hu : ∀ j, ValuativeRel.valuation L (u j) = 1)
    (hindep : LinearIndependent
      (IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation K)))
      (fun j ↦ ValuativeExtension.residueOfValOne (hu j))) :
    LinearIndependent K (fun p : I × J ↦ z p.1 * u p.2) :=
  ValuativeExtension.valuation_independence z u hz_nz hz_dist hu hindep

/-- The two residue maps of valuation-one elements agree. -/
theorem map_residueOfValOne {L : Type*} [Field L] [ValuativeRel L] {u : L}
    (hu : ValuativeRel.valuation L u = 1) :
    Reference.residueOfValOne hu = ValuativeExtension.residueOfValOne hu :=
  rfl
#check_type_defeq Challenge.ramificationIdx_mul_inertiaDeg_le_finrank
  ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank
#check_type_defeq Challenge.fundamental_inequality
  ValuativeExtension.fundamental_inequality
/-- Restated henselianity agrees with the library class. -/
theorem map_isHenselian_iff (K : Type*) [Field K] [ValuativeRel K] :
    Reference.IsHenselian K ↔ ValuativeRel.IsHenselian K :=
  ⟨fun h ↦ ⟨h.henselianLocalRing⟩, fun h ↦ ⟨h.henselianLocalRing⟩⟩

#check_value_defeq Challenge.defect ValuativeRel.defect
#check_value_defeq Challenge.IsTame ValuativeRel.IsTame
/-- Index: Theorem 7.49. The restated Ostrowski sum matches the library. -/
theorem map_ostrowski_sum (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [FiniteDimensional K L]
    [Fintype (ValuativeRel.extensions K L)] :
    ∑ w : ValuativeRel.extensions K L,
        ValuativeRel.extensionRamificationIdx w *
          ValuativeRel.extensionInertiaDeg w ≤
      Module.finrank K L :=
  ValuativeRel.sum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank
    K L

/-- Index: Corollary 7.50. The restated normal form matches the library. -/
theorem map_ostrowski_normal (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel L] [ValuativeExtension K L] :
    ValuativeExtension.ramificationIdx K L *
        ValuativeExtension.inertiaDeg K L *
        Nat.card (ValuativeRel.extensions K L) ≤
      Module.finrank K L :=
  ValuativeRel.ramificationIdx_mul_inertiaDeg_mul_natCard_le_finrank
    (K := K) (L := L)
#check_type_defeq Challenge.defect_eq_finrank_div_of_isHenselian
  ValuativeRel.defect_eq_finrank_div_of_isHenselian
#check_type_defeq Challenge.isTame_iff_le_absoluteRamificationField
  ValuativeRel.isTame_iff_le_absoluteRamificationField
#check_type_defeq Challenge.theorem14_47 ValuativeRel.theorem14_47
#check_type_defeq Challenge.theorem14_49 ValuativeRel.theorem14_49
