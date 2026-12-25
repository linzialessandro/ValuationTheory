/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import ValuationTheory.Conjugacy
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Examples of conjugacy and uniqueness of valuation extensions

Worked checks exercising `ValuationTheory.Conjugacy`:
* conjugacy of extensions to an algebraic closure (Kuhlmann, Corollary 6.54),
* uniqueness of extensions to a purely inseparable extension (Kuhlmann, Corollary 6.57),
* incomparability of extensions to an algebraic extension (Kuhlmann, Corollary 6.59).
-/

-- Kuhlmann, Corollary 6.54: any two extensions of a valuative relation to `AlgebraicClosure K`
-- are conjugate under `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K`.
example (K : Type*) [Field K] [ValuativeRel K]
    {w w' : ValuativeRel (AlgebraicClosure K)}
    (hw : w ∈ ValuativeRel.extensions K (AlgebraicClosure K))
    (hw' : w' ∈ ValuativeRel.extensions K (AlgebraicClosure K)) :
    ∃ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      @ValuativeRel.comap _ _ _ _ w (σ : AlgebraicClosure K →+* AlgebraicClosure K) = w' :=
  ValuativeRel.exists_comap_eq_of_mem_extensions hw hw'

-- The Galois action on `ValuativeRel.extensions K (AlgebraicClosure K)` is transitive.
open scoped Pointwise in
example (K : Type*) [Field K] [ValuativeRel K] :
    MulAction.IsPretransitive
      (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
      (ValuativeRel.extensions K (AlgebraicClosure K)) :=
  inferInstance

-- Kuhlmann, Corollary 6.57: a purely inseparable extension has a unique extended valuative
-- relation (combining `instNonemptyExtensions` and `instSubsingletonExtensions`).
example (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    [IsPurelyInseparable K L] :
    ∃! w : ValuativeRel L, w ∈ ValuativeRel.extensions K L := by
  obtain ⟨⟨w, hw⟩⟩ := (inferInstance : Nonempty (ValuativeRel.extensions K L))
  exact ⟨w, hw, fun w' hw' ↦ congrArg Subtype.val (Subsingleton.elim ⟨w', hw'⟩ ⟨w, hw⟩)⟩

-- Kuhlmann, Corollary 6.57 in valuation-subring form.
example {K L : Type*} [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    (A : ValuationSubring K) :
    ∃! B : ValuationSubring L, B ∈ A.lyingOver L := by
  obtain ⟨⟨B, hB⟩⟩ := (inferInstance : Nonempty (A.lyingOver L))
  exact ⟨B, hB, fun B' hB' ↦ congrArg Subtype.val (Subsingleton.elim ⟨B', hB'⟩ ⟨B, hB⟩)⟩

-- Kuhlmann, Corollary 6.59: distinct valuation subrings lying over `A` in an algebraic extension
-- are incomparable.
example {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {A : ValuationSubring K} {B B' : ValuationSubring L}
    (hB : B ∈ A.lyingOver L) (hB' : B' ∈ A.lyingOver L) (h : B ≤ B') : B = B' :=
  ValuationSubring.eq_of_le_of_mem_lyingOver hB hB' h
