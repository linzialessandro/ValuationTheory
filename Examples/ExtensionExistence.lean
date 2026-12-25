/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import ValuationTheory.ExtensionExistence
import ValuationTheory.ExtensionDictionary
import Examples.Bridge.Completeness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Examples of extending a valuation -/

example (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] : ∃ w : ValuativeRel L, letI := w; ValuativeExtension K L :=
  ValuativeExtension.exists_valuativeRel K L

example (K : Type*) [Field K] [ValuativeRel K] :
    ∃ w : ValuativeRel (AlgebraicClosure K), letI := w; ValuativeExtension K (AlgebraicClosure K) :=
  ValuativeExtension.exists_valuativeRel K (AlgebraicClosure K)

example {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) :
    ∃ w : ValuativeRel L, ∀ x y : K,
      w.vle (algebraMap K L x) (algebraMap K L y) ↔ v x ≤ v y := by
  let := ValuativeRel.ofValuation v
  obtain ⟨w, hw⟩ := ValuativeExtension.exists_valuativeRel K L
  exact ⟨w, hw.vle_iff_vle⟩

-- The Stage 1 bridge type of extensions is definitionally the subtype `ValuativeRel.extensions`.
example (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K] :
    ArtinSchreierBridge.Extensions K L = (ValuativeRel.extensions K L : Type _) :=
  rfl
