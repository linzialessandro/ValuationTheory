/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

import ValuationTheory.Comap
import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Examples of restricting a valuative relation

Pulling back an ambient valuative relation to an intermediate field via `ValuativeRel.comap`.
-/

open scoped ValuativeRel in
-- Use the ambient valuation to compare two elements of an intermediate field.
example {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel L]
    (E : IntermediateField K L) (x y : E) :
    letI := ValuativeRel.comap (algebraMap E L)
    (x : L) ≤ᵥ (y : L) ↔ x ≤ᵥ y := by
  let := ValuativeRel.comap (algebraMap E L)
  have := ValuativeExtension.of_comap E L
  exact ValuativeExtension.vle_iff_vle x y (B := L)
