/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import ValuationTheory.PurelyInseparable
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-! # Examples of valuation subrings of purely inseparable extensions -/

open ValuativeRel

example (K E : Type*) [Field K] [Field E] [Algebra K E] [ValuativeRel K]
    (w : ValuativeRel.extensions K (perfectClosure K E)) :
    (valuationSubringEquiv _ w.val).toSubring =
      (Subalgebra.perfectClosure (valuation K).valuationSubring (perfectClosure K E)
        (ringExpChar (perfectClosure K E))).toSubring :=
  ValuationSubring.toSubring_eq_perfectClosure_of_mem_lyingOver
    (extensionsEquivLyingOver K _ w).property

example (K L : Type*) [Field K] [Field L] [Algebra K L] [IsPurelyInseparable K L]
    [ValuativeRel K] : Subsingleton (ValuativeRel.extensions K L) :=
  inferInstance

example (K : Type*) [Field K] (A : ValuationSubring K) :
    A.toSubring = (Subalgebra.perfectClosure A K (ringExpChar K)).toSubring :=
  ValuationSubring.toSubring_eq_perfectClosure_of_mem_lyingOver (K := K) (L := K)
    (A := A) (B := A) (by
      rw [ValuationSubring.mem_lyingOver]
      ext x
      change algebraMap K K x ∈ A ↔ x ∈ A
      simp)
