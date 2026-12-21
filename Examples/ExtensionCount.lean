/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import FundamentalInequality.Henselian.ExtensionCount

/-! # Counting valuation extensions in small and prime degrees -/

open ValuativeRel

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [ValuativeRel K]

-- Quadratic extensions are automatically normal.
example [Algebra.IsQuadraticExtension K L] :
    Nat.card (extensions K L) = 1 ∨ Nat.card (extensions K L) = 2 := by
  have h := Algebra.IsQuadraticExtension.finrank_eq_two K L
  simpa only [h] using natCard_extensions_eq_one_or_eq_finrank_of_prime K L
    (by rw [h]; exact Nat.prime_two)

variable [FiniteDimensional K L] [Normal K L]

-- Exactly two extensions are impossible in a normal cubic extension.
example (h : Module.finrank K L = 3) :
    Nat.card (extensions K L) = 1 ∨ Nat.card (extensions K L) = 3 := by
  simpa only [h] using natCard_extensions_eq_one_or_eq_finrank_of_prime K L
    (by rw [h]; exact Nat.prime_three)

-- Nonuniqueness forces the maximum number of extensions in prime degree.
example (hp : (Module.finrank K L).Prime) (hne : ¬ Subsingleton (extensions K L)) :
    Nat.card (extensions K L) = Module.finrank K L :=
  (natCard_extensions_eq_one_or_eq_finrank_of_prime K L hp).resolve_left
    fun h ↦ hne (Nat.card_eq_one_iff_unique.mp h).1
