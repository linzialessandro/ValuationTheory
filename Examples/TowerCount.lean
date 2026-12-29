/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

import ValuationTheory.Defect.TowerCount

/-! # Maximal splitting along a finite tower -/

open ValuativeRel

variable (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [Algebra E L]
  [Algebra K L] [IsScalarTower K E L] [ValuativeRel K] [FiniteDimensional K L]

-- Maximal splitting descends to the intermediate field.
example (h : Nat.card (extensions K L) = Module.finrank K L) :
    Nat.card (extensions K E) = Module.finrank K E :=
  ((natCard_extensions_eq_finrank_tower_iff K E L).mp h).1

-- Any chosen extension to the intermediate field splits maximally upstairs.
example [w : ValuativeRel E] [hw : ValuativeExtension K E]
    (h : Nat.card (extensions K L) = Module.finrank K L) :
    Nat.card (extensions E L) = Module.finrank E L :=
  ((natCard_extensions_eq_finrank_tower_iff K E L).mp h).2 ⟨w, hw⟩

-- Conversely, combine maximal splitting at both steps.
example (h : Nat.card (extensions K E) = Module.finrank K E)
    (htop : ∀ w : extensions K E, letI := w.1; Nat.card (extensions E L) = Module.finrank E L) :
    Nat.card (extensions K L) = Module.finrank K L :=
  (natCard_extensions_eq_finrank_tower_iff K E L).mpr ⟨h, htop⟩
