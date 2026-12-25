/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.ValuationSubring
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Extending a valuation to a field extension

A valuation subring of `K` is maximal among local subrings of `K` ordered by
domination. This gives exact equality when pulling a dominating valuation subring
of `L` back to `K`. The corresponding valuative relation on `L` therefore extends
the given relation on `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 4, Corollary 4.11
  (extension of valuations).
-/

public section

open ValuativeRel

/-- Every valuation subring of the base is the pullback of a valuation subring upstairs. -/
theorem ValuationSubring.exists_comap_eq {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : ValuationSubring K) :
    ∃ B : ValuationSubring L, B.comap f = A := by
  have : IsLocalRing A.toSubring := A.isLocalRing
  let g := f.comp A.toSubring.subtype
  obtain ⟨B, hm, hlocal⟩ := IsLocalRing.exists_factor_valuationRing g
  refine ⟨B, ValuationSubring.toLocalSubring_injective ?_⟩
  symm
  apply A.isMax_toLocalSubring.eq_of_le
  have hincl : A.toSubring ≤ (B.comap f).toSubring := fun x hx ↦ hm ⟨x, hx⟩
  refine ⟨hincl, ⟨fun x hx ↦ ?_⟩⟩
  let lift : (B.comap f).toSubring →+* B.toSubring :=
    (f.comp (B.comap f).toSubring.subtype).codRestrict B.toSubring fun y ↦ y.property
  exact hlocal.map_nonunit x (hx.map lift)

/-- Every valuative relation on a field extends across any field extension. -/
theorem ValuativeExtension.exists_valuativeRel (K L : Type*) [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] :
    ∃ w : ValuativeRel L, letI := w; ValuativeExtension K L := by
  obtain ⟨B, hB⟩ := ValuationSubring.exists_comap_eq (algebraMap K L)
    (valuation K).valuationSubring
  refine ⟨.ofValuation B.valuation, ?_⟩
  let := ValuativeRel.ofValuation B.valuation
  rw [ValuativeExtension.iff_comap_valuationSubring_eq, valuationSubring_ofValuation]
  exact hB
