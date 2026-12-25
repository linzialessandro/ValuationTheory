/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.NumberTheory.LocalField.Basic

/-!
# Henselian valued fields

We use the simple-root form of Hensel's lemma on the valuation ring. Kuhlmann defines
henselianity by unique extension of the valuation to every algebraic extension. The
equivalence of the two formulations is the subject of Theorem 9.1.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8, Henselian fields,
  and Theorem 9.1(3), equivalent forms of Hensel's lemma.
-/

public section

/-- A local ring henselian at its maximal ideal is a henselian local ring. -/
theorem HenselianLocalRing.of_henselianRing (R : Type*) [CommRing R] [IsLocalRing R]
    [HenselianRing R (IsLocalRing.maximalIdeal R)] : HenselianLocalRing R where
  is_henselian f hf a ha hu :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R) f hf a ha
      (hu.map (Ideal.Quotient.mk _))

namespace ValuativeRel

/-- A valued field is henselian if simple roots lift in its valuation ring.
Equivalently, in Kuhlmann's terminology (§7.8), the valuation has a unique extension
to every algebraic extension (Theorem 9.1). -/
class IsHenselian (K : Type*) [Field K] [ValuativeRel K] : Prop where
  /-- The valuation ring is a henselian local ring. -/
  henselianLocalRing : HenselianLocalRing 𝒪[K]

attribute [instance] IsHenselian.henselianLocalRing

/-- Nonarchimedean local fields are henselian by adic completeness of their valuation rings. -/
instance (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] : IsHenselian K := by
  let := IsTopologicalAddGroup.rightUniformSpace K
  have := isUniformAddGroup_of_addCommGroup (G := K)
  exact ⟨HenselianLocalRing.of_henselianRing _⟩

end ValuativeRel
