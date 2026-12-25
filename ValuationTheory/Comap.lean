/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Restriction of a valuative relation

Given a field embedding `f : E →+* L`, use `letI := ValuativeRel.comap f` to compare
elements of `E` by their images in `L`. For the structure map of an algebra, this
restriction makes `L` a valuative extension of `E`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §4.1.5,
  “Embeddings and extensions”, pp. 104–105.
-/

@[expose] public section

/-- Pull back the valuative relation along a ring homomorphism. -/
@[instance_reducible]
noncomputable def ValuativeRel.comap {E L : Type*} [Ring E] [Ring L] [ValuativeRel L]
    (f : E →+* L) : ValuativeRel E :=
  .ofValuation ((valuation L).comap f)

/-- Elements are compared in the pulled-back relation by comparing their images. -/
theorem ValuativeRel.comap_vle_iff {E L : Type*} [Ring E] [Ring L] [ValuativeRel L]
    (f : E →+* L) {x y : E} : (ValuativeRel.comap f).vle x y ↔ f x ≤ᵥ f y :=
  (valuation L).vle_iff_le.symm

/-- Pulling back along the identity does not change the relation. -/
@[simp]
theorem ValuativeRel.comap_id {L : Type*} [Ring L] [w : ValuativeRel L] :
    ValuativeRel.comap (RingHom.id L) = w := by
  ext x y
  exact ValuativeRel.comap_vle_iff _

/-- Pulling back twice is pulling back along the composite. -/
theorem ValuativeRel.comap_comap {E F L : Type*} [Ring E] [Ring F] [Ring L] [ValuativeRel L]
    (g : F →+* L) (f : E →+* F) :
    (letI := ValuativeRel.comap g; ValuativeRel.comap f) = ValuativeRel.comap (g.comp f) := by
  let := ValuativeRel.comap g
  ext x y
  exact (comap_vle_iff f).trans ((comap_vle_iff g).trans (comap_vle_iff (g.comp f)).symm)

/-- With the pulled-back relation on the base, the algebra map preserves and reflects
valuative comparisons. -/
theorem ValuativeExtension.of_comap (E L : Type*) [CommRing E] [Ring L] [Algebra E L]
    [ValuativeRel L] :
    letI := ValuativeRel.comap (algebraMap E L)
    ValuativeExtension E L := by
  let := ValuativeRel.comap (algebraMap E L)
  exact ⟨fun _ _ ↦ (ValuativeRel.valuation L).vle_iff_le⟩
