/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.IsImmediateTrans
public import Mathlib.Logic.Equiv.Set

/-!
# Extending embeddings into the power-set ambient

Immediate extensions are strictly smaller than the power-set ambient, so
an embedding of a smaller immediate extension can be prolonged.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open Cardinal Function

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma card_lt_maxAmbient_of_le_gravett {α : Type u}
    (h : Cardinal.mk α ≤ Cardinal.mk (GravettAmbient K)) :
    Cardinal.mk α < Cardinal.mk (MaxAmbient K) :=
  h.trans_lt gravett_lt_maxAmbient

/-- Helper for Kuhlmann Theorem 8.22. -/
lemma card_compl_eq_of_mk_eq {α : Type u} {s t : Set α}
    (hst : Cardinal.mk s = Cardinal.mk t)
    (hs : Cardinal.mk s < Cardinal.mk α) :
    Cardinal.mk ((sᶜ : Set α)) = Cardinal.mk ((tᶜ : Set α)) := by
  have ht : Cardinal.mk t < Cardinal.mk α := hst ▸ hs
  by_cases hinf : Infinite α
  · exact mk_compl_eq_mk_compl_infinite hs ht
  · have : Finite α := not_infinite_iff_finite.mp hinf
    exact mk_compl_eq_mk_compl_finite_same hst

/-- An injection of a small type into the power-set ambient can be
chosen to extend a given injection of a subtype. (Kuhlmann, Theorem 8.22) -/
theorem exists_embedding_extend_maxAmbient {M L : Type u}
    (hL : Cardinal.mk L ≤ Cardinal.mk (GravettAmbient K))
    (ι : M ↪ MaxAmbient K) (f : M ↪ L) :
    ∃ j : L ↪ MaxAmbient K, ∀ x : M, j (f x) = ι x := by
  have hLΩ : Cardinal.mk L < Cardinal.mk (MaxAmbient K) :=
    card_lt_maxAmbient_of_le_gravett hL
  have hMΩ : Cardinal.mk M < Cardinal.mk (MaxAmbient K) :=
    (Cardinal.mk_le_of_injective f.injective).trans_lt hLΩ
  obtain ⟨j0⟩ := (Cardinal.le_def L (MaxAmbient K)).mp hLΩ.le
  let S : Set (MaxAmbient K) := Set.range ι
  let T : Set (MaxAmbient K) := Set.range (j0 ∘ f)
  have hST : Cardinal.mk S = Cardinal.mk T := by
    refine Cardinal.mk_congr ?_
    exact (Equiv.ofInjective ι ι.injective).symm.trans
      (Equiv.ofInjective (j0 ∘ f) (j0.injective.comp f.injective))
  have hSlt : Cardinal.mk S < Cardinal.mk (MaxAmbient K) := by
    rwa [Cardinal.mk_range_eq ι ι.injective]
  have hcompl := card_compl_eq_of_mk_eq hST hSlt
  obtain ⟨ecompl⟩ := Cardinal.eq.mp hcompl
  let eS : M ≃ S := Equiv.ofInjective ι ι.injective
  let eT : M ≃ T := Equiv.ofInjective (j0 ∘ f)
    (j0.injective.comp f.injective)
  classical
  let σ : MaxAmbient K ≃ MaxAmbient K :=
    (Equiv.Set.sumCompl T).symm.trans
      ((Equiv.sumCongr (eT.symm.trans eS) ecompl.symm).trans
        (Equiv.Set.sumCompl S))
  refine ⟨⟨σ ∘ j0, σ.injective.comp j0.injective⟩, fun x ↦ ?_⟩
  have hxT : j0 (f x) ∈ T := ⟨x, rfl⟩
  have hsymm : (Equiv.Set.sumCompl T).symm (j0 (f x)) =
      Sum.inl ⟨j0 (f x), hxT⟩ := by
    apply (Equiv.Set.sumCompl T).injective
    rw [Equiv.apply_symm_apply, Equiv.Set.sumCompl_apply_inl]
  have heT : eT.symm ⟨j0 (f x), hxT⟩ = x := by
    apply eT.injective
    rw [Equiv.apply_symm_apply]
    exact (Equiv.ofInjective_apply (⇑j0 ∘ ⇑f)
      (j0.injective.comp f.injective) x).symm
  change σ (j0 (f x)) = ι x
  simp [σ, hsymm, heT, Equiv.Set.sumCompl_apply_inl]
  rfl

end ValuativeRel
