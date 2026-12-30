/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Helpers
public import ValuationTheory.Tame.ValuationBasis

/-!
# Finite approximation of composita

A `K`-basis of a finite field `F` spans the compositum `E ⊔ F` over `E`.
Consequently a finite set of elements of `E ⊔ F` already lies in `E₀ ⊔ F`
for some finite `E₀ ≤ E`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- A `K`-basis of a finite field `F` spans the compositum `E ⊔ F` over `E`.
(Kuhlmann, Lemma 14.1) -/
theorem exists_sum_basis_of_mem_sup
    (E F : IntermediateField K K̃) [FiniteDimensional K F]
    {x : K̃} (hx : x ∈ (E ⊔ F : IntermediateField K K̃)) :
    ∃ c : Fin (Module.finrank K F) → E,
      x = ∑ i, (c i : K̃) * ((Module.finBasis K F i : F) : K̃) := by
  let b := Module.finBasis K F
  have hspan : (E ⊔ F).toSubalgebra = E.toSubalgebra ⊔ F.toSubalgebra :=
    IntermediateField.sup_toSubalgebra_of_right E F
  have hx_mem : x ∈ E.toSubalgebra ⊔ F.toSubalgebra := hspan ▸ hx
  let S : Submodule E K̃ := Submodule.span E (Set.range (F.val ∘ b))
  have hF_le : ∀ y ∈ F, y ∈ S := fun y hy ↦ by
    have hrepr := b.sum_repr ⟨y, hy⟩
    have hval : y = ∑ i, (b.repr ⟨y, hy⟩ i) • (b i : K̃) := by
      simpa [Algebra.smul_def] using congrArg Subtype.val hrepr.symm
    rw [hval]
    refine S.sum_mem fun i _ ↦ ?_
    have hsmul : (b.repr ⟨y, hy⟩ i) • (b i : K̃) =
        (algebraMap K E (b.repr ⟨y, hy⟩ i)) • (b i : K̃) := by
      simp [Algebra.smul_def]
    rw [hsmul]
    exact S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hmul : ∀ y ∈ S, ∀ z ∈ S, y * z ∈ S := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩ z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨j, rfl⟩
        exact hF_le _ (F.mul_mem (b i).2 (b j).2)
      · simp
      · intro u v _ _ hu hv
        rw [mul_add]
        exact S.add_mem hu hv
      · intro r u _ hu
        rw [mul_smul_comm]
        exact S.smul_mem r hu
    · intro z _
      simp
    · intro u v _ _ hu hv z hz
      rw [add_mul]
      exact S.add_mem (hu z hz) (hv z hz)
    · intro r u _ hu z hz
      rw [smul_mul_assoc]
      exact S.smul_mem r (hu z hz)
  have h1 : (1 : K̃) ∈ S := hF_le 1 F.one_mem
  have hE_le : ∀ y ∈ E, y ∈ S := fun y hy ↦ by
    have : y = (⟨y, hy⟩ : E) • (1 : K̃) := by simp [Algebra.smul_def]
    rw [this]
    exact S.smul_mem ⟨y, hy⟩ h1
  let SA : Subalgebra K K̃ :=
    { carrier := S
      mul_mem' := fun ha hb ↦ hmul _ ha _ hb
      one_mem' := h1
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun r ↦ hE_le _ (E.algebraMap_mem r) }
  have hle_SA : E.toSubalgebra ⊔ F.toSubalgebra ≤ SA :=
    sup_le (fun y hy ↦ hE_le y hy) (fun y hy ↦ hF_le y hy)
  have hxS : x ∈ S := hle_SA hx_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hxS
  obtain ⟨c, hc⟩ := hxS
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (c i : K̃) * ((b i : F) : K̃) = (c i : K̃) * ((b i : F) : K̃)
  rfl

/-- A finite set of elements of `E ⊔ F` already lies in `E₀ ⊔ F` for a finite
intermediate field `E₀ ≤ E`. (Kuhlmann, Lemma 14.1) -/
theorem exists_finiteDimensional_le_sup_of_finset
    (E F : IntermediateField K K̃) [FiniteDimensional K F]
    (s : Finset (E ⊔ F : IntermediateField K K̃)) :
    ∃ E0 : IntermediateField K K̃,
      FiniteDimensional K E0 ∧ E0 ≤ E ∧
        ∀ x ∈ s, (x : K̃) ∈ (E0 ⊔ F : IntermediateField K K̃) := by
  classical
  let b := Module.finBasis K F
  choose c hc using fun x : s ↦
    exists_sum_basis_of_mem_sup E F (x.1.2)
  let coeffs : Finset E :=
    Finset.univ.biUnion fun x : s ↦ Finset.univ.image (c x)
  let E0 : IntermediateField K K̃ :=
    IntermediateField.adjoin K ((coeffs.image Subtype.val : Finset K̃) : Set K̃)
  have hE0E : E0 ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact z.2
  have hfin : FiniteDimensional K E0 :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) y).isIntegral
  refine ⟨E0, hfin, hE0E, ?_⟩
  intro x hx
  have hxsum := hc ⟨x, hx⟩
  rw [hxsum]
  refine sum_mem fun i _ ↦ mul_mem ?_ ((le_sup_right : F ≤ E0 ⊔ F) (b i).2)
  refine (le_sup_left : E0 ≤ E0 ⊔ F) ?_
  refine IntermediateField.subset_adjoin K _ ?_
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
  refine ⟨c ⟨x, hx⟩ i, ?_, rfl⟩
  exact Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

end ValuativeRel
