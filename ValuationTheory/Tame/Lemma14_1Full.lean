/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.DefectlessInfiniteTrans
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Degrees of finite composita

Enlarging the base of a compositum `E ⊔ F` with `F / K` finite can only
decrease the degree, and a finite approximation that already realises the
degree of `E ⊔ F / E` remains exact after any further enlargement. These are
the degree comparisons used for infinite-tower transitivity in Kuhlmann,
Lemma 14.1.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- Enlarging the base can only decrease the degree of a finite compositum.
(Kuhlmann, Lemma 14.1) -/
theorem finrank_extendScalars_sup_le {E0 E1 F : IntermediateField K K̃}
    (h01 : E0 ≤ E1) [FiniteDimensional K F]
    [FiniteDimensional E0 (IntermediateField.extendScalars
      (le_sup_left : E0 ≤ E0 ⊔ F))]
    [FiniteDimensional E1 (IntermediateField.extendScalars
      (le_sup_left : E1 ≤ E1 ⊔ F))] :
    Module.finrank E1
        (IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)) ≤
      Module.finrank E0
        (IntermediateField.extendScalars (le_sup_left : E0 ≤ E0 ⊔ F)) := by
  classical
  let N0 := IntermediateField.extendScalars (le_sup_left : E0 ≤ E0 ⊔ F)
  let N1 := IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
  let b := Module.finBasis E0 N0
  have hbN1 : ∀ i, ((b i : N0) : K̃) ∈ (E1 ⊔ F : IntermediateField K K̃) :=
    fun i ↦ (sup_le_sup_right h01 F) (b i).2
  let b1 : Fin (Module.finrank E0 N0) → N1 := fun i ↦ ⟨(b i : K̃), hbN1 i⟩
  have hspan : Submodule.span E1 (Set.range b1) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨cF, hcF⟩ := exists_sum_basis_of_mem_sup E1 F x.2
    have hx : x = ∑ j, cF j •
        (⟨((Module.finBasis K F j : F) : K̃),
          (le_sup_right : F ≤ E1 ⊔ F) (Module.finBasis K F j).2⟩ : N1) := by
      apply Subtype.ext
      simpa [Algebra.smul_def] using hcF
    have hFj : ∀ j,
        (⟨((Module.finBasis K F j : F) : K̃),
          (le_sup_right : F ≤ E1 ⊔ F) (Module.finBasis K F j).2⟩ : N1) ∈
            Submodule.span E1 (Set.range b1) := by
      intro j
      have hmem : (⟨((Module.finBasis K F j : F) : K̃),
          (le_sup_right : F ≤ E0 ⊔ F) (Module.finBasis K F j).2⟩ : N0) ∈
            Submodule.span E0 (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E0).mp hmem
      have heq :
          (⟨((Module.finBasis K F j : F) : K̃),
            (le_sup_right : F ≤ E1 ⊔ F) (Module.finBasis K F j).2⟩ : N1) =
            ∑ i, (⟨(d i : K̃), h01 (d i).2⟩ : E1) • b1 i := by
        apply Subtype.ext
        have := congrArg (fun z : N0 ↦ (z : K̃)) hd.symm
        simpa [Algebra.smul_def, b1] using this
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hFj j)
  simpa using finrank_le_of_span_eq_top hspan

/-- A finite approximation that already realises the compositum degree remains
exact after any further enlargement of the base. (Kuhlmann, Lemma 14.1) -/
theorem finrank_extendScalars_sup_eq_of_le {E0 E1 E F : IntermediateField K K̃}
    (h0 : E0 ≤ E1) (h1 : E1 ≤ E) [FiniteDimensional K F]
    [FiniteDimensional E0 (IntermediateField.extendScalars
      (le_sup_left : E0 ≤ E0 ⊔ F))]
    [FiniteDimensional E1 (IntermediateField.extendScalars
      (le_sup_left : E1 ≤ E1 ⊔ F))]
    [FiniteDimensional E (IntermediateField.extendScalars
      (le_sup_left : E ≤ E ⊔ F))]
    (hdeg : Module.finrank E0
        (IntermediateField.extendScalars (le_sup_left : E0 ≤ E0 ⊔ F)) =
      Module.finrank E
        (IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F))) :
    Module.finrank E1
        (IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)) =
      Module.finrank E
        (IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)) := by
  have hle1 := finrank_extendScalars_sup_le (E0 := E1) (E1 := E) (F := F) h1
  have hle0 := finrank_extendScalars_sup_le (E0 := E0) (E1 := E1) (F := F) h0
  exact le_antisymm (hle0.trans_eq hdeg) hle1


end ValuativeRel
