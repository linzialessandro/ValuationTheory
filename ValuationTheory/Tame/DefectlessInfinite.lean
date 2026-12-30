/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.DefectlessCompositum
public import ValuationTheory.Conjugacy
public import ValuationTheory.Defect.Tower

/-!
# Transitivity of defectlessness for infinite extensions

If every finite subextension of `E / K` is defectless and every finite
extension of `E` inside `L` is defectless over `E`, then every finite
subextension of `L / K` is defectless. This is the form of transitivity
used in Kuhlmann, Lemma 14.1.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- Every finite intermediate field of `L / K` is defectless. (Kuhlmann, Lemma 14.1) -/
def IsDefectlessInFiniteSubextensions [ValuativeRel K]
    (L : IntermediateField K K̃) : Prop :=
  ∀ (F : IntermediateField K K̃) [FiniteDimensional K F],
    F ≤ L → IsDefectlessIn K F

/-- Every finite extension of `E` contained in `L` is defectless over `E`. (Kuhlmann, Lemma 14.1) -/
def IsDefectlessOverFinite [ValuativeRel K]
    (E L : IntermediateField K K̃) (_hEL : E ≤ L) : Prop :=
  letI := algebraicClosureValuativeRel K
  letI := intermediateValuativeRel E
  ∀ (M : IntermediateField K K̃) (hEM : E ≤ M), M ≤ L →
    ∀ (_ : FiniteDimensional E (IntermediateField.extendScalars hEM)),
      letI := extendScalarsValuativeRel hEM
      IsDefectlessIn E (IntermediateField.extendScalars hEM)

private def extendScalars_sup_comm
    (E F : IntermediateField K K̃) :
    IntermediateField.extendScalars (le_sup_right : E ≤ F ⊔ E) ≃+*
      IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F) where
  toFun x := ⟨x.1, (SetLike.ext_iff.mp (sup_comm (a := F) (b := E)) _).mp x.2⟩
  invFun x := ⟨x.1, (SetLike.ext_iff.mp (sup_comm (a := E) (b := F)) _).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Finite dimensionality of `E ⊔ F` over `E` when `F / K` is finite. (Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_extendScalars_sup_left
    (E F : IntermediateField K K̃) [FiniteDimensional K F] :
    FiniteDimensional E
      (IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)) :=
  (finiteDimensional_extendScalars_sup E F).equiv
    { toFun := fun x ↦ extendScalars_sup_comm E F x
      invFun := fun x ↦ (extendScalars_sup_comm E F).symm x
      left_inv := fun x ↦ (extendScalars_sup_comm E F).symm_apply_apply x
      right_inv := fun x ↦ (extendScalars_sup_comm E F).apply_symm_apply x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ by
        apply Subtype.ext
        rfl }

/-- A `K`-basis of `F` spans `E ⊔ F` over `E`. (Kuhlmann, Lemma 14.1) -/
theorem span_basis_extendScalars_sup
    (E F : IntermediateField K K̃) [FiniteDimensional K F] :
    let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    Submodule.span E
        (Set.range fun i : Fin (Module.finrank K F) ↦
          (⟨((Module.finBasis K F i : F) : K̃),
            (le_sup_right : F ≤ E ⊔ F) (Module.finBasis K F i).2⟩ : N)) =
      ⊤ := by
  let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨c, hc⟩ := exists_sum_basis_of_mem_sup E F x.2
  have hx : x = ∑ i, c i •
      (⟨((Module.finBasis K F i : F) : K̃),
        (le_sup_right : F ≤ E ⊔ F) (Module.finBasis K F i).2⟩ : N) := by
    apply Subtype.ext
    simpa [Algebra.smul_def] using hc
  rw [hx]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- There is a finite `E₀ ≤ E` realizing the degree of `E ⊔ F / E`. (Kuhlmann, Lemma 14.1) -/
theorem exists_finite_le_finrank_sup_eq
    (E F : IntermediateField K K̃) [FiniteDimensional K F] :
    ∃ E0 : IntermediateField K K̃,
      FiniteDimensional K E0 ∧ E0 ≤ E ∧
        Module.finrank E0
            (IntermediateField.extendScalars
              (le_sup_left : E0 ≤ E0 ⊔ F)) =
          Module.finrank E
            (IntermediateField.extendScalars
              (le_sup_left : E ≤ E ⊔ F)) := by
  classical
  let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
  have : FiniteDimensional E N := finiteDimensional_extendScalars_sup_left E F
  let bN := Module.finBasis E N
  let bF := Module.finBasis K F
  have hrepr : ∀ i, ∃ c : Fin (Module.finrank K F) → E,
      (bN i : K̃) = ∑ j, (c j : K̃) * ((bF j : F) : K̃) := fun i ↦
    exists_sum_basis_of_mem_sup E F (bN i).2
  choose c hc using hrepr
  have hreprF : ∀ j, ∃ d : Fin (Module.finrank E N) → E,
      ((bF j : F) : K̃) = ∑ i, (d i : K̃) * (bN i : K̃) := by
    intro j
    have hmem : (⟨((bF j : F) : K̃),
        (le_sup_right : F ≤ E ⊔ F) (bF j).2⟩ : N) ∈
          Submodule.span E (Set.range bN) := by
      rw [bN.span_eq]; exact Submodule.mem_top
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hmem
    refine ⟨d, ?_⟩
    have := congrArg (fun z : N ↦ (z : K̃)) hd.symm
    simpa [Algebra.smul_def] using this
  choose d hd using hreprF
  let coeffs : Finset E :=
    (Finset.univ.biUnion fun i ↦ Finset.univ.image (c i)) ∪
      Finset.univ.biUnion fun j ↦ Finset.univ.image (d j)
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
  let N0 := IntermediateField.extendScalars (le_sup_left : E0 ≤ E0 ⊔ F)
  have : FiniteDimensional E0 N0 :=
    finiteDimensional_extendScalars_sup_left E0 F
  have hbN0 : ∀ i, (bN i : K̃) ∈ (E0 ⊔ F : IntermediateField K K̃) := by
    intro i
    rw [hc i]
    refine sum_mem fun j _ ↦ mul_mem ?_ ((le_sup_right : F ≤ E0 ⊔ F) (bF j).2)
    refine (le_sup_left : E0 ≤ E0 ⊔ F) ?_
    refine IntermediateField.subset_adjoin K _ ?_
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ?_)
    refine ⟨c i j, ?_, rfl⟩
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
  let v0 : Fin (Module.finrank E N) → N0 := fun i ↦ ⟨bN i, hbN0 i⟩
  have hli0 : LinearIndependent E0 v0 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hgE : ∑ i, (⟨(g i : K̃), hE0E (g i).2⟩ : E) • bN i = 0 := by
      apply Subtype.ext
      have := congrArg (fun z : N0 ↦ (z : K̃)) hg
      simpa [Algebra.smul_def, v0] using this
    exact Subtype.ext <|
      congrArg (fun z : E ↦ (z : K̃))
        ((Fintype.linearIndependent_iff.mp bN.linearIndependent) _ hgE i)
  have hspan0 : Submodule.span E0 (Set.range v0) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨cF, hcF⟩ := exists_sum_basis_of_mem_sup E0 F x.2
    have hx : x = ∑ j, cF j •
        (⟨((bF j : F) : K̃),
          (le_sup_right : F ≤ E0 ⊔ F) (bF j).2⟩ : N0) := by
      apply Subtype.ext
      simpa [Algebra.smul_def] using hcF
    have hcoeff : ∀ j i, (d j i : K̃) ∈ E0 := fun j i ↦
      IntermediateField.subset_adjoin K _ <|
        Finset.mem_coe.mpr <| Finset.mem_image.mpr ⟨d j i, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩), rfl⟩
    have hFj : ∀ j,
        (⟨((bF j : F) : K̃),
          (le_sup_right : F ≤ E0 ⊔ F) (bF j).2⟩ : N0) ∈
            Submodule.span E0 (Set.range v0) := by
      intro j
      have heq : (⟨((bF j : F) : K̃),
          (le_sup_right : F ≤ E0 ⊔ F) (bF j).2⟩ : N0) =
            ∑ i, (⟨(d j i : K̃), hcoeff j i⟩ : E0) • v0 i := by
        apply Subtype.ext
        simpa [Algebra.smul_def, v0] using hd j
      rw [heq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hx]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hFj j)
  rw [Module.finrank_eq_card_basis
    (Module.Basis.mk hli0 (eq_top_iff.mp hspan0))]
  simp [N]

end ValuativeRel
