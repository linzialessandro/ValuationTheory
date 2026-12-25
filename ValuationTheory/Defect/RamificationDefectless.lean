/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemmaGeneral
public import ValuationTheory.Ramification.RamificationSynopsis

/-!
# Defectlessness inside the ramification field (Kuhlmann, Lemma 11.22)

This file proves **Kuhlmann, Lemma 11.22**: finite (not necessarily normal) subextensions inside
the ramification field of a normal extension are h-defectless, and defectless whenever the base
contains the decomposition field.

## Main results

* `ValuativeExtension.isDefectlessIn_of_decompositionField_le_of_le_ramificationField` :
  **Kuhlmann, Lemma 11.22** (above `Z`): for any normal extension `Ω / K` (of arbitrary degree)
  and any finite (not necessarily normal) subextension
  `Z ≤ K₀ ≤ K₁ ≤ V = ramificationField K (L := Ω)`, `(K₀, v)` is defectless in `K₁`.
* `ValuativeExtension.finrank_eq_mul_of_decompositionField_le_of_le_ramificationField` :
  under the same hypotheses, `[K₁ : K₀] = e(K₁/K₀) * f(K₁/K₀)`.
* `ValuativeRel.defect_eq_one_of_le_ramificationField` : **Kuhlmann, Lemma 11.22** (defect form):
  for any valued field `K`, any extension `u : extensions K (AlgebraicClosure K)`, and any finite
  (not necessarily normal) intermediate field `L ≤ (K̃|K, u)^r`, `defect L v = 1`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.3 (“The Lemma of
  Ostrowski”), Lemma 11.22.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

universe u v

namespace ValuativeExtension

section Lemma1122

variable {K : Type u} {Ω : Type v} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω]
  [ValuativeRel Ω]

/-- **Kuhlmann, Lemma 11.22** (defectlessness above the decomposition field): for any normal
extension `Ω / K` (of arbitrary degree) and any finite (not necessarily normal) subextension
`Z ≤ K₀ ≤ K₁ ≤ V = ramificationField K (L := Ω)`, `(K₀, v)` is defectless in `K₁`. -/
theorem isDefectlessIn_of_decompositionField_le_of_le_ramificationField
    {K₀ K₁ : IntermediateField K Ω}
    (hZK₀ : ValuativeRel.decompositionField K (L := Ω) ≤ K₀) (h01 : K₀ ≤ K₁)
    (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := Ω))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ Ω)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) Ω)
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) := by
  let B := (ValuativeRel.valuation Ω).valuationSubring
  let := ValuativeRel.comap (algebraMap K₀ Ω)
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ Ω)
  let N : IntermediateField K₀ Ω := IntermediateField.normalClosure K₀ E₁ Ω
  have hE₁N : E₁ ≤ N := IntermediateField.le_normalClosure E₁
  have hNK : N.restrictScalars K ≤ ValuativeRel.ramificationField K (L := Ω) := by
    intro x hx
    let V₀ : IntermediateField K₀ Ω := IntermediateField.extendScalars (h01.trans hK₁V)
    have hle : N ≤ V₀ := by
      rw [normalClosure_le_iff]
      intro f y hy
      obtain ⟨z, rfl⟩ := hy
      let fL := f.liftNormal Ω
      let g₀ : Ω ≃ₐ[K₀] Ω := AlgEquiv.ofBijective fL (fL.normal_bijective K₀ Ω Ω)
      let g : Ω ≃ₐ[K] Ω := g₀.restrictScalars K
      have hgz : g z.1 = f z := by
        simpa [g, g₀, fL] using AlgHom.liftNormal_commutes f Ω z
      have hg_dec : g ∈ B.decompositionSubgroup K := by
        rw [← ValuationSubring.fixingSubgroup_decompositionField B,
          IntermediateField.mem_fixingSubgroup_iff]
        intro a ha
        change g₀ (algebraMap K₀ Ω ⟨a, hZK₀ ha⟩) = algebraMap K₀ Ω ⟨a, hZK₀ ha⟩
        exact g₀.commutes ⟨a, hZK₀ ha⟩
      have hstab : (ValuativeRel.ramificationField K (L := Ω)).map g.toAlgHom =
          ValuativeRel.ramificationField K (L := Ω) := by
        change (B.ramificationField K).map g.toAlgHom = B.ramificationField K
        rw [← ValuationSubring.ramificationField_smul g B]
        have hgB : g • B = B := hg_dec
        rw [hgB]
      have hmem : f z ∈ (ValuativeRel.ramificationField K (L := Ω)).map g.toAlgHom :=
        (IntermediateField.mem_map _).mpr ⟨z.1, hK₁V z.2, hgz⟩
      rwa [hstab] at hmem
    exact hle hx
  have hK₀N : K₀ ≤ N.restrictScalars K := fun x hx ↦ N.algebraMap_mem ⟨x, hx⟩
  let NE : IntermediateField K₀ Ω := IntermediateField.extendScalars hK₀N
  have hfinN : FiniteDimensional K₀ N := inferInstance
  have hnormN : Normal K₀ N := inferInstance
  have hdefN : ValuativeRel.IsDefectlessIn K₀ NE := by
    have : FiniteDimensional K₀ NE := hfinN
    have : Normal K₀ NE := hnormN
    exact isDefectlessIn_of_le_ramificationField (K := K) (L := Ω) hK₀N hNK
  let := ValuativeRel.comap (algebraMap N Ω)
  let : Algebra E₁ N := RingHom.toAlgebra (IntermediateField.inclusion hE₁N).toRingHom
  have : IsScalarTower K₀ E₁ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ValuativeRel.IsDefectlessIn.of_tower K₀ E₁ N hdefN

/-- **Kuhlmann, Lemma 11.22** (`[K₁ : K₀] = e * f` above the decomposition field): for any
normal extension `Ω / K` and any finite (not necessarily normal) subextension
`Z ≤ K₀ ≤ K₁ ≤ V = ramificationField K (L := Ω)`, `[K₁ : K₀] = e(K₁/K₀) * f(K₁/K₀)`. -/
theorem finrank_eq_mul_of_decompositionField_le_of_le_ramificationField
    {K₀ K₁ : IntermediateField K Ω}
    (hZK₀ : ValuativeRel.decompositionField K (L := Ω) ≤ K₀) (h01 : K₀ ≤ K₁)
    (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := Ω))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ Ω)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) Ω)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Module.finrank K₀ (IntermediateField.extendScalars h01) =
      ramificationIdx K₀ (IntermediateField.extendScalars h01) *
        inertiaDeg K₀ (IntermediateField.extendScalars h01) := by
  let := ValuativeRel.comap (algebraMap K₀ Ω)
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ Ω)
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hdef : ValuativeRel.IsDefectlessIn K₀ E₁ :=
    isDefectlessIn_of_decompositionField_le_of_le_ramificationField hZK₀ h01 hK₁V
  have hsub_Ω : Subsingleton (ValuativeRel.extensions K₀ Ω) :=
    (ValuativeRel.subsingleton_extensions_iff_decompositionField_le (K := K) (L := Ω) K₀).mpr
      hZK₀
  have hsub_E₁ : Subsingleton (ValuativeRel.extensions K₀ E₁) := by
    refine ⟨fun w₁ w₂ ↦ ?_⟩
    obtain ⟨u₁, hu₁⟩ := ValuativeRel.restrictExtension_surjective K₀ E₁ Ω w₁
    obtain ⟨u₂, hu₂⟩ := ValuativeRel.restrictExtension_surjective K₀ E₁ Ω w₂
    rw [← hu₁, ← hu₂, Subsingleton.elim u₁ u₂]
  exact ((ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
    (K := K₀) (L := E₁)).mp hdef).symm

end Lemma1122

end ValuativeExtension

namespace ValuativeRel

section Lemma1122Defect

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 11.22** (defect form): for any valued field `(K, v)`, any extension
`u : extensions K K̃`, and any finite (not necessarily normal) intermediate field `L` of `K̃ / K`
contained in the ramification field `(K̃|K, u)^r`, the defect `d(L|K, u|_L)` is `1` (i.e. `L / K`
is h-defectless). -/
theorem defect_eq_one_of_le_ramificationField (u : extensions K K̃) (L : IntermediateField K K̃)
    [FiniteDimensional K L]
    (hLV : letI := u.1; L ≤ ramificationField K (L := K̃))
    (v : extensions K L) (hu : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1) :
    defect L v = 1 := by
  let := u.1
  let Kh := henselization u
  let Lh : IntermediateField Kh K̃ :=
    IntermediateField.extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
  have hKhV : Kh ≤ ramificationField K (L := K̃) := decompositionField_le_ramificationField
  have hsupV : L ⊔ Kh ≤ ramificationField K (L := K̃) := sup_le hLV hKhV
  have hfin : FiniteDimensional Kh Lh := by
    let b := Module.finBasis K L
    let S : Set K̃ := Set.range fun i ↦ (b i : K̃)
    have hS_int : ∀ x ∈ S, IsIntegral Kh x := fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := Kh) x).isIntegral
    have hle : Lh ≤ IntermediateField.adjoin Kh S := by
      intro x hx
      change x ∈ (IntermediateField.adjoin Kh S).restrictScalars K
      have hsup : L ⊔ Kh ≤ (IntermediateField.adjoin Kh S).restrictScalars K := by
        refine sup_le ?_ (fun c hc ↦ (IntermediateField.adjoin Kh S).algebraMap_mem ⟨c, hc⟩)
        intro y hy
        have hval : y = ∑ i, algebraMap K K̃ (b.repr ⟨y, hy⟩ i) * (b i : K̃) := by
          have := congrArg (fun z : L ↦ (z : K̃)) (b.sum_repr ⟨y, hy⟩).symm
          simpa [Algebra.smul_def] using this
        rw [hval]
        refine _root_.sum_mem fun i _ ↦ MulMemClass.mul_mem ?_ ?_
        · exact ((IntermediateField.adjoin Kh S).restrictScalars K).algebraMap_mem _
        · exact IntermediateField.subset_adjoin Kh S ⟨i, rfl⟩
      exact hsup hx
    have : FiniteDimensional Kh (IntermediateField.adjoin Kh S) :=
      IntermediateField.finiteDimensional_adjoin hS_int
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion hle).injective
  have hdeg_Lh :
      letI := ValuativeRel.comap (algebraMap Kh K̃)
      letI := ValuativeRel.comap (algebraMap Lh K̃)
      haveI : ValuativeExtension Kh Lh :=
        ValuativeExtension.valuativeExtension_extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
      Module.finrank Kh Lh =
        ValuativeExtension.ramificationIdx Kh Lh * ValuativeExtension.inertiaDeg Kh Lh := by
    exact ValuativeExtension.finrank_eq_mul_of_decompositionField_le_of_le_ramificationField
      (K := K) (Ω := K̃) (K₀ := Kh) (K₁ := L ⊔ Kh) le_rfl (le_sup_right : Kh ≤ L ⊔ Kh)
      hsupV
  have hdef_Kh :
      letI := ValuativeRel.comap (algebraMap Kh K̃)
      letI := ValuativeRel.comap (algebraMap Lh K̃)
      haveI : ValuativeExtension Kh Lh :=
        ValuativeExtension.valuativeExtension_extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
      ValuativeExtension.ramificationIdx Kh Lh = extensionRamificationIdx v ∧
        ValuativeExtension.inertiaDeg Kh Lh = extensionInertiaDeg v := by
    let wKh : ValuativeRel Kh := henselizationValuativeRel u
    have hKKh : ValuativeExtension K Kh := henselization_valuativeExtension u
    have himmKKh : ValuativeExtension.IsImmediate K Kh := henselization_isImmediate u
    let wL : ValuativeRel L := v.1
    have hKL : ValuativeExtension K L := v.2
    let wLh : ValuativeRel Lh := @ValuativeRel.comap Lh K̃ _ _ u.1 (algebraMap Lh K̃)
    have hKhLh : ValuativeExtension Kh Lh :=
      ValuativeExtension.valuativeExtension_extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
    have hKLh : ValuativeExtension K Lh := ValuativeExtension.comp (K := K) (F := Kh) (L := Lh)
    let : Algebra L Lh :=
      (RingHom.codRestrict (algebraMap L K̃) Lh.toSubring fun x ↦
        (le_sup_left : L ≤ L ⊔ Kh) x.2).toAlgebra
    have : IsScalarTower K L Lh := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower L Lh K̃ := .of_algebraMap_eq fun _ ↦ rfl
    have hLLh : ValuativeExtension L Lh := ⟨fun x y ↦ by
      change wLh.vle (algebraMap L Lh x) (algebraMap L Lh y) ↔ v.1.vle x y
      rw [← hu, @comap_vle_iff Lh K̃ _ _ u.1, @comap_vle_iff L K̃ _ _ u.1]; rfl⟩
    let ZL : IntermediateField L K̃ := decompositionField L (L := K̃)
    have hZL_eq : ZL.restrictScalars K = L ⊔ Kh :=
      decompositionField_intermediateField_eq_sup_henselization u L
    have himmLLh : ValuativeExtension.IsImmediate L Lh := by
      have : ValuativeExtension L K̃ := ⟨fun x y ↦ by
        change u.1.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ v.1.vle x y
        rw [← hu, @comap_vle_iff L K̃ _ _ u.1]⟩
      let : ValuativeRel ZL := @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃)
      have : ValuativeExtension L ZL :=
        ValuativeExtension.valuativeExtension_of_intermediateField ZL
      have himmZL : ValuativeExtension.IsImmediate L ZL :=
        isImmediate_decompositionField (K := L) (L := K̃)
      let eZL : ZL ≃ₐ[L] Lh :=
        { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ L ⊔ Kh; rw [← hZL_eq]; exact x.2⟩
          invFun := fun y ↦ ⟨y.1, by
            change y.1 ∈ ZL.restrictScalars K; rw [hZL_eq]; exact y.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have heZL : @ValuativeRel.comap ZL Lh _ _ wLh eZL.toRingHom =
          @ValuativeRel.comap ZL K̃ _ _ u.1 (algebraMap ZL K̃) := by
        ext x y
        rw [@comap_vle_iff ZL Lh _ _ wLh, @comap_vle_iff Lh K̃ _ _ u.1,
          @comap_vle_iff ZL K̃ _ _ u.1]
        rfl
      exact ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
        ⟨(ValuativeExtension.ramificationIdx_eq_of_algEquiv eZL heZL).symm.trans
          (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
            himmZL).1,
         (ValuativeExtension.inertiaDeg_eq_of_algEquiv eZL heZL).symm.trans
          (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
            himmZL).2⟩
    exact ⟨ValuativeExtension.ramificationIdx_eq_of_isImmediate
        (K := K) (K' := Kh) (L := L) (M := Lh) himmKKh himmLLh,
      ValuativeExtension.inertiaDeg_eq_of_isImmediate
        (K := K) (K' := Kh) (L := L) (M := Lh) himmKKh himmLLh⟩
  rw [defect_eq_of_comap_eq L v u hu, hdeg_Lh, hdef_Kh.1, hdef_Kh.2]
  have hpos : (extensionRamificationIdx v : ℚ) * extensionInertiaDeg v ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (extensionRamificationIdx_pos v).ne')
      (Nat.cast_ne_zero.mpr (extensionInertiaDeg_pos v).ne')
  push_cast
  exact div_self hpos

end Lemma1122Defect

end ValuativeRel
