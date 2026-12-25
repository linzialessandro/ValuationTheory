/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.DefectTowerGeneral
public import ValuationTheory.Defect.HenselizationFinite
public import ValuationTheory.Henselian.IsHenselization

/-!
# Defectlessness and henselization (Kuhlmann, Lemmas 11.10–11.11, Theorem 11.12)

This file proves preservation of `ValuativeRel.IsDefectless` under valuation-preserving field
isomorphisms (Kuhlmann, §11.2), **Kuhlmann, Lemma 11.10**, **Kuhlmann, Lemma 11.11** (for both
finite normal extensions and arbitrary-degree normal extensions via finite subextensions, using
Lemma 24.37 from `HenselizationFinite.lean`), and **Kuhlmann, Theorem 11.12**: a valued field is
defectless if and only if its henselization is defectless (in concrete `henselization w`, bundled
`Henselization K`, and universe-polymorphic `IsHenselization K H` forms).

Note on scope: following Stage 6A (`Tower.lean`), `IsDefectless` formalizes defectless fields; the
parallel variants for separably defectless and inseparably defectless fields mentioned in Kuhlmann's
Theorem 11.12 are not separately defined as typeclasses (though the arbitrary-degree normal
formulation `forall_isDefectlessIn_iff_henselization_sup_of_normal` of Lemma 11.11 applies to any
normal intermediate field `L` of `AlgebraicClosure K / K`, such as `separableClosure`).

## Main results

* `ValuativeRel.IsDefectless.of_ringEquiv`, `ValuativeRel.isDefectless_congr_ringEquiv` :
  preservation of `IsDefectless` under valuation-preserving ring equivalences between fields
  (Kuhlmann, §11.2).
* `ValuativeRel.forall_isDefectlessIn_iff_defect_restrictExtension_eq_one_of_normal`,
  `ValuativeRel.isDefectless_iff_forall_defect_eq_one`,
  `ValuativeRel.isDefectless_iff_forall_defect_restrictExtension_eq_one` :
  **Kuhlmann, Lemma 11.10**.
* `ValuativeRel.isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal`,
  `ValuativeRel.forall_isDefectlessIn_iff_henselization_sup_of_normal` :
  **Kuhlmann, Lemma 11.11** (finite normal and arbitrary-degree normal forms).
* `ValuativeRel.isDefectless_iff_isDefectless_henselization`,
  `ValuativeRel.isDefectless_henselization_iff`,
  `ValuativeRel.isDefectless_iff_of_isHenselization` :
  **Kuhlmann, Theorem 11.12** (`(K, v)` is defectless iff `(K, v)^h` is defectless).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.2 (“Defectless
  extensions and defectless fields”), Lemmas 11.10–11.11 and Theorem 11.12.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeRel

section RingEquiv

/-- Being a defectless valued field transfers forward along a valuation-preserving ring equivalence
(in arbitrary universes; Kuhlmann, §11.2). -/
private theorem isDefectless_of_ringEquiv_forward {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [ValuativeRel L] [IsDefectless K] (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) :
    IsDefectless L := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have : ValuativeExtension K L := ⟨fun a b ↦ by
    change e.toRingHom a ≤ᵥ e.toRingHom b ↔ a ≤ᵥ b
    rw [← comap_vle_iff e.toRingHom, he]⟩
  let eLin : K ≃ₗ[K] L :=
    { toFun := e
      invFun := e.symm
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      map_add' := map_add e
      map_smul' := fun c x ↦ map_mul e c x }
  have : FiniteDimensional K L := eLin.finiteDimensional
  exact IsDefectless.of_finiteDimensional (K := K) (L := L)

/-- Being a defectless valued field transfers backward along a valuation-preserving ring equivalence
(in arbitrary universes; Kuhlmann, §11.2). -/
theorem IsDefectless.of_ringEquiv {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [wL : ValuativeRel L] [IsDefectless L] (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) :
    IsDefectless K := by
  refine isDefectless_of_ringEquiv_forward e.symm ?_
  ext x y
  rw [@comap_vle_iff L K _ _ wK e.symm.toRingHom, ← he, @comap_vle_iff K L _ _ wL e.toRingHom]
  change wL.vle (e (e.symm x)) (e (e.symm y)) ↔ wL.vle x y
  rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Valuation-preserving ring equivalences between fields preserve `IsDefectless`
(in arbitrary universes; Kuhlmann, §11.2). -/
theorem isDefectless_congr_ringEquiv {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [ValuativeRel L] (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) :
    IsDefectless K ↔ IsDefectless L :=
  ⟨fun _ ↦ isDefectless_of_ringEquiv_forward e he, fun _ ↦ IsDefectless.of_ringEquiv e he⟩

end RingEquiv

section Lemma1110

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 11.10** (normal extension form): for any normal intermediate field `L` of
`K̃ / K` (of arbitrary degree) and any fixed extension `w₀ : extensions K K̃`, `K` is defectless in
every finite subextension `E ≤ L` if and only if `d(E/K, w₀|_E) = 1` for every finite subextension
`E ≤ L`. -/
theorem forall_isDefectlessIn_iff_defect_restrictExtension_eq_one_of_normal
    (L : IntermediateField K K̃) [Normal K L] (w₀ : extensions K K̃) :
    (∀ (E : IntermediateField K K̃), E ≤ L → [FiniteDimensional K E] → IsDefectlessIn K E) ↔
      ∀ (E : IntermediateField K K̃), E ≤ L → [FiniteDimensional K E] →
        defect E (restrictExtension K E K̃ w₀) = 1 := by
  constructor
  · intro h E hEL _
    exact (isDefectlessIn_iff_forall_defect_eq_one E).mp (h E hEL)
      (restrictExtension K E K̃ w₀)
  · intro h E hEL _
    rw [isDefectlessIn_iff_forall_defect_eq_one E]
    intro v
    let u := chooseExtensionToAlgClosure E v
    have huE : @ValuativeRel.comap E K̃ _ _ u.1 (algebraMap E K̃) = v.1 :=
      comap_chooseExtensionToAlgClosure E v
    obtain ⟨ι, hι⟩ := exists_comap_eq_of_mem_extensions w₀.2 u.2
    let F : IntermediateField K K̃ := E.map ι.toAlgHom
    have hFL : F ≤ L := by
      rintro _ ⟨x, hx, rfl⟩
      have hcomm := AlgEquiv.restrictNormal_commutes ι L ⟨x, hEL hx⟩
      change (ι.restrictNormal L ⟨x, hEL hx⟩ : K̃) = ι x at hcomm
      change ι x ∈ L
      rw [← hcomm]
      exact (ι.restrictNormal L ⟨x, hEL hx⟩).2
    let eEF : E ≃ₐ[K] F :=
      { toFun := fun x ↦ ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨ι.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := (IntermediateField.mem_map E).mp y.2
          change ι x = y.1 at hxy
          rw [← hxy, ι.symm_apply_apply]
          exact hx⟩
        left_inv := fun x ↦ Subtype.ext (ι.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (ι.apply_symm_apply y.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
        commutes' := fun k ↦ Subtype.ext (ι.commutes k) }
    have : FiniteDimensional K F := eEF.toLinearEquiv.finiteDimensional
    have hv_eq : extensionsEquivOfAlgEquiv eEF v = restrictExtension K F K̃ w₀ := by
      apply Subtype.ext
      ext x y
      rw [coe_extensionsEquivOfAlgEquiv_apply, coe_restrictExtension]
      have huι (a b : K̃) : u.1.vle a b ↔ w₀.1.vle (ι a) (ι b) := by
        rw [hι.symm]
        exact @comap_vle_iff K̃ K̃ _ _ w₀.1 ι.toRingHom a b
      have h1 := @comap_vle_iff F E _ _ v.1 eEF.symm.toRingHom x y
      have h2 :=
        @comap_vle_iff E K̃ _ _ u.1 (algebraMap E K̃) (eEF.symm x) (eEF.symm y)
      have hcoe (z : F) : (algebraMap E K̃ (eEF.symm z) : K̃) = ι.symm z.1 := rfl
      have h12 :
          (@ValuativeRel.comap F E _ _ v.1 eEF.symm.toRingHom).vle x y ↔
            u.1.vle (algebraMap E K̃ (eEF.symm x))
              (algebraMap E K̃ (eEF.symm y)) := by
        rw [h1, ← huE]
        exact h2
      have h3 : u.1.vle (algebraMap E K̃ (eEF.symm x)) (algebraMap E K̃ (eEF.symm y)) ↔
          w₀.1.vle x.1 y.1 := by
        rw [hcoe x, hcoe y, huι, ι.apply_symm_apply, ι.apply_symm_apply]
      have h4 := @comap_vle_iff F K̃ _ _ w₀.1 (algebraMap F K̃) x y
      exact h12.trans (h3.trans h4.symm)
    rw [← defect_extensionsEquivOfAlgEquiv eEF v, hv_eq]
    exact h F hFL

/-- **Kuhlmann, Lemma 11.10** (all-extensions form): `(K, v)` is a defectless field if and only if
`d(L/K, v) = 1` for every finite intermediate field `L` of `K̃ / K` and every extension
`v : extensions K L`. -/
theorem isDefectless_iff_forall_defect_eq_one (K : Type u) [Field K] [ValuativeRel K] :
    IsDefectless K ↔
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
        (v : extensions K L), defect L v = 1 := by
  constructor
  · intro _ L _ v
    exact (isDefectlessIn_iff_forall_defect_eq_one L).mp
      (IsDefectless.isDefectlessIn_intermediateField L) v
  · intro h
    exact ⟨fun L _ ↦ (isDefectlessIn_iff_forall_defect_eq_one L).mpr (h L)⟩

/-- **Kuhlmann, Lemma 11.10** (single-valuation form): for a fixed `w₀ : extensions K K̃`, `(K, v)`
is a defectless field if and only if `d(L/K, w₀|_L) = 1` for every finite intermediate field `L` of
`K̃ / K`. -/
theorem isDefectless_iff_forall_defect_restrictExtension_eq_one (w₀ : extensions K K̃) :
    IsDefectless K ↔
      ∀ (L : IntermediateField K K̃) [FiniteDimensional K L],
        defect L (restrictExtension K L K̃ w₀) = 1 := by
  have htop : Normal K (⊤ : IntermediateField K K̃) :=
    Normal.of_equiv_equiv (f := RingEquiv.refl K) (g := IntermediateField.topEquiv.symm.toRingEquiv)
      (by ext k; rfl)
  have h1 := forall_isDefectlessIn_iff_defect_restrictExtension_eq_one_of_normal
    (⊤ : IntermediateField K K̃) w₀
  constructor
  · intro _ L _
    exact h1.mp (fun E _ _ ↦ IsDefectless.isDefectlessIn_intermediateField E) L le_top
  · intro h
    exact ⟨fun L _ ↦ (h1.mpr fun E _ _ ↦ h E) L le_top⟩

end Lemma1110

section Lemma1111AndTheorem1112

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

omit [ValuativeRel K] in
/-- The compositum `L ⊔ K'` of a finite intermediate field `L` with any intermediate field `K'` is
finite-dimensional over `K'`. -/
private theorem finiteDimensional_extendScalars_sup_right (K' L : IntermediateField K K̃)
    [FiniteDimensional K L] :
    FiniteDimensional K'
      (IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K')) := by
  let b := Module.finBasis K L
  let S : Set K̃ := Set.range fun i ↦ (b i : K̃)
  have hS_int : ∀ x ∈ S, IsIntegral K' x := fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K') x).isIntegral
  have hadj_fin : FiniteDimensional K' (IntermediateField.adjoin K' S) :=
    IntermediateField.finiteDimensional_adjoin hS_int
  have hle : IntermediateField.extendScalars (le_sup_right : K' ≤ L ⊔ K') ≤
      IntermediateField.adjoin K' S := by
    intro x hx
    change x ∈ (IntermediateField.adjoin K' S).restrictScalars K
    have hsup : L ⊔ K' ≤ (IntermediateField.adjoin K' S).restrictScalars K := by
      refine sup_le ?_ (fun c hc ↦ (IntermediateField.adjoin K' S).algebraMap_mem ⟨c, hc⟩)
      intro y hy
      have hrepr := b.sum_repr ⟨y, hy⟩
      have hval : y = ∑ i, algebraMap K K̃ (b.repr ⟨y, hy⟩ i) * (b i : K̃) := by
        have := congrArg (fun z : L ↦ (z : K̃)) hrepr.symm
        simpa [Algebra.smul_def] using this
      rw [hval]
      refine _root_.sum_mem fun i _ ↦ MulMemClass.mul_mem ?_ ?_
      · exact ((IntermediateField.adjoin K' S).restrictScalars K).algebraMap_mem _
      · exact IntermediateField.subset_adjoin K' S ⟨i, rfl⟩
    exact hsup hx
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective

/-- **Kuhlmann, Lemma 11.11** (finite normal form): for any finite normal intermediate field `L` of
`K̃ / K` and any `w : extensions K K̃`, `(K, v)` is defectless in `L` if and only if
`(henselization w, w)` is defectless in `L ⊔ henselization w`. -/
theorem isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal
    (w : extensions K K̃) (L : IntermediateField K K̃) [FiniteDimensional K L] [Normal K L] :
    IsDefectlessIn K L ↔
      (letI := henselizationValuativeRel w
       IsDefectlessIn (henselization w)
         (IntermediateField.extendScalars
           (le_sup_right : henselization w ≤ L ⊔ henselization w))) := by
  let Kh := henselization w
  let Lh : IntermediateField Kh K̃ :=
    IntermediateField.extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)
  have hfinLh : FiniteDimensional Kh Lh := finiteDimensional_extendScalars_sup_right Kh L
  let v : extensions K L := restrictExtension K L K̃ w
  have hwL : @ValuativeRel.comap L K̃ _ _ w.1 (algebraMap L K̃) = v.1 := rfl
  let wKh : ValuativeRel Kh := henselizationValuativeRel w
  have hKKh : ValuativeExtension K Kh := henselization_valuativeExtension w
  have hhensKh : IsHenselian Kh := henselization_isHenselian w
  have himmKKh : ValuativeExtension.IsImmediate K Kh := henselization_isImmediate w
  have hsubLh : Subsingleton (extensions Kh Lh) := IsHenselian.subsingleton_extensions
  let wL : ValuativeRel L := v.1
  have hKL : ValuativeExtension K L := v.2
  let wLh : ValuativeRel Lh := @ValuativeRel.comap Lh K̃ _ _ w.1 (algebraMap Lh K̃)
  have hKhLh : ValuativeExtension Kh Lh := ⟨fun x y ↦ by
    rw [@comap_vle_iff Lh K̃ _ _ w.1, @comap_vle_iff Kh K̃ _ _ w.1]; rfl⟩
  have hKLh : ValuativeExtension K Lh := ValuativeExtension.comp (K := K) (F := Kh) (L := Lh)
  let : Algebra L Lh :=
    (RingHom.codRestrict (algebraMap L K̃) Lh.toSubring fun x ↦
      (le_sup_left : L ≤ L ⊔ Kh) x.2).toAlgebra
  have : IsScalarTower K L Lh := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L Lh K̃ := .of_algebraMap_eq fun _ ↦ rfl
  have hLLh : ValuativeExtension L Lh := ⟨fun x y ↦ by
    change wLh.vle (algebraMap L Lh x) (algebraMap L Lh y) ↔ v.1.vle x y
    rw [← hwL, @comap_vle_iff Lh K̃ _ _ w.1, @comap_vle_iff L K̃ _ _ w.1]; rfl⟩
  let ZL : IntermediateField L K̃ := letI := w.1; decompositionField L (L := K̃)
  have hZL_eq : ZL.restrictScalars K = L ⊔ Kh :=
    decompositionField_intermediateField_eq_sup_henselization w L
  have himmLLh : ValuativeExtension.IsImmediate L Lh := by
    let : ValuativeRel K̃ := w.1
    have : ValuativeExtension L K̃ := ⟨fun x y ↦ by
      change w.1.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ v.1.vle x y
      rw [← hwL, @comap_vle_iff L K̃ _ _ w.1]⟩
    let : ValuativeRel ZL := @ValuativeRel.comap ZL K̃ _ _ w.1 (algebraMap ZL K̃)
    have : ValuativeExtension L ZL := ⟨fun _ _ ↦ by
      rw [@comap_vle_iff ZL K̃ _ _ w.1, ← IsScalarTower.algebraMap_apply L ZL K̃,
        ← IsScalarTower.algebraMap_apply L ZL K̃, ValuativeExtension.vle_iff_vle]⟩
    have himmZL : ValuativeExtension.IsImmediate L ZL :=
      isImmediate_decompositionField (K := L) (L := K̃)
    let eZL : ZL ≃ₐ[L] Lh :=
      { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ L ⊔ Kh; rw [← hZL_eq]; exact x.2⟩
        invFun := fun y ↦ ⟨y.1, by change y.1 ∈ ZL.restrictScalars K; rw [hZL_eq]; exact y.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have heZL_comap : @ValuativeRel.comap ZL Lh _ _ wLh eZL.toRingHom =
        @ValuativeRel.comap ZL K̃ _ _ w.1 (algebraMap ZL K̃) := by
      ext x y
      rw [@comap_vle_iff ZL Lh _ _ wLh, @comap_vle_iff Lh K̃ _ _ w.1,
        @comap_vle_iff ZL K̃ _ _ w.1]
      rfl
    have he1 : ValuativeExtension.ramificationIdx L Lh = 1 := by
      rw [← ValuativeExtension.ramificationIdx_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).1
    have hf1 : ValuativeExtension.inertiaDeg L Lh = 1 := by
      rw [← ValuativeExtension.inertiaDeg_eq_of_algEquiv eZL heZL_comap]
      exact (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
        himmZL).2
    exact ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr
      ⟨he1, hf1⟩
  have he_eq : ValuativeExtension.ramificationIdx Kh Lh = extensionRamificationIdx v :=
    ValuativeExtension.ramificationIdx_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  have hf_eq : ValuativeExtension.inertiaDeg Kh Lh = extensionInertiaDeg v :=
    ValuativeExtension.inertiaDeg_eq_of_isImmediate (K := K) (K' := Kh) (L := L) (M := Lh)
      himmKKh himmLLh
  have hloc : localDegree L v = Module.finrank Kh Lh := localDegree_eq_of_comap_eq L v w hwL
  rw [isDefectlessIn_iff_defect_eq_one_of_normal L v, defect_eq_one_iff L v, hloc, ← he_eq,
    ← hf_eq,
    isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton Kh Lh]

/-- **Kuhlmann, Lemma 11.11** (arbitrary-degree normal form): for any normal intermediate field `L`
of `K̃ / K` (of arbitrary degree) and `w : extensions K K̃`, `(K, v)` is defectless in every finite
subextension of `L / K` if and only if `(henselization w, w)` is defectless in every finite
subextension of `(L ⊔ henselization w) / henselization w`. -/
theorem forall_isDefectlessIn_iff_henselization_sup_of_normal
    (w : extensions K K̃) (L : IntermediateField K K̃) [Normal K L] :
    (∀ (E : IntermediateField K K̃), E ≤ L → [FiniteDimensional K E] → IsDefectlessIn K E) ↔
      (letI := henselizationValuativeRel w
       ∀ (E' : IntermediateField (henselization w) K̃),
         E'.restrictScalars K ≤ L ⊔ henselization w →
           [FiniteDimensional (henselization w) E'] →
             IsDefectlessIn (henselization w) E') := by
  let Kh := henselization w
  let := henselizationValuativeRel w
  constructor
  · intro h E' hE' _
    obtain ⟨E, hEL, hEfin, hEnorm, hE'E⟩ :=
      exists_finiteDimensional_normal_le_and_le_sup_henselization w L E' hE'
    let Eh : IntermediateField Kh K̃ :=
      IntermediateField.extendScalars (le_sup_right : Kh ≤ E ⊔ Kh)
    have hfinEh : FiniteDimensional Kh Eh := finiteDimensional_extendScalars_sup_right Kh E
    have hdefEh : IsDefectlessIn Kh Eh :=
      (isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal w E).mp (h E hEL)
    have hle : E' ≤ Eh := hE'E
    let Eh' : IntermediateField E' K̃ := IntermediateField.extendScalars hle
    let eEh : Eh' ≃ₐ[Kh] Eh :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have : FiniteDimensional Kh Eh' := eEh.symm.toLinearEquiv.finiteDimensional
    exact IsDefectlessIn.of_tower Kh E' Eh' ((isDefectlessIn_congr eEh).mpr hdefEh)
  · intro h E hEL _
    let N : IntermediateField K K̃ := IntermediateField.normalClosure K E K̃
    have hEN : E ≤ N := IntermediateField.le_normalClosure E
    have : FiniteDimensional K N := normalClosure.is_finiteDimensional K E K̃
    have : Normal K N := normalClosure.normal K E K̃
    have hNL : N ≤ L := by
      rw [normalClosure_le_iff]
      intro f x hx
      obtain ⟨y, rfl⟩ := hx
      let φ := f.liftNormal K̃
      let ι : K̃ ≃ₐ[K] K̃ := AlgEquiv.ofBijective φ (φ.normal_bijective K _ _)
      have hfy : f y = ι y.1 := (AlgHom.liftNormal_commutes f K̃ y).symm
      change f y ∈ L
      rw [hfy]
      have hcomm := AlgEquiv.restrictNormal_commutes ι L ⟨y.1, hEL y.2⟩
      change (ι.restrictNormal L ⟨y.1, hEL y.2⟩ : K̃) = ι y.1 at hcomm
      rw [← hcomm]
      exact (ι.restrictNormal L ⟨y.1, hEL y.2⟩).2
    let Nh : IntermediateField Kh K̃ :=
      IntermediateField.extendScalars (le_sup_right : Kh ≤ N ⊔ Kh)
    have : FiniteDimensional Kh Nh := finiteDimensional_extendScalars_sup_right Kh N
    have hNh_le : Nh.restrictScalars K ≤ L ⊔ Kh := sup_le_sup_right hNL Kh
    have hdefN : IsDefectlessIn K N :=
      (isDefectlessIn_iff_isDefectlessIn_henselization_sup_of_normal w N).mpr (h Nh hNh_le)
    let N_E : IntermediateField E K̃ := IntermediateField.extendScalars hEN
    let eN : N_E ≃ₐ[K] N :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K N_E := eN.symm.toLinearEquiv.finiteDimensional
    exact IsDefectlessIn.of_tower K E N_E ((isDefectlessIn_congr eN).mpr hdefN)

/-- **Kuhlmann, Theorem 11.12** (concrete `henselization w` form): a valued field `(K, v)` is
defectless if and only if its henselization `(henselization w, henselizationValuativeRel w)` is
defectless. -/
theorem isDefectless_iff_isDefectless_henselization (w : extensions K K̃) :
    IsDefectless K ↔
      (letI := henselizationValuativeRel w; IsDefectless (henselization w)) := by
  let Kh := henselization w
  let := henselizationValuativeRel w
  have htop : Normal K (⊤ : IntermediateField K K̃) :=
    Normal.of_equiv_equiv (f := RingEquiv.refl K) (g := IntermediateField.topEquiv.symm.toRingEquiv)
      (by ext k; rfl)
  have h11 := forall_isDefectlessIn_iff_henselization_sup_of_normal w (⊤ : IntermediateField K K̃)
  constructor
  · intro _
    have hKh : ∀ (E' : IntermediateField Kh K̃),
        E'.restrictScalars K ≤ (⊤ : IntermediateField K K̃) ⊔ Kh →
          [FiniteDimensional Kh E'] → IsDefectlessIn Kh E' :=
      h11.mp fun E _ _ ↦ IsDefectless.isDefectlessIn_intermediateField E
    refine ⟨fun M _ ↦ ?_⟩
    have : Module.IsTorsionFree Kh M :=
      DivisionSemiring.to_moduleIsTorsionFree (𝕜 := Kh) (M := M)
    have : Module.IsTorsionFree Kh K̃ :=
      DivisionSemiring.to_moduleIsTorsionFree (𝕜 := Kh) (M := K̃)
    let φ : M →ₐ[Kh] K̃ := IsAlgClosed.lift
    let E' : IntermediateField Kh K̃ := φ.fieldRange
    let e : M ≃ₐ[Kh] E' := AlgEquiv.ofInjectiveField φ
    have : FiniteDimensional Kh E' := e.toLinearEquiv.finiteDimensional
    have hle : E'.restrictScalars K ≤ (⊤ : IntermediateField K K̃) ⊔ Kh :=
      le_trans le_top (le_sup_left : (⊤ : IntermediateField K K̃) ≤ ⊤ ⊔ Kh)
    exact (isDefectlessIn_congr e).mpr (hKh E' hle)
  · intro _
    refine ⟨fun E _ ↦ ?_⟩
    exact (h11.mpr fun E' _ _ ↦ IsDefectless.isDefectlessIn E') E le_top

/-- **Kuhlmann, Theorem 11.12** (canonical `Henselization K` form): `Henselization K` is defectless
if and only if `K` is defectless. -/
theorem isDefectless_henselization_iff (K : Type u) [Field K] [ValuativeRel K] :
    IsDefectless (Henselization K) ↔ IsDefectless K :=
  (isDefectless_iff_isDefectless_henselization (defaultExtension K)).symm

/-- **Kuhlmann, Theorem 11.12** (universe-polymorphic `IsHenselization` form): for any
henselization `H` of `K` (`[IsHenselization K H]`), `K` is defectless if and only if `H` is
defectless. -/
theorem isDefectless_iff_of_isHenselization (K : Type u) (H : Type v) [Field K] [Field H]
    [Algebra K H] [ValuativeRel K] [ValuativeRel H] [IsHenselization K H] :
    IsDefectless K ↔ IsDefectless H := by
  obtain ⟨e, he⟩ :=
    IsHenselization.exists_algEquiv_henselization (K := K) (H := H) (defaultExtension K)
  let := henselizationValuativeRel (defaultExtension K)
  exact (isDefectless_iff_isDefectless_henselization (defaultExtension K)).trans
    (isDefectless_congr_ringEquiv e.toRingEquiv he).symm

end Lemma1111AndTheorem1112

end ValuativeRel
