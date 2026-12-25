/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.TameFinite

/-!
# Abelian pro-`p'` tame Galois extensions (for Kuhlmann, Theorem 7.19)

This file proves `ValuativeExtension.tame_abelian_galois_properties`: for an arbitrary-degree
abelian pro-`p'` Galois extension `E/F` with `G^i(E/F) = ⊤`, `𝓀[F] → 𝓀[E]` is surjective,
`vE / vF` is a `p'`-group, and `inertiaPairingHom F E` is surjective onto `Hom(vE/vF, 𝓀[E]ˣ)`.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section AbelianTameCore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- Pull back a character `χ : vE / vF →* 𝓀[E]ˣ` to a subextension `M` of `E/F` when
`𝓀[F] → 𝓀[E]` is surjective. -/
private noncomputable def pullbackChar
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]))
    (χ : valueGroupQuotient F E →* 𝓀[E]ˣ)
    (M : IntermediateField F E) :
    letI := ValuativeRel.comap (algebraMap M E)
    haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    valueGroupQuotient F M →* 𝓀[M]ˣ :=
  letI := ValuativeRel.comap (algebraMap M E)
  haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  haveI : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let eResME : 𝓀[M] ≃+* 𝓀[E] := RingEquiv.ofBijective (algebraMap 𝓀[M] 𝓀[E])
    ⟨(algebraMap 𝓀[M] 𝓀[E]).injective, fun y ↦ by
      obtain ⟨c, rfl⟩ := hres_surj y
      exact ⟨algebraMap 𝓀[F] 𝓀[M] c, (IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E] c).symm⟩⟩
  let qMap : valueGroupQuotient F M →* valueGroupQuotient F E :=
    QuotientGroup.map (valueGroupSubgroup F M) (valueGroupSubgroup F E)
      (Units.map (mapValueGroupWithZero M E).toMonoidHom) (by
        rintro _ ⟨u, rfl⟩
        refine ⟨u, Units.ext ?_⟩
        exact (congrArg (fun f : _ →*₀ _ ↦ f u.1)
          (mapValueGroupWithZero_comp (K := F) (F := M) (L := E))).symm)
  (Units.map eResME.symm.toRingHom.toMonoidHom).comp (χ.comp qMap)

/-- Evaluating `pullbackChar` at `v_M(a)` and mapping to `𝓀[E]` recovers `χ(v_E(a))`. -/
private lemma algebraMap_pullbackChar_apply
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]))
    (χ : valueGroupQuotient F E →* 𝓀[E]ˣ)
    (M : IntermediateField F E) (a : Mˣ) (haE : (a.1 : E) ≠ 0) :
    letI := ValuativeRel.comap (algebraMap M E)
    haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    haveI : ValuativeExtension M E := ValuativeExtension.of_comap M E
    algebraMap 𝓀[M] 𝓀[E] ((pullbackChar hres_surj χ M
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M a.1)
        ((Valuation.ne_zero_iff _).mpr a.ne_zero))) : 𝓀[M])) =
      (χ (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E (a.1 : E))
        ((Valuation.ne_zero_iff _).mpr haE))) : 𝓀[E]) := by
  let := ValuativeRel.comap (algebraMap M E)
  have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let eResME : 𝓀[M] ≃+* 𝓀[E] := RingEquiv.ofBijective (algebraMap 𝓀[M] 𝓀[E])
    ⟨(algebraMap 𝓀[M] 𝓀[E]).injective, fun y ↦ by
      obtain ⟨c, rfl⟩ := hres_surj y
      exact ⟨algebraMap 𝓀[F] 𝓀[M] c, (IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E] c).symm⟩⟩
  dsimp only [pullbackChar]
  rw [MonoidHom.comp_apply, Units.coe_map]
  change eResME (eResME.symm _) = _
  rw [eResME.apply_symm_apply, MonoidHom.comp_apply]
  congr 2
  apply QuotientGroup.eq.mpr
  have heq : Units.map (mapValueGroupWithZero M E).toMonoidHom
      (Units.mk0 (ValuativeRel.valuation M a.1) ((Valuation.ne_zero_iff _).mpr a.ne_zero)) =
      Units.mk0 (ValuativeRel.valuation E (a.1 : E)) ((Valuation.ne_zero_iff _).mpr haE) := by
    apply Units.ext
    change mapValueGroupWithZero M E (ValuativeRel.valuation M a.1) = _
    rw [mapValueGroupWithZero_valuation]
    rfl
  rw [heq, inv_mul_cancel]
  exact one_mem _

/-- Two inertia pairings on intermediate fields `M₁, M₂` agree after mapping into `𝓀[E]` whenever
the automorphisms agree on the element `a`. -/
private lemma algebraMap_inertiaPairingHom_congr
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (M₁ M₂ : IntermediateField F E)
    (σ₁ : M₁ ≃ₐ[F] M₁) (σ₂ : M₂ ≃ₐ[F] M₂)
    (h₁ : letI := ValuativeRel.comap (algebraMap M₁ E)
      σ₁ ∈ (ValuativeRel.valuation M₁).valuationSubring.inertiaGroup F)
    (h₂ : letI := ValuativeRel.comap (algebraMap M₂ E)
      σ₂ ∈ (ValuativeRel.valuation M₂).valuationSubring.inertiaGroup F)
    (a₁ : M₁ˣ) (a₂ : M₂ˣ) (ha : (a₁.1 : E) = (a₂.1 : E))
    (hσa : (σ₁ a₁.1 : E) = (σ₂ a₂.1 : E)) :
    letI := ValuativeRel.comap (algebraMap M₁ E)
    letI := ValuativeRel.comap (algebraMap M₂ E)
    haveI : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
    haveI : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
    haveI : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
    haveI : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
    algebraMap 𝓀[M₁] 𝓀[E] ((inertiaPairingHom F M₁ ⟨σ₁, h₁⟩
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M₁ a₁.1)
        ((Valuation.ne_zero_iff _).mpr a₁.ne_zero))) : 𝓀[M₁])) =
    algebraMap 𝓀[M₂] 𝓀[E] ((inertiaPairingHom F M₂ ⟨σ₂, h₂⟩
      (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M₂ a₂.1)
        ((Valuation.ne_zero_iff _).mpr a₂.ne_zero))) : 𝓀[M₂])) := by
  let := ValuativeRel.comap (algebraMap M₁ E)
  let := ValuativeRel.comap (algebraMap M₂ E)
  have : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
  have : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
  have : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
  have : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
  rw [inertiaPairingHom_apply_valuation, inertiaPairingHom_apply_valuation]
  change IsLocalRing.residue (ValuativeRel.valuation E).integer
      ⟨((σ₁ a₁.1 / a₁.1 : M₁) : E), _⟩ =
    IsLocalRing.residue (ValuativeRel.valuation E).integer
      ⟨((σ₂ a₂.1 / a₂.1 : M₂) : E), _⟩
  congr 1
  exact Subtype.ext
    (by change (σ₁ a₁.1 : E) / (a₁.1 : E) = (σ₂ a₂.1 : E) / (a₂.1 : E); rw [hσa, ha])

/-- Glue a compatible family of automorphisms on all finite intermediate fields of an algebraic
extension `E/F` into a global automorphism `σ : E ≃ₐ[F] E`. -/
private noncomputable def glueAlgEquiv
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (σM : ∀ (M : IntermediateField F E), FiniteDimensional F M → (M ≃ₐ[F] M))
    (hcompat : ∀ (M₁ M₂ : IntermediateField F E) (h1 : FiniteDimensional F M₁)
      (h2 : FiniteDimensional F M₂) (hle : M₁ ≤ M₂) (x : M₁),
      (σM M₂ h2 ⟨x.1, hle x.2⟩).1 = (σM M₁ h1 x).1) :
    { σ : E ≃ₐ[F] E // ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : M),
      σ x.1 = (σM M hM x).1 } := by
  classical
  have hfin_adj : ∀ s : Finset E, FiniteDimensional F (IntermediateField.adjoin F (s : Set E)) :=
    fun s ↦ IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  let f : E → E := fun x ↦
    (σM (IntermediateField.adjoin F (({x} : Finset E) : Set E)) (hfin_adj {x})
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).1
  have hf_eq : ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : E) (hx : x ∈ M),
      f x = (σM M hM ⟨x, hx⟩).1 := by
    intro M hM x hx
    have hle : IntermediateField.adjoin F (({x} : Finset E) : Set E) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (by simpa using hx)
    exact (hcompat _ M (hfin_adj {x}) hM hle
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).symm
  let g : E → E := fun x ↦
    ((σM (IntermediateField.adjoin F (({x} : Finset E) : Set E)) (hfin_adj {x})).symm
      ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩).1
  have hg_eq : ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M) (x : E) (hx : x ∈ M),
      g x = ((σM M hM).symm ⟨x, hx⟩).1 := by
    intro M hM x hx
    let y : M := (σM M hM).symm ⟨x, hx⟩
    have hxy : (σM M hM y).1 = x := congrArg Subtype.val ((σM M hM).apply_symm_apply ⟨x, hx⟩)
    have hle : IntermediateField.adjoin F (({x} : Finset E) : Set E) ≤ M :=
      IntermediateField.adjoin_le_iff.mpr (by simpa using hx)
    let y₀ : IntermediateField.adjoin F (({x} : Finset E) : Set E) :=
      (σM _ (hfin_adj {x})).symm ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩
    have h1 : (σM M hM ⟨y₀.1, hle y₀.2⟩).1 = x := by
      rw [hcompat _ M (hfin_adj {x}) hM hle y₀]
      exact congrArg Subtype.val ((σM _ (hfin_adj {x})).apply_symm_apply _)
    have h2 : (⟨y₀.1, hle y₀.2⟩ : M) = y := (σM M hM).injective (Subtype.ext (h1.trans hxy.symm))
    exact congrArg Subtype.val h2
  refine ⟨
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        let M := IntermediateField.adjoin F (({x, f x} : Finset E) : Set E)
        have hM := hfin_adj {x, f x}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hfxM : f x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hg_eq M hM (f x) hfxM]
        have h1 : (⟨f x, hfxM⟩ : M) = σM M hM ⟨x, hxM⟩ := Subtype.ext (hf_eq M hM x hxM)
        rw [h1, AlgEquiv.symm_apply_apply]
      right_inv := fun x ↦ by
        let M := IntermediateField.adjoin F (({x, g x} : Finset E) : Set E)
        have hM := hfin_adj {x, g x}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hgxM : g x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM (g x) hgxM]
        have h1 : (⟨g x, hgxM⟩ : M) = (σM M hM).symm ⟨x, hxM⟩ := Subtype.ext (hg_eq M hM x hxM)
        rw [h1, AlgEquiv.apply_symm_apply]
      map_mul' := fun x y ↦ by
        let M := IntermediateField.adjoin F (({x, y} : Finset E) : Set E)
        have hM := hfin_adj {x, y}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hyM : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM x hxM, hf_eq M hM y hyM, hf_eq M hM (x * y) (mul_mem hxM hyM)]
        exact congrArg Subtype.val (map_mul (σM M hM) ⟨x, hxM⟩ ⟨y, hyM⟩)
      map_add' := fun x y ↦ by
        let M := IntermediateField.adjoin F (({x, y} : Finset E) : Set E)
        have hM := hfin_adj {x, y}
        have hxM : x ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        have hyM : y ∈ M := IntermediateField.subset_adjoin F _ (by simp)
        rw [hf_eq M hM x hxM, hf_eq M hM y hyM, hf_eq M hM (x + y) (add_mem hxM hyM)]
        exact congrArg Subtype.val (map_add (σM M hM) ⟨x, hxM⟩ ⟨y, hyM⟩)
      commutes' := fun c ↦ by
        let M := IntermediateField.adjoin F ((∅ : Finset E) : Set E)
        have hM := hfin_adj ∅
        rw [hf_eq M hM (algebraMap F E c) (M.algebraMap_mem c)]
        exact congrArg Subtype.val ((σM M hM).commutes c) },
    fun M hM x ↦ hf_eq M hM x.1 x.2⟩

/-- Surjectivity of `inertiaPairingHom F E` in an abelian pro-`p'` Galois extension `E/F` with
`G^i(E/F) = ⊤` and `𝓀[F] → 𝓀[E]` surjective. -/
private theorem tame_abelian_inertiaPairingHom_surjective
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E])) :
    Function.Surjective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
  have hM_bij : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      Function.Bijective (fun σ : M ≃ₐ[F] M ↦
        inertiaPairingHom F M ⟨σ,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) σ⟩) := by
    intro M _
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    exact (tame_finite_galois_core (F := F) (E := M)
      (inertiaGroup_eq_top_of_normal_subextension hGi M)
      (coprime_finrank_of_isProPPrimeGroup hcomm hp' M)).2.2.2.1
  intro χ
  have hexM : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      ∃ σ : M ≃ₐ[F] M,
        inertiaPairingHom F M ⟨σ,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) σ⟩ =
          pullbackChar hres_surj χ M := fun M _ ↦ (hM_bij M).2 (pullbackChar hres_surj χ M)
  have hchoice : ∃ σM : ∀ (M : IntermediateField F E), FiniteDimensional F M → (M ≃ₐ[F] M),
      ∀ (M : IntermediateField F E) (hM : FiniteDimensional F M),
        letI := ValuativeRel.comap (algebraMap M E)
        haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
        haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
        inertiaPairingHom F M ⟨σM M hM,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) _⟩ =
          pullbackChar hres_surj χ M :=
    ⟨fun M hM ↦ (@hexM M hM).choose, fun M hM ↦ (@hexM M hM).choose_spec⟩
  obtain ⟨σM, hσM⟩ := hchoice
  have hcompat : ∀ (M₁ M₂ : IntermediateField F E) (h1 : FiniteDimensional F M₁)
      (h2 : FiniteDimensional F M₂) (hle : M₁ ≤ M₂) (x : M₁),
      (σM M₂ h2 ⟨x.1, hle x.2⟩).1 = (σM M₁ h1 x).1 := by
    intro M₁ M₂ h1 h2 hle
    have : IsGalois F M₁ := isGalois_intermediateField_of_comm hcomm M₁
    have : IsGalois F M₂ := isGalois_intermediateField_of_comm hcomm M₂
    let : Algebra M₁ M₂ := RingHom.toAlgebra (IntermediateField.inclusion hle)
    have : IsScalarTower F M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let res : M₁ ≃ₐ[F] M₁ := AlgEquiv.restrictNormalHom M₁ (σM M₂ h2)
    have hres_eq : res = σM M₁ h1 := by
      let := ValuativeRel.comap (algebraMap M₁ E)
      let := ValuativeRel.comap (algebraMap M₂ E)
      have : ValuativeExtension F M₁ := valuativeExtension_of_intermediateField M₁
      have : ValuativeExtension F M₂ := valuativeExtension_of_intermediateField M₂
      have : ValuativeExtension M₁ E := ValuativeExtension.of_comap M₁ E
      have : ValuativeExtension M₂ E := ValuativeExtension.of_comap M₂ E
      apply (hM_bij M₁).1
      dsimp only
      rw [hσM M₁ h1]
      refine MonoidHom.ext fun q ↦ Units.ext ?_
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := M₁) γ.1
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
      let a₁ : M₁ˣ := Units.mk0 a ha0
      let a₂ : M₂ˣ := Units.mk0 ⟨a.1, hle a.2⟩
        (fun h0 ↦ ha0 (Subtype.ext (congrArg (fun z : M₂ ↦ (z : E)) h0)))
      have haE : (a.1 : E) ≠ 0 := fun h0 ↦ ha0 (Subtype.ext h0)
      have hγ_eq : γ = Units.mk0 (ValuativeRel.valuation M₁ a₁)
          ((Valuation.ne_zero_iff _).mpr a₁.ne_zero) := Units.ext ha.symm
      rw [hγ_eq]
      apply (algebraMap 𝓀[M₁] 𝓀[E]).injective
      have hL := algebraMap_inertiaPairingHom_congr M₁ M₂ res (σM M₂ h2)
        (mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M₁) res)
        (mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M₂) _)
        a₁ a₂ rfl
        (congrArg Subtype.val (AlgEquiv.restrictNormal_commutes (σM M₂ h2) M₁ a₁.1))
      rw [hL, hσM M₂ h2, algebraMap_pullbackChar_apply hres_surj χ M₂ a₂ haE,
        algebraMap_pullbackChar_apply hres_surj χ M₁ a₁ haE]
      rfl
    intro x
    have hrc := AlgEquiv.restrictNormal_commutes (σM M₂ h2) M₁ x
    have h1 : (res x).1 = (σM M₁ h1 x).1 := congrArg (fun f : M₁ ≃ₐ[F] M₁ ↦ (f x).1) hres_eq
    exact (congrArg Subtype.val hrc).symm.trans h1
  obtain ⟨σ, hσ_eq⟩ := glueAlgEquiv σM hcompat
  refine ⟨σ, MonoidHom.ext fun q ↦ Units.ext ?_⟩
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := E) γ.1
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
  let M : IntermediateField F E := IntermediateField.adjoin F ({a} : Set E)
  have hM : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
  have haM : a ∈ M := IntermediateField.subset_adjoin F ({a} : Set E) rfl
  let := ValuativeRel.comap (algebraMap M E)
  have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
  have : ValuativeExtension M E := ValuativeExtension.of_comap M E
  let aE : Eˣ := Units.mk0 a ha0
  let aM : Mˣ := Units.mk0 ⟨a, haM⟩ (fun h0 ↦ ha0 (congrArg Subtype.val h0))
  have hγ_eq : γ = Units.mk0 (ValuativeRel.valuation E aE)
      ((Valuation.ne_zero_iff _).mpr aE.ne_zero) := Units.ext ha.symm
  rw [hγ_eq, inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE]
  have hσa : σ a = (σM M hM ⟨a, haM⟩).1 := hσ_eq M hM ⟨a, haM⟩
  have h1 := congrArg (fun g : valueGroupQuotient F M →* 𝓀[M]ˣ ↦
    algebraMap 𝓀[M] 𝓀[E] (g (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M aM)
      ((Valuation.ne_zero_iff _).mpr aM.ne_zero))) : 𝓀[M])) (hσM M hM)
  rw [inertiaPairingHom_apply_valuation] at h1
  have hLHS : algebraMap 𝓀[M] 𝓀[E] ((residueFieldEquivOfValuativeRel M)
      (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation M).valuationSubring
        ⟨σM M hM,
          mem_inertiaGroup_of_eq_top (inertiaGroup_eq_top_of_normal_subextension hGi M) _⟩
        aM : IsLocalRing.ResidueField (ValuativeRel.valuation M).valuationSubring)) =
      (residueFieldEquivOfValuativeRel E)
      (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation E).valuationSubring
        ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE :
        IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) := by
    change IsLocalRing.residue (ValuativeRel.valuation E).integer
        ⟨((σM M hM aM.1 / aM.1 : M) : E), _⟩ =
      IsLocalRing.residue (ValuativeRel.valuation E).integer ⟨σ aE.1 / aE.1, _⟩
    congr 1
    exact Subtype.ext (by change (σM M hM ⟨a, haM⟩).1 / a = σ a / a; rw [hσa])
  have hRHS := algebraMap_pullbackChar_apply hres_surj χ M aM ha0
  exact hLHS.symm.trans (h1.trans hRHS)

/-- Arbitrary-degree core of **Kuhlmann, Theorem 7.19** on an abstract abelian pro-`p'` Galois
extension `E/F` with `G^i(E/F) = ⊤`. -/
theorem tame_abelian_galois_properties
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E)) :
    Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) ∧
    ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F]) (valueGroupQuotient F E) ∧
    Function.Surjective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
  let p := ringExpChar 𝓀[F]
  have hM_core : ∀ (M : IntermediateField F E) [FiniteDimensional F M],
      letI := ValuativeRel.comap (algebraMap M E)
      haveI : ValuativeExtension F M := valuativeExtension_of_intermediateField M
      haveI : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
      inertiaDeg F M = 1 ∧ ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F M) := by
    intro M _
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    obtain ⟨_, h2, h3, _, _⟩ := tame_finite_galois_core (F := F) (E := M)
      (inertiaGroup_eq_top_of_normal_subextension hGi M)
      (coprime_finrank_of_isProPPrimeGroup hcomm hp' M)
    exact ⟨h2, h3⟩
  have hres_surj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hresM : Function.Surjective (algebraMap 𝓀[F] 𝓀[M]) :=
      inertiaDeg_eq_one_iff.mp (hM_core M).1
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hx_intM : (⟨x, hxM⟩ : M) ∈ (ValuativeRel.valuation M).integer := by
      rw [Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation M),
        ← (ValuativeRel.valuation M).vle_iff_le, ValuativeRel.comap_vle_iff]
      exact (ValuativeRel.valuation E).vle_iff_le.mpr
        (by simpa [Valuation.mem_integer_iff] using hx)
    obtain ⟨c, hc⟩ := hresM (IsLocalRing.residue _ ⟨⟨x, hxM⟩, hx_intM⟩)
    refine ⟨c, ?_⟩
    have hmap := congrArg (algebraMap 𝓀[M] 𝓀[E]) hc
    rw [← IsScalarTower.algebraMap_apply 𝓀[F] 𝓀[M] 𝓀[E]] at hmap
    exact hmap
  have hv_p' : ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F E) := by
    intro q
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := E)
      (γ : ValuativeRel.ValueGroupWithZero E)
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact γ.ne_zero hx.symm
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    let := ValuativeRel.comap (algebraMap M E)
    have : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hxM0 : (⟨x, hxM⟩ : M) ≠ 0 := fun h0 ↦ hx0 (congrArg Subtype.val h0)
    let γM : (ValuativeRel.ValueGroupWithZero M)ˣ :=
      Units.mk0 (ValuativeRel.valuation M ⟨x, hxM⟩) ((Valuation.ne_zero_iff _).mpr hxM0)
    obtain ⟨m, hm_pos, hm_cop, hm_pow⟩ := (hM_core M).2 (QuotientGroup.mk γM)
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm_pow ⊢
    obtain ⟨u, hu⟩ := hm_pow
    refine ⟨u, Units.ext ?_⟩
    have h1 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero M)ˣ ↦
      mapValueGroupWithZero M E (z : ValuativeRel.ValueGroupWithZero M)) hu
    change mapValueGroupWithZero M E (mapValueGroupWithZero F M u.1) =
      mapValueGroupWithZero M E ((ValuativeRel.valuation M ⟨x, hxM⟩) ^ m) at h1
    have hcomp : mapValueGroupWithZero M E (mapValueGroupWithZero F M u.1) =
        mapValueGroupWithZero F E u.1 :=
      congrArg (fun f : _ →*₀ _ ↦ f u.1) (mapValueGroupWithZero_comp (K := F) (F := M) (L := E))
    rw [hcomp, map_pow, mapValueGroupWithZero_valuation (A := M) (B := E)] at h1
    simpa [hx] using h1
  exact ⟨hres_surj, hv_p', tame_abelian_inertiaPairingHom_surjective hcomm hGi hp' hres_surj⟩

end AbelianTameCore

end ValuativeExtension
