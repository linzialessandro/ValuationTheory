/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.TameAbelian

/-!
# Intermediate fields of abelian tame Galois extensions (for Kuhlmann, Theorem 7.19)

This file proves `ValuativeExtension.tame_abelian_mem_fixingSubgroup_iff` and
`ValuativeExtension.tame_abelian_intermediate_finrank_eq_ramificationIdx`, and re-exports
`TameFinite` and `TameAbelian`.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section AbelianTameCore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- Abstract subextension correspondence for **Kuhlmann, Theorem 7.19**: in an abelian pro-`p'`
Galois extension `E/F` with `G^i(E/F) = ⊤`, an automorphism `σ ∈ Gal(E/F)` fixes `K'` iff
`inertiaPairingHom F E σ` vanishes on `vK' / vF`. -/
theorem tame_abelian_mem_fixingSubgroup_iff
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (K' : IntermediateField F E) (σ : E ≃ₐ[F] E) :
    letI := ValuativeRel.comap (algebraMap K' E)
    haveI : ValuativeExtension K' E := ValuativeExtension.of_comap K' E
    σ ∈ K'.fixingSubgroup ↔
      ∀ γ ∈ valueGroupSubgroup K' E,
        inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ (QuotientGroup.mk γ) = 1 := by
  let := ValuativeRel.comap (algebraMap K' E)
  have hK'E : ValuativeExtension K' E := ValuativeExtension.of_comap K' E
  constructor
  · intro hσ γ hγ
    obtain ⟨u, rfl⟩ := hγ
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := K') u.1
    have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
    have hcE0 : (c : E) ≠ 0 := fun h0 ↦ hc0 (Subtype.ext h0)
    have hσc : σ c.1 = c.1 := (IntermediateField.mem_fixingSubgroup_iff K' σ).mp hσ c.1 c.2
    have hγeq : Units.map (mapValueGroupWithZero K' E).toMonoidHom u =
        Units.mk0 (ValuativeRel.valuation E (Units.mk0 c.1 hcE0 : E))
          ((Valuation.ne_zero_iff _).mpr hcE0) := by
      apply Units.ext
      change mapValueGroupWithZero K' E u.1 = ValuativeRel.valuation E c.1
      rw [← hc, mapValueGroupWithZero_valuation]
      rfl
    rw [hγeq]
    apply Units.ext
    rw [inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩
      (Units.mk0 c.1 hcE0)]
    have hdiv : σ c.1 / c.1 = 1 := by rw [hσc, div_self hcE0]
    have hres : (ValuationSubring.ramificationPairingHom F
        (ValuativeRel.valuation E).valuationSubring ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩
        (Units.mk0 c.1 hcE0) :
        IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) = 1 := by
      change IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring
        ⟨σ c.1 / c.1, _⟩ = 1
      have hsub :
          (⟨σ c.1 / c.1, by simp [hdiv]⟩ : (ValuativeRel.valuation E).valuationSubring) = 1 :=
        Subtype.ext hdiv
      simp [hsub]
    rw [hres, map_one]
    rfl
  · intro hvanish
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxK'
    let M : IntermediateField F E := IntermediateField.adjoin F ({x} : Set E)
    have hMK' : M ≤ K' := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxK')
    have : FiniteDimensional F M :=
      IntermediateField.finiteDimensional_adjoin fun z _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
    have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
    let := ValuativeRel.comap (algebraMap M E)
    have hFM : ValuativeExtension F M := valuativeExtension_of_intermediateField M
    have hME : ValuativeExtension M E := ValuativeExtension.of_comap M E
    have hcopM := coprime_finrank_of_isProPPrimeGroup hcomm hp' M
    have hGiM := inertiaGroup_eq_top_of_normal_subextension hGi M
    have hinjM := (tame_finite_galois_core (F := F) (E := M) hGiM hcopM).2.2.2.1.1
    let σM : M ≃ₐ[F] M := AlgEquiv.restrictNormalHom M σ
    have hσM1 : σM = 1 := by
      apply hinjM
      refine MonoidHom.ext fun q ↦ Units.ext ?_
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := M) γ.1
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact γ.ne_zero ha.symm
      let aM : Mˣ := Units.mk0 a ha0
      let aE : Eˣ := Units.mk0 a.1 (fun h0 ↦ ha0 (Subtype.ext h0))
      have hγeq : γ = Units.mk0 (ValuativeRel.valuation M aM)
          ((Valuation.ne_zero_iff _).mpr aM.ne_zero) := Units.ext ha.symm
      rw [hγeq]
      have h1 : (inertiaPairingHom F M ⟨1, mem_inertiaGroup_of_eq_top hGiM 1⟩
          (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation M aM)
            ((Valuation.ne_zero_iff _).mpr aM.ne_zero))) : 𝓀[M]) = 1 := by
        have h1' : (⟨1, mem_inertiaGroup_of_eq_top hGiM 1⟩ :
            (ValuativeRel.valuation M).valuationSubring.inertiaGroup F) = 1 := rfl
        rw [h1', map_one]; rfl
      rw [h1]
      apply (algebraMap 𝓀[M] 𝓀[E]).injective
      rw [map_one]
      have hγK' : Units.mk0 (ValuativeRel.valuation E aE)
          ((Valuation.ne_zero_iff _).mpr aE.ne_zero) ∈ valueGroupSubgroup K' E := by
        let aK' : K' := ⟨a.1, hMK' a.2⟩
        have haK'0 : aK' ≠ 0 := fun h0 ↦ ha0 (Subtype.ext (congrArg (fun z : K' ↦ (z : E)) h0))
        refine ⟨Units.mk0 (ValuativeRel.valuation K' aK') ((Valuation.ne_zero_iff _).mpr haK'0),
          Units.ext ?_⟩
        change mapValueGroupWithZero K' E (ValuativeRel.valuation K' aK') = _
        rw [mapValueGroupWithZero_valuation]
        rfl
      have hv := congrArg Units.val (hvanish _ hγK')
      rw [inertiaPairingHom_apply_valuation F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE] at hv
      rw [inertiaPairingHom_apply_valuation F M ⟨σM, mem_inertiaGroup_of_eq_top hGiM σM⟩ aM]
      have hcomm_a : (σM aM.1).1 = σ aM.1.1 := AlgEquiv.restrictNormal_commutes σ M aM.1
      have hres_eq : algebraMap 𝓀[M] 𝓀[E] ((residueFieldEquivOfValuativeRel M)
          (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation M).valuationSubring
            ⟨σM, mem_inertiaGroup_of_eq_top hGiM σM⟩ aM :
            IsLocalRing.ResidueField (ValuativeRel.valuation M).valuationSubring)) =
          (residueFieldEquivOfValuativeRel E)
          (ValuationSubring.ramificationPairingHom F (ValuativeRel.valuation E).valuationSubring
            ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ aE :
            IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) := by
        change IsLocalRing.residue (ValuativeRel.valuation E).integer
            ⟨((σM aM.1 / aM.1 : M) : E), _⟩ =
          IsLocalRing.residue (ValuativeRel.valuation E).integer ⟨σ aE.1 / aE.1, _⟩
        congr 1
        exact Subtype.ext (by change (σM aM.1).1 / aM.1.1 = σ aM.1.1 / aM.1.1; rw [hcomm_a])
      exact hres_eq.trans hv
    have hxM : x ∈ M := IntermediateField.subset_adjoin F ({x} : Set E) rfl
    have hrc := AlgEquiv.restrictNormal_commutes σ M ⟨x, hxM⟩
    change σ (algebraMap M E ⟨x, hxM⟩) = x
    rw [← hrc, show σ.restrictNormal M = σM from rfl, hσM1]
    rfl

/-- In an abelian pro-`p'` Galois extension `E/F` with `G^i(E/F) = ⊤`, for any intermediate fields
`F ≤ K₀ ≤ K₁ ≤ E` with `K₁ / K₀` finite, `[K₁ : K₀] = ramificationIdx K₀ K₁` and
`inertiaDeg K₀ K₁ = 1`. -/
theorem tame_abelian_intermediate_finrank_eq_ramificationIdx
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) (E ≃ₐ[F] E))
    (K₀ : IntermediateField F E) (K₁ : IntermediateField K₀ E) [FiniteDimensional K₀ K₁] :
    letI := ValuativeRel.comap (algebraMap K₀ E)
    letI := ValuativeRel.comap (algebraMap K₁ E)
    haveI : ValuativeExtension K₀ E := ValuativeExtension.of_comap K₀ E
    haveI : ValuativeExtension K₀ K₁ := valuativeExtension_of_intermediateField K₁
    Module.finrank K₀ K₁ = ramificationIdx K₀ K₁ ∧ inertiaDeg K₀ K₁ = 1 := by
  let := ValuativeRel.comap (algebraMap K₀ E)
  let := ValuativeRel.comap (algebraMap K₁ E)
  have hFK₀ : ValuativeExtension F K₀ := valuativeExtension_of_intermediateField K₀
  have hK₀E : ValuativeExtension K₀ E := ValuativeExtension.of_comap K₀ E
  have hK₀K₁ : ValuativeExtension K₀ K₁ := valuativeExtension_of_intermediateField K₁
  have hchar : ringExpChar 𝓀[K₀] = ringExpChar 𝓀[F] := by
    have : ExpChar 𝓀[K₀] (ringExpChar 𝓀[F]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[K₀]).injective (ringExpChar 𝓀[F])
    exact ringExpChar.eq 𝓀[K₀] (ringExpChar 𝓀[F])
  have hcomm0 : IsMulCommutative (E ≃ₐ[K₀] E) := by
    constructor; constructor
    intro σ τ
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact Subtype.ext (hcomm.is_comm.comm _ _)
  have hp'0 : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K₀]) (E ≃ₐ[K₀] E) := by
    rw [hchar]
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    have hsub : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[F]) K₀.fixingSubgroup := by
      intro N _ hNopen
      obtain ⟨U, hUopen, hUN⟩ := isOpen_induced_iff.mp hNopen
      have h1U : (1 : E ≃ₐ[F] E) ∈ U := by
        have h1 : (1 : K₀.fixingSubgroup) ∈ Subtype.val ⁻¹' U := by rw [hUN]; exact one_mem N
        exact h1
      obtain ⟨M, hMU⟩ :=
        (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois (k := F) (K := E) U).mp
          (hUopen.mem_nhds h1U)
      have hMopen : IsOpen (M.fixingSubgroup : Set (E ≃ₐ[F] E)) :=
        ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M.1).mpr
          ⟨inferInstance, inferInstance⟩).1
      have hMnorm : M.fixingSubgroup.Normal :=
        ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M.1).mpr
          ⟨inferInstance, inferInstance⟩).2
      have hleN : M.fixingSubgroup.subgroupOf K₀.fixingSubgroup ≤ N := fun g hg ↦ by
        have hgU : g ∈ Subtype.val ⁻¹' U := hMU hg
        rwa [hUN] at hgU
      have hqM := hp' M.fixingSubgroup hMopen
      let φ : K₀.fixingSubgroup →* ((E ≃ₐ[F] E) ⧸ M.fixingSubgroup) :=
        (QuotientGroup.mk' M.fixingSubgroup).comp K₀.fixingSubgroup.subtype
      have hker : φ.ker = M.fixingSubgroup.subgroupOf K₀.fixingSubgroup := by
        ext g
        simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          Subgroup.coe_subtype, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      have hq1 : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F])
          (K₀.fixingSubgroup ⧸ M.fixingSubgroup.subgroupOf K₀.fixingSubgroup) :=
        (hqM.to_subgroup φ.range).of_equiv
          ((QuotientGroup.quotientMulEquivOfEq hker).symm.trans
            (QuotientGroup.quotientKerEquivRange φ)).symm
      let ψ : (K₀.fixingSubgroup ⧸ M.fixingSubgroup.subgroupOf K₀.fixingSubgroup) →*
          (K₀.fixingSubgroup ⧸ N) :=
        QuotientGroup.map _ N (MonoidHom.id _) hleN
      exact hq1.of_surjective (φ := ψ) fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk g, rfl⟩
    exact hsub.of_continuousMulEquiv e
  have hGi0 : ValuativeRel.inertiaGroup K₀ (L := E) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    change σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup K₀
    rw [ValuationSubring.mem_inertiaGroup_iff]
    intro x hx
    let e := ValuativeRel.fixingSubgroupEquivContinuous K₀
    exact (ValuationSubring.mem_inertiaGroup_iff.mp
      (mem_inertiaGroup_of_eq_top hGi (e.symm σ).1)) x hx
  have hgalK₁ : IsGalois K₀ K₁ := isGalois_intermediateField_of_comm hcomm0 K₁
  have hcopK₁ : Nat.Coprime (Module.finrank K₀ K₁) (ringExpChar 𝓀[K₀]) :=
    coprime_finrank_of_isProPPrimeGroup hcomm0 hp'0 K₁
  have hGiK₁ : ValuativeRel.inertiaGroup K₀ (L := K₁) = ⊤ :=
    inertiaGroup_eq_top_of_normal_subextension hGi0 K₁
  obtain ⟨h1, h2, _, _, _⟩ := tame_finite_galois_core (F := K₀) (E := K₁) hGiK₁ hcopK₁
  exact ⟨h1, h2⟩

end AbelianTameCore

end ValuativeExtension
