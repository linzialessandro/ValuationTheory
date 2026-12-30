/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteSylow
public import ValuationTheory.Ramification.Absolute
public import ValuationTheory.Tame.RamificationFieldComplements

/-!
# Continuity of the absolute inertia Galois isomorphism

Proves Krull-topology continuity helpers for Galois group isomorphisms and upgrades
`ValuativeExtension.absoluteInertiaFieldGalEquiv` to a `ContinuousMulEquiv`
`Gal(K^i / K) ≃ₜ* Gal(𝓀[K̃] / 𝓀[K])`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.3 Thm. 7.27(b) & §13.8 Lemma 13.29.
-/

@[expose] public section

namespace ValuativeRel

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K
local notation "Kˢᵉᵖ" => separableClosure K (AlgebraicClosure K)

section KrullHelpers

/-- An `AlgEquiv` between algebraic extensions induces a `ContinuousMulEquiv` on Galois groups
for the Krull topology. (Kuhlmann, Lemma 13.29) -/
noncomputable def autCongrContinuous {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] [Algebra.IsAlgebraic F E₁] [Algebra.IsAlgebraic F E₂]
    (e : E₁ ≃ₐ[F] E₂) : (E₁ ≃ₐ[F] E₁) ≃ₜ* (E₂ ≃ₐ[F] E₂) where
  toMulEquiv := AlgEquiv.autCongr e
  continuous_toFun := by
    change Continuous (AlgEquiv.autCongr e).toMonoidHom
    apply continuous_of_continuousAt_one (AlgEquiv.autCongr e).toMonoidHom (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨M, hM_fin, hMU⟩ := hU
    let M' : IntermediateField F E₁ := M.map e.symm.toAlgHom
    have hM'_fin : FiniteDimensional F M' :=
      (M.equivMap e.symm.toAlgHom).toLinearEquiv.finiteDimensional
    rw [mem_nhds_iff]
    refine ⟨(M'.fixingSubgroup : Set (E₁ ≃ₐ[F] E₁)), ?_,
      IntermediateField.fixingSubgroup_isOpen M', Subgroup.one_mem _⟩
    intro σ hσ
    apply hMU
    change AlgEquiv.autCongr e σ ∈ M.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxM
    have hfix : σ (e.symm x) = e.symm x :=
      (IntermediateField.mem_fixingSubgroup_iff M' σ).mp hσ (e.symm x) ⟨x, hxM, rfl⟩
    change e (σ (e.symm x)) = x
    rw [hfix, e.apply_symm_apply]
  continuous_invFun := by
    change Continuous (AlgEquiv.autCongr e.symm).toMonoidHom
    apply continuous_of_continuousAt_one (AlgEquiv.autCongr e.symm).toMonoidHom
      (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨M, hM_fin, hMU⟩ := hU
    let M' : IntermediateField F E₂ := M.map e.toAlgHom
    have hM'_fin : FiniteDimensional F M' :=
      (M.equivMap e.toAlgHom).toLinearEquiv.finiteDimensional
    rw [mem_nhds_iff]
    refine ⟨(M'.fixingSubgroup : Set (E₂ ≃ₐ[F] E₂)), ?_,
      IntermediateField.fixingSubgroup_isOpen M', Subgroup.one_mem _⟩
    intro τ hτ
    apply hMU
    change AlgEquiv.autCongr e.symm τ ∈ M.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxM
    have hfix : τ (e x) = e x :=
      (IntermediateField.mem_fixingSubgroup_iff M' τ).mp hτ (e x) ⟨x, hxM, rfl⟩
    change e.symm (τ (e x)) = x
    rw [hfix, e.symm_apply_apply]

end KrullHelpers

section InertiaGalContinuous

variable [ValuativeRel K] [IsHenselian K]

/-- Any group homomorphism `Gal(E₁/F₁) →* Gal(E₂/F₂)` intertwined by a ring equivalence
`eE : E₁ ≃+* E₂` is continuous for the Krull topologies. (Kuhlmann, Lemma 13.29) -/
theorem continuous_gal_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    [Algebra.IsAlgebraic F₁ E₁]
    (eE : E₁ ≃+* E₂) (φ : (E₁ ≃ₐ[F₁] E₁) →* (E₂ ≃ₐ[F₂] E₂))
    (hφ : ∀ τ x, φ τ (eE x) = eE (τ x)) : Continuous φ := by
  apply continuous_of_continuousAt_one φ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hM_fin, hMU⟩ := hU
  have : FiniteDimensional F₂ M := hM_fin
  classical
  let b := Module.finBasis F₂ M
  let M' : IntermediateField F₁ E₁ :=
    IntermediateField.adjoin F₁ (Set.range fun i ↦ eE.symm (b i : E₂))
  have hM'_fin : FiniteDimensional F₁ M' :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F₁) x).isIntegral
  rw [mem_nhds_iff]
  refine ⟨(M'.fixingSubgroup : Set (E₁ ≃ₐ[F₁] E₁)), ?_,
    IntermediateField.fixingSubgroup_isOpen M', Subgroup.one_mem _⟩
  intro τ hτ
  apply hMU
  change φ τ ∈ M.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hxM
  have hspan : (⟨x, hxM⟩ : M) ∈ Submodule.span F₂ (Set.range b) := by rw [b.span_eq]; trivial
  suffices ∀ y ∈ Submodule.span F₂ (Set.range b), (φ τ) (y : E₂) = (y : E₂) from
    this ⟨x, hxM⟩ hspan
  intro y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    have hfix : τ (eE.symm (b i : E₂)) = eE.symm (b i : E₂) :=
      (IntermediateField.mem_fixingSubgroup_iff M' τ).mp hτ _
        (IntermediateField.subset_adjoin F₁ _ ⟨i, rfl⟩)
    calc (φ τ) (b i : E₂)
        = (φ τ) (eE (eE.symm (b i : E₂))) := by rw [eE.apply_symm_apply]
      _ = eE (τ (eE.symm (b i : E₂))) := hφ τ _
      _ = (b i : E₂) := by rw [hfix, eE.apply_symm_apply]
  · simp
  · intro u v _ _ hu hv
    change (φ τ) ((u : E₂) + (v : E₂)) = (u : E₂) + (v : E₂)
    rw [map_add, hu, hv]
  · intro c u _ hu
    have hc : ((c • u : M) : E₂) = algebraMap F₂ E₂ c * (u : E₂) := Algebra.smul_def c (u : E₂)
    rw [hc, map_mul, AlgEquiv.commutes, hu]

/-- Lift `σ : Gal(K^i / K)` to an element `g` of the decomposition subgroup of `K̃ / K`
whose reduction `residueAutHom K K̃ g` equals `absoluteInertiaFieldGalEquiv K σ`. -/
private theorem exists_decompositionSubgroup_lift_absoluteInertiaFieldGalEquiv
    (σ : absoluteInertiaField K ≃ₐ[K] absoluteInertiaField K) :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    ∃ g : (valuation K̃).valuationSubring.decompositionSubgroup K,
      (∀ x : absoluteInertiaField K, g.1 x.1 = (σ x).1) ∧
        ValuativeExtension.absoluteInertiaFieldGalEquiv K σ =
          ValuativeExtension.residueAutHom K K̃ g := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective
    (F := K) (K₁ := absoluteInertiaField K) (E := K̃) σ
  have hτ_mem : τ ∈ (valuation K̃).valuationSubring.decompositionSubgroup K := by
    have := IsHenselian.subsingleton_extensions (K := K) (L := K̃)
    have htop : (valuation K̃).valuationSubring.decompositionSubgroup K = ⊤ :=
      (ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top
        (A := (valuation K).valuationSubring) (B := (valuation K̃).valuationSubring)
        (by exact (extensionsEquivLyingOver K K̃ (defaultExtension K)).2)).mp
        ((extensionsEquivLyingOver K K̃).subsingleton_congr.mp inferInstance)
    rw [htop]; exact Subgroup.mem_top τ
  let g : (valuation K̃).valuationSubring.decompositionSubgroup K := ⟨τ, hτ_mem⟩
  have hτ_apply : ∀ x : absoluteInertiaField K, g.1 x.1 = (σ x).1 := fun x ↦ by
    have hcomm := AlgEquiv.restrictNormal_commutes τ (absoluteInertiaField K) x
    change ((AlgEquiv.restrictNormalHom (absoluteInertiaField K) τ) x : K̃) = τ x.1 at hcomm
    rw [hτ] at hcomm
    exact hcomm.symm
  refine ⟨g, hτ_apply, ?_⟩
  apply (ValuativeExtension.absoluteInertiaFieldGalEquiv K).symm.injective
  rw [MulEquiv.symm_apply_apply]
  dsimp only [ValuativeExtension.absoluteInertiaFieldGalEquiv,
    ValuativeExtension.inertiaFieldGalEquiv]
  simp only [MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    ← ValuativeExtension.decompositionQuotientInertiaEquiv_mk, MulEquiv.symm_apply_apply]
  have : IsGalois (decompositionField K (L := K̃))
      (IntermediateField.extendScalars
        (decompositionField_le_inertiaField (K := K) (L := K̃))) :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField
      (K := K) (valuation K̃).valuationSubring
  ext x
  have hcomm := AlgEquiv.restrictNormal_commutes
    ((MulEquiv.subgroupCongr
      (ValuationSubring.fixingSubgroup_decompositionField
        (valuation K̃).valuationSubring (K := K)).symm).trans
      (decompositionField K (L := K̃)).fixingSubgroupEquiv g)
    (IntermediateField.extendScalars
      (decompositionField_le_inertiaField (K := K) (L := K̃))) ⟨x.1, x.2⟩
  exact (hτ_apply x).symm.trans hcomm.symm

/-- Continuity of `ValuativeExtension.absoluteInertiaFieldGalEquiv K` for the Krull topologies.
(Kuhlmann, Lemma 13.29) -/
theorem continuous_absoluteInertiaFieldGalEquiv :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    Continuous (ValuativeExtension.absoluteInertiaFieldGalEquiv K) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := absoluteInertiaFieldValuativeRel K
  have : ValuativeExtension K (absoluteInertiaField K) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have : ValuativeExtension (absoluteInertiaField K) K̃ := ValuativeExtension.of_comap _ _
  have hpi : IsPurelyInseparable 𝓀[absoluteInertiaField K] 𝓀[K̃] :=
    ValuativeExtension.isPurelyInseparable_residueField_inertiaField (K := K) (L := K̃)
  let q := ringExpChar 𝓀[absoluteInertiaField K]
  have : ExpChar 𝓀[K̃] q :=
    expChar_of_injective_ringHom (algebraMap 𝓀[absoluteInertiaField K] 𝓀[K̃]).injective q
  let e := ValuativeExtension.absoluteInertiaFieldGalEquiv K
  change Continuous e.toMonoidHom
  apply continuous_of_continuousAt_one e.toMonoidHom (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨M, hM_fin, hMU⟩ := hU
  classical
  let b := Module.finBasis 𝓀[K] M
  have hpow : ∀ i, ∃ (n : ℕ) (a : 𝒪[absoluteInertiaField K]),
      algebraMap 𝓀[absoluteInertiaField K] 𝓀[K̃] (IsLocalRing.residue _ a) =
        (b i : 𝓀[K̃]) ^ q ^ n := fun i ↦ by
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem 𝓀[absoluteInertiaField K] q (b i : 𝓀[K̃])
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    exact ⟨n, a, hy⟩
  choose n a ha using hpow
  let E : IntermediateField K (absoluteInertiaField K) :=
    IntermediateField.adjoin K (Set.range fun i ↦ (a i).1)
  have hE_fin : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  rw [mem_nhds_iff]
  refine ⟨(E.fixingSubgroup : Set (absoluteInertiaField K ≃ₐ[K] absoluteInertiaField K)), ?_,
    IntermediateField.fixingSubgroup_isOpen E, Subgroup.one_mem _⟩
  intro σ hσ
  apply hMU
  change e σ ∈ M.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  obtain ⟨g, hg_apply, hg_eq⟩ := exists_decompositionSubgroup_lift_absoluteInertiaFieldGalEquiv σ
  intro x hxM
  have hspan : (⟨x, hxM⟩ : M) ∈ Submodule.span 𝓀[K] (Set.range b) := by
    rw [b.span_eq]; trivial
  suffices ∀ y ∈ Submodule.span 𝓀[K] (Set.range b), (e σ) (y : 𝓀[K̃]) = (y : 𝓀[K̃]) from
    this ⟨x, hxM⟩ hspan
  intro y hy
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    have hσa : σ (a i).1 = (a i).1 :=
      (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ (a i).1
        (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
    have hfix_pow : (e σ) ((b i : 𝓀[K̃]) ^ q ^ n i) = (b i : 𝓀[K̃]) ^ q ^ n i := by
      rw [← ha i, hg_eq, IsLocalRing.ResidueField.algebraMap_residue,
        ValuativeExtension.residueAutHom_apply_residue]
      congr 1
      apply Subtype.ext
      change g.1 (a i).1.1 = (a i).1.1
      rw [hg_apply (a i).1, hσa]
    have hpow0 : ((e σ) (b i : 𝓀[K̃]) - (b i : 𝓀[K̃])) ^ q ^ n i = 0 := by
      rw [sub_pow_expChar_pow (p := q), ← map_pow, hfix_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow0)
  · simp
  · intro u v _ _ hu hv
    change (e σ) ((u : 𝓀[K̃]) + (v : 𝓀[K̃])) = (u : 𝓀[K̃]) + (v : 𝓀[K̃])
    rw [map_add, hu, hv]
  · intro c u _ hu
    have hc : ((c • u : M) : 𝓀[K̃]) = algebraMap 𝓀[K] 𝓀[K̃] c * (u : 𝓀[K̃]) := by
      simp [Algebra.smul_def]
    rw [hc, map_mul, AlgEquiv.commutes, hu]

/-- **Topological Galois group isomorphism for the absolute inertia field**
(`Gal(K^i / K) ≃ₜ* Gal(𝓀[K̃] / 𝓀[K])`), upgrading `absoluteInertiaFieldGalEquiv` to a
`ContinuousMulEquiv` for the Krull topologies. (Kuhlmann, Lemma 13.29) -/
noncomputable def absoluteInertiaFieldGalContinuousMulEquiv :
    letI := absoluteValuativeRel K
    haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
    (absoluteInertiaField K ≃ₐ[K] absoluteInertiaField K) ≃ₜ*
      (𝓀[K̃] ≃ₐ[𝓀[K]] 𝓀[K̃]) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  exact continuousMulEquiv_of_bijective
    (ValuativeExtension.absoluteInertiaFieldGalEquiv K).toMonoidHom
    (continuous_absoluteInertiaFieldGalEquiv (K := K))
    (ValuativeExtension.absoluteInertiaFieldGalEquiv K).bijective

end InertiaGalContinuous

end ValuativeRel
