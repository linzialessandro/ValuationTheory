/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Ramification.InertiaDegree
public import ValuationTheory.Ramification.ProPGroup
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Value groups of `p`-extensions and purely inseparable extensions (Kuhlmann, Lemma 7.15)

This file establishes Krull-topology subgroup continuity and proves **Kuhlmann, Lemma 7.15**:

* `ValuativeRel.fixingSubgroupEquivContinuous` : for an algebraic extension `L/K` and an
  intermediate field `E`, `E.fixingSubgroup ≃ₜ* (L ≃ₐ[E] L)` as topological groups.
* `ValuativeRel.IsProPGroup.of_intermediateField` : if `Gal(L/K)` is pro-`p`, then `Gal(L/E)` is
  pro-`p` for every intermediate field `E`.
* `ValuativeRel.subsingleton_of_isProPGroup_one` : a pro-`1` Galois group is trivial.
* `ValuativeExtension.valueGroupSubgroup K L` : the image of `(ValueGroupWithZero K)ˣ` inside
  `(ValueGroupWithZero L)ˣ` under `mapValueGroupWithZero K L`.
* `ValuativeExtension.isPGroup_valueGroupQuotient_of_isProPGroup` and
  `ValuativeExtension.isPGroup_valueGroupQuotient_of_isPurelyInseparable`
  (**Kuhlmann, Lemma 7.15**): for a Galois `p`-extension or purely inseparable extension
  `(K₁/K₀, v)`, the value-group quotient `vK₁ / vK₀` is a `p`-group.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Lemma 7.15.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeRel

section KrullSubgroup

/-- For an algebraic extension `L/K` and an intermediate field `E`, the canonical group isomorphism
`E.fixingSubgroup ≃* (L ≃ₐ[E] L)` is a homeomorphism for the Krull topologies. -/
noncomputable def fixingSubgroupEquivContinuous {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (E : IntermediateField K L) :
    E.fixingSubgroup ≃ₜ* (L ≃ₐ[E] L) where
  toMulEquiv := E.fixingSubgroupEquiv
  continuous_toFun := by
    change Continuous E.fixingSubgroupEquiv.toMonoidHom
    apply continuous_of_continuousAt_one E.fixingSubgroupEquiv.toMonoidHom (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨F, hF_fin, hFU⟩ := hU
    classical
    let b := Module.finBasis E F
    let S : Set L := Set.range (fun i ↦ (b i : L))
    have hS_fin : S.Finite := Set.finite_range _
    let M : IntermediateField K L := IntermediateField.adjoin K S
    have hM_fin : FiniteDimensional K M :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hM_open : IsOpen (M.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
      IntermediateField.fixingSubgroup_isOpen M
    rw [mem_nhds_iff]
    refine ⟨Subtype.val ⁻¹' (M.fixingSubgroup : Set (L ≃ₐ[K] L)), ?_,
      hM_open.preimage continuous_subtype_val, M.fixingSubgroup.one_mem⟩
    intro σ hσ
    apply hFU
    change E.fixingSubgroupEquiv σ ∈ F.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxF
    have hspan : (⟨x, hxF⟩ : F) ∈ Submodule.span E (Set.range b) := by
      rw [b.span_eq]
      trivial
    have hfix_sub : ∀ y ∈ Submodule.span E (Set.range b),
        (E.fixingSubgroupEquiv σ) (y : L) = (y : L) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        change σ.1 (b i : L) = (b i : L)
        exact (IntermediateField.mem_fixingSubgroup_iff M σ.1).mp hσ (b i : L)
          (IntermediateField.subset_adjoin K S ⟨i, rfl⟩)
      · simp
      · intro u v _ _ hu hv
        change (E.fixingSubgroupEquiv σ) ((u : L) + (v : L)) = (u : L) + (v : L)
        rw [map_add, hu, hv]
      · intro c u _ hu
        change (E.fixingSubgroupEquiv σ) ((c : L) * (u : L)) = (c : L) * (u : L)
        rw [map_mul, hu]
        congr 1
        exact (IntermediateField.mem_fixingSubgroup_iff E σ.1).mp σ.2 c.1 c.2
    exact hfix_sub ⟨x, hxF⟩ hspan
  continuous_invFun := by
    change Continuous E.fixingSubgroupEquiv.symm.toMonoidHom
    apply continuous_of_continuousAt_one E.fixingSubgroupEquiv.symm.toMonoidHom
      (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, nhds_induced] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    rw [OneMemClass.coe_one, krullTopology_mem_nhds_one_iff] at hV
    obtain ⟨M, hM_fin, hMV⟩ := hV
    classical
    let b := Module.finBasis K M
    let S : Set L := Set.range (fun i ↦ (b i : L))
    have hS_fin : S.Finite := Set.finite_range _
    let F : IntermediateField E L := IntermediateField.adjoin E S
    have hF_fin : FiniteDimensional E F :=
      IntermediateField.finiteDimensional_adjoin fun x _ ↦
        (Algebra.IsAlgebraic.isAlgebraic (R := E) x).isIntegral
    have hF_open : IsOpen (F.fixingSubgroup : Set (L ≃ₐ[E] L)) :=
      IntermediateField.fixingSubgroup_isOpen F
    rw [mem_nhds_iff]
    refine ⟨(F.fixingSubgroup : Set (L ≃ₐ[E] L)), ?_, hF_open, Subgroup.one_mem _⟩
    intro τ hτ
    apply hVU
    apply hMV
    change (E.fixingSubgroupEquiv.symm τ).1 ∈ M.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hxM
    have hspan : (⟨x, hxM⟩ : M) ∈ Submodule.span K (Set.range b) := by
      rw [b.span_eq]
      trivial
    have hfix_sub : ∀ y ∈ Submodule.span K (Set.range b),
        (E.fixingSubgroupEquiv.symm τ).1 (y : L) = (y : L) := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        rw [congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) (b i : L)]
        exact (IntermediateField.mem_fixingSubgroup_iff F τ).mp hτ (b i : L)
          (IntermediateField.subset_adjoin E S ⟨i, rfl⟩)
      · simp
      · intro u v _ _ hu hv
        change (E.fixingSubgroupEquiv.symm τ).1 ((u : L) + (v : L)) = (u : L) + (v : L)
        rw [map_add, hu, hv]
      · intro c u _ hu
        have hc : ((c • u : M) : L) = algebraMap K L c * (u : L) := by
          simp [Algebra.smul_def]
        rw [hc, map_mul, AlgEquiv.commutes, hu]
    exact hfix_sub ⟨x, hxM⟩ hspan

/-- If `Gal(L/K)` is a pro-`p`-group and `E` is an intermediate field of a Galois extension `L/K`,
then `Gal(L/E)` is a pro-`p`-group. -/
theorem IsProPGroup.of_intermediateField {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {p : ℕ} (h : IsProPGroup p (L ≃ₐ[K] L)) (E : IntermediateField K L) :
    IsProPGroup p (L ≃ₐ[E] L) := by
  rw [isProPGroup_gal_iff_forall_finiteGalois] at h ⊢
  intro F hF_fin hF_gal
  classical
  let b := Module.finBasis E F
  let S : Set L := Set.range (fun i ↦ (b i : L))
  let M : IntermediateField K L :=
    IntermediateField.normalClosure K (IntermediateField.adjoin K S) L
  have hS_fin : FiniteDimensional K (IntermediateField.adjoin K S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hM_fin : FiniteDimensional K M := normalClosure.is_finiteDimensional K _ L
  have hM_gal : IsGalois K M := IsGalois.normalClosure K _ L
  have hpM : IsPGroup p (M ≃ₐ[K] M) := h M hM_fin hM_gal
  let φ : E.fixingSubgroup →* (M ≃ₐ[K] M) :=
    (AlgEquiv.restrictNormalHom M).comp E.fixingSubgroup.subtype
  have hIm : IsPGroup p φ.range := hpM.to_subgroup φ.range
  have hker_le : φ.ker ≤ ((AlgEquiv.restrictNormalHom F).comp
      E.fixingSubgroupEquiv.toMonoidHom).ker := by
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ ⊢
    ext x
    have hspan : x ∈ Submodule.span E (Set.range b) := by
      rw [b.span_eq]
      trivial
    suffices ∀ y ∈ Submodule.span E (Set.range b),
        ((AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ)) y : L) = (y : L) from
      this x hspan
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      have hcommF := AlgEquiv.restrictNormal_commutes (E.fixingSubgroupEquiv σ) F (b i)
      change ((AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ)) (b i) : L) = σ.1 (b i : L)
        at hcommF
      have hbiM : (b i : L) ∈ M := IntermediateField.le_normalClosure _
        (IntermediateField.subset_adjoin K S ⟨i, rfl⟩)
      have hcommM := AlgEquiv.restrictNormal_commutes σ.1 M ⟨(b i : L), hbiM⟩
      change ((AlgEquiv.restrictNormalHom M σ.1) ⟨(b i : L), hbiM⟩ : L) = σ.1 (b i : L) at hcommM
      have h1 : AlgEquiv.restrictNormalHom M σ.1 = 1 := hσ
      rw [h1] at hcommM
      exact hcommF.trans hcommM.symm
    · simp
    · intro u v _ _ hu hv
      have hadd : (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ) (u + v) : L) =
          (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ) u : L) +
          (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ) v : L) := by
        rw [map_add]
        rfl
      rw [hadd, hu, hv]
      rfl
    · intro c u _ hu
      have hsmul : (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ) (c • u) : L) =
          (c : L) * (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ) u : L) := by
        change (AlgEquiv.restrictNormalHom F (E.fixingSubgroupEquiv σ)
          (algebraMap E F c * u) : L) = _
        rw [map_mul, AlgEquiv.commutes]
        rfl
      rw [hsmul, hu]
      rfl
  let ψ : E.fixingSubgroup →* (F ≃ₐ[E] F) :=
    (AlgEquiv.restrictNormalHom F).comp E.fixingSubgroupEquiv.toMonoidHom
  have hψ_surj : Function.Surjective ψ :=
    (AlgEquiv.restrictNormalHom_surjective L).comp E.fixingSubgroupEquiv.surjective
  let qmap : (E.fixingSubgroup ⧸ φ.ker) →* (F ≃ₐ[E] F) :=
    QuotientGroup.lift φ.ker ψ hker_le
  have hq_surj : Function.Surjective qmap := fun y ↦ by
    obtain ⟨x, rfl⟩ := hψ_surj y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hIm_q : IsPGroup p (E.fixingSubgroup ⧸ φ.ker) :=
    hIm.of_equiv (QuotientGroup.quotientKerEquivRange φ).symm
  exact hIm_q.of_surjective qmap hq_surj

/-- If `Gal(L/K)` is a pro-`1`-group (for a Galois extension `L/K`), then `Gal(L/K)` is trivial. -/
theorem subsingleton_of_isProPGroup_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (h : IsProPGroup 1 (L ≃ₐ[K] L)) : Subsingleton (L ≃ₐ[K] L) := by
  refine ⟨fun σ τ ↦ ?_⟩
  ext x
  let E : IntermediateField K L :=
    IntermediateField.normalClosure K (IntermediateField.adjoin K ({x} : Set L)) L
  have hxE : x ∈ E := IntermediateField.le_normalClosure _
    (IntermediateField.mem_adjoin_simple_self K x)
  have hfin1 : FiniteDimensional K (IntermediateField.adjoin K ({x} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfin : FiniteDimensional K E := normalClosure.is_finiteDimensional K _ L
  have hgal : IsGalois K E := IsGalois.normalClosure K _ L
  have h1 : IsPGroup 1 (E ≃ₐ[K] E) := (isProPGroup_gal_iff_forall_finiteGalois.mp h) E hfin hgal
  have : Subsingleton (E ≃ₐ[K] E) := isPGroup_one_iff_subsingleton.mp h1
  have heq : AlgEquiv.restrictNormalHom E σ = AlgEquiv.restrictNormalHom E τ :=
    Subsingleton.elim _ _
  have hσ := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
  have hτ := AlgEquiv.restrictNormal_commutes τ E ⟨x, hxE⟩
  change ((AlgEquiv.restrictNormalHom E σ) ⟨x, hxE⟩ : L) = σ x at hσ
  change ((AlgEquiv.restrictNormalHom E τ) ⟨x, hxE⟩ : L) = τ x at hτ
  rw [← hσ, ← hτ, heq]

end KrullSubgroup

end ValuativeRel

namespace ValuativeExtension

section Lemma715

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- The image of `(ValueGroupWithZero K)ˣ` inside `(ValueGroupWithZero L)ˣ` under
`mapValueGroupWithZero K L`. Its index is `ramificationIdx K L`. -/
noncomputable abbrev valueGroupSubgroup (K L : Type*) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    Subgroup (ValuativeRel.ValueGroupWithZero L)ˣ :=
  (Units.map (mapValueGroupWithZero K L).toMonoidHom).range

private theorem valuation_units_mem_valueGroupSubgroup_iff {a : Lˣ} :
    Units.mk0 (ValuativeRel.valuation L (a : L))
        ((Valuation.ne_zero_iff _).mpr a.ne_zero) ∈ valueGroupSubgroup K L ↔
      ∃ c : K, ValuativeRel.valuation L (algebraMap K L c) = ValuativeRel.valuation L (a : L) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := K)
      (u : ValuativeRel.ValueGroupWithZero K)
    refine ⟨c, ?_⟩
    rw [← mapValueGroupWithZero_valuation (A := K) (B := L), hc]
    exact congrArg Units.val hu
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hc
      exact (Valuation.ne_zero_iff _).mpr a.ne_zero hc.symm
    refine ⟨Units.mk0 (ValuativeRel.valuation K c) ((Valuation.ne_zero_iff _).mpr hc0), ?_⟩
    apply Units.ext
    change mapValueGroupWithZero K L (ValuativeRel.valuation K c) = ValuativeRel.valuation L (a : L)
    rw [mapValueGroupWithZero_valuation]
    exact hc

/-- **Kuhlmann, Lemma 7.15** (Galois `p`-extension part): if `(K₁/K₀, v)` is a Galois extension
whose Galois group is a pro-`p`-group (for any `p : ℕ`), then the value-group quotient `vK₁ / vK₀`
is a `p`-group. -/
theorem isPGroup_valueGroupQuotient_of_isProPGroup [IsGalois K L] {p : ℕ}
    (hp : ValuativeRel.IsProPGroup p (L ≃ₐ[K] L)) :
    IsPGroup p ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) := by
  let Z := ValuativeRel.decompositionField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hZL : ValuativeExtension Z L := ValuativeExtension.of_comap Z L
  have himmZ : IsImmediate K Z := ValuativeRel.isImmediate_decompositionField (K := K) (L := L)
  have hpZ : ValuativeRel.IsProPGroup p (L ≃ₐ[Z] L) := hp.of_intermediateField Z
  have hsubZ : Subsingleton (ValuativeRel.extensions Z L) :=
    ValuativeRel.subsingleton_extensions_decompositionField (K := K) (L := L)
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := L)
    (γ : ValuativeRel.ValueGroupWithZero L)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact γ.ne_zero ha.symm
  let E : IntermediateField Z L :=
    IntermediateField.normalClosure Z (IntermediateField.adjoin Z ({a} : Set L)) L
  have haE : a ∈ E := IntermediateField.le_normalClosure _
    (IntermediateField.mem_adjoin_simple_self Z a)
  have hfin1 : FiniteDimensional Z (IntermediateField.adjoin Z ({a} : Set L)) :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := Z) a).isIntegral
  have hfinE : FiniteDimensional Z E := normalClosure.is_finiteDimensional Z _ L
  have hgalE : IsGalois Z E := IsGalois.normalClosure Z _ L
  have hpE : IsPGroup p (E ≃ₐ[Z] E) :=
    (ValuativeRel.isProPGroup_gal_iff_forall_finiteGalois.mp hpZ) E hfinE hgalE
  obtain ⟨k, hk_dvd⟩ := isPGroup_iff_card_dvd_pow.mp hpE
  obtain ⟨m, hm⟩ := hk_dvd
  have hval_aut : ∀ σ : E ≃ₐ[Z] E,
      ValuativeRel.valuation L (σ ⟨a, haE⟩ : L) = ValuativeRel.valuation L a := by
    intro σ
    let σL : L ≃ₐ[Z] L := σ.liftNormal L
    have hcomm : (σ ⟨a, haE⟩ : L) = σL a := (AlgEquiv.liftNormal_commutes σ L ⟨a, haE⟩).symm
    rw [hcomm]
    have hσL_d : σL ∈ (ValuativeRel.valuation L).valuationSubring.decompositionSubgroup Z := by
      rw [ValuativeRel.mem_decompositionSubgroup_iff]
      let w : ValuativeRel.extensions Z L :=
        ⟨inferInstance, ValuativeRel.mem_extensions.mpr inferInstance⟩
      exact congrArg Subtype.val (Subsingleton.elim (σL⁻¹ • w) w)
    have hunit : σL a / a ∈ (ValuativeRel.valuation L).valuationSubring ∧
        σL a / a ∉ (ValuativeRel.valuation L).valuationSubring.nonunits :=
      ⟨ValuationSubring.div_mem_of_mem_decompositionSubgroup hσL_d (Units.mk0 a ha0),
        ValuationSubring.div_notMem_nonunits_of_mem_decompositionSubgroup hσL_d (Units.mk0 a ha0)⟩
    have hle1 : ValuativeRel.valuation L (σL a / a) ≤ 1 := hunit.1
    have hge1 : ¬ ValuativeRel.valuation L (σL a / a) < 1 := by
      rw [← ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one]
      exact hunit.2
    have heq1 : ValuativeRel.valuation L (σL a / a) = 1 := le_antisymm hle1 (not_lt.mp hge1)
    rw [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr ha0)] at heq1
    exact heq1
  let N : Z := Algebra.norm Z (⟨a, haE⟩ : E)
  have hnorm_val : ValuativeRel.valuation L (algebraMap Z L N) =
      (ValuativeRel.valuation L a) ^ Nat.card (E ≃ₐ[Z] E) := by
    have hnorm_eq : algebraMap Z E N = ∏ σ : E ≃ₐ[Z] E, σ ⟨a, haE⟩ :=
      Algebra.norm_eq_prod_automorphisms (K := Z) (L := E) (⟨a, haE⟩ : E)
    have hnorm_L : algebraMap Z L N = ∏ σ : E ≃ₐ[Z] E, (σ ⟨a, haE⟩ : L) := by
      have h1 := congrArg E.val hnorm_eq
      simpa [map_prod] using h1
    rw [hnorm_L, map_prod]
    simp_rw [hval_aut, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  obtain ⟨γK, hγK⟩ := himmZ.1 (ValuativeRel.valuation Z (N ^ m))
  obtain ⟨c, rfl⟩ := ValuativeRel.valuation_surjective (K := K) γK
  have hc_val : ValuativeRel.valuation L (algebraMap K L c) =
      (ValuativeRel.valuation L a) ^ (p ^ k) := by
    have h1 := congrArg (mapValueGroupWithZero Z L) hγK
    rw [mapValueGroupWithZero_valuation (A := K) (B := Z),
      mapValueGroupWithZero_valuation (A := Z) (B := L),
      mapValueGroupWithZero_valuation (A := Z) (B := L),
      ← IsScalarTower.algebraMap_apply K Z L, map_pow, map_pow, hnorm_val, ← pow_mul, ← hm] at h1
    exact h1
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hγ_eq : γ ^ p ^ k = Units.mk0 (ValuativeRel.valuation L (a ^ p ^ k))
      ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ ha0)) := by
    apply Units.ext
    simp [map_pow, ha]
  rw [hγ_eq]
  exact (valuation_units_mem_valueGroupSubgroup_iff (K := K) (a := (Units.mk0 a ha0) ^ p ^ k)).mpr
    ⟨c, by simpa [map_pow] using hc_val⟩

/-- **Kuhlmann, Lemma 7.15** (purely inseparable part, in terms of `ExpChar K p`): if `L/K` is
purely inseparable and `ExpChar K p`, then the value-group quotient `vL / vK` is a `p`-group. -/
theorem isPGroup_valueGroupQuotient_of_isPurelyInseparable [IsPurelyInseparable K L]
    (p : ℕ) [ExpChar K p] :
    IsPGroup p ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := L)
    (γ : ValuativeRel.ValueGroupWithZero L)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact γ.ne_zero ha.symm
  obtain ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p a
  refine ⟨n, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  have hγ_eq : γ ^ p ^ n = Units.mk0 (ValuativeRel.valuation L (a ^ p ^ n))
      ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ ha0)) := by
    apply Units.ext
    simp [map_pow, ha]
  rw [hγ_eq]
  exact (valuation_units_mem_valueGroupSubgroup_iff (K := K) (a := (Units.mk0 a ha0) ^ p ^ n)).mpr
    ⟨c, by simpa using congrArg (ValuativeRel.valuation L) hc⟩

/-- **Kuhlmann, Lemma 7.15** (purely inseparable part, for the residue characteristic exponent
`ringExpChar 𝓀[K]`): if `L/K` is purely inseparable, then `vL / vK` is a `(ringExpChar 𝓀[K])`-group.
-/
theorem isPGroup_valueGroupQuotient_of_isPurelyInseparable_residueExpChar
    [IsPurelyInseparable K L] :
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) := by
  have hExpK : ExpChar K (ringExpChar K) := inferInstance
  generalize hpdef : ringExpChar K = p at hExpK
  cases hExpK with
  | zero =>
    have h1 : IsPGroup 1 ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) :=
      isPGroup_valueGroupQuotient_of_isPurelyInseparable (K := K) (L := L) 1
    have : Subsingleton ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup K L) :=
      isPGroup_one_iff_subsingleton.mp h1
    exact IsPGroup.of_subsingleton _ _
  | prime hp_prime =>
    have : ExpChar K p := .prime hp_prime
    have hchar_res : CharP 𝓀[K] p := by
      refine (CharP.charP_iff_prime_eq_zero hp_prime).mpr ?_
      have hp0 : (p : 𝒪[K]) = 0 := Subtype.ext (by simp)
      rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hp0, map_zero]
    have hExpRes : ExpChar 𝓀[K] p := .prime hp_prime
    have heq : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
    rw [heq]
    exact isPGroup_valueGroupQuotient_of_isPurelyInseparable (K := K) (L := L) p

end Lemma715

end ValuativeExtension
