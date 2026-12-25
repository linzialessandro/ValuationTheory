/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.FixedFields

/-!
# Functorial properties of decomposition, inertia, and ramification groups and fields

Let `L/K` be a normal algebraic field extension (of arbitrary degree, separable or inseparable)
and `B` a valuation subring of `L` (or `ValuativeRel L`). This file establishes Kuhlmann's
functorial properties for intermediate fields `E : IntermediateField K L`:

* **Kuhlmann, Lemma 7.7** (arbitrary subextension `E/K`):
  - Group forms: the decomposition, inertia, and ramification groups of `L/E` correspond under
    `E.fixingSubgroupEquiv` to the intersections of those of `L/K` with `E.fixingSubgroup`.
  - Field forms: `(L/E, B)^d = E ⊔ Z`, `(L/E, B)^i = E ⊔ T`, and `(L/E, B)^r = E ⊔ V`
    (in both `ValuationSubring` and `ValuativeRel` form).
* **Kuhlmann, Corollary 7.8** (normal subextension `E/K`):
  - Group inclusions: `res_E(G^i(L/K)) ≤ G^i(E/K)` and `res_E(G^r(L/K)) ≤ G^r(E/K)`
    (equality for `G^d` is already `ValuationSubring.map_restrictNormalHom_decompositionSubgroup`
    in `DecompositionFieldProps.lean`; equality for `G^i` is Lemma 7.14 in
    `ResidueSurjective.lean`).
  - Field inclusions: `(E/K)^i ≤ T ⊓ E` and `(E/K)^r ≤ V ⊓ E`
    (in both `ValuationSubring` and `ValuativeRel` form).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.2, Lemma 7.7 and Corollary 7.8.
-/

@[expose] public section

namespace ValuationSubring

section Subextension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Kuhlmann, Lemma 7.7** (membership form for `G^d`): `τ : L ≃ₐ[E] L` belongs to
`B.decompositionSubgroup E` iff its image in `L ≃ₐ[K] L` belongs to
`B.decompositionSubgroup K`. -/
theorem mem_decompositionSubgroup_intermediateField_iff (B : ValuationSubring L)
    (E : IntermediateField K L) (τ : L ≃ₐ[E] L) :
    τ ∈ B.decompositionSubgroup E ↔
      (E.fixingSubgroupEquiv.symm τ).1 ∈ B.decompositionSubgroup K := by
  rw [mem_decompositionSubgroup_iff_forall_mem, mem_decompositionSubgroup_iff_forall_mem]
  refine forall_congr' fun x ↦ ?_
  rw [congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]

/-- **Kuhlmann, Lemma 7.7** (subgroup form for `G^d`): under the canonical embedding
`(L ≃ₐ[E] L) →* (L ≃ₐ[K] L)`, `B.decompositionSubgroup E` maps onto
`B.decompositionSubgroup K ⊓ E.fixingSubgroup`. -/
theorem map_decompositionSubgroup_intermediateField (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.decompositionSubgroup E).map
        (E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom) =
      B.decompositionSubgroup K ⊓ E.fixingSubgroup := by
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, Subgroup.mem_inf]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨(mem_decompositionSubgroup_intermediateField_iff B E τ).mp hτ,
      (E.fixingSubgroupEquiv.symm τ).2⟩
  · rintro ⟨hσB, hσE⟩
    refine ⟨E.fixingSubgroupEquiv ⟨σ, hσE⟩, ?_, by simp⟩
    rw [mem_decompositionSubgroup_intermediateField_iff]
    simpa using hσB

/-- **Kuhlmann, Lemma 7.7** (membership form for `G^i`): `τ : L ≃ₐ[E] L` belongs to
`B.inertiaGroup E` iff its image in `L ≃ₐ[K] L` belongs to `B.inertiaGroup K`. -/
theorem mem_inertiaGroup_intermediateField_iff (B : ValuationSubring L)
    (E : IntermediateField K L) (τ : L ≃ₐ[E] L) :
    τ ∈ B.inertiaGroup E ↔ (E.fixingSubgroupEquiv.symm τ).1 ∈ B.inertiaGroup K := by
  rw [mem_inertiaGroup_iff_mem_decompositionSubgroup_and,
    mem_inertiaGroup_iff_mem_decompositionSubgroup_and,
    mem_decompositionSubgroup_intermediateField_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]

/-- **Kuhlmann, Lemma 7.7** (subgroup form for `G^i`): under the canonical embedding
`(L ≃ₐ[E] L) →* (L ≃ₐ[K] L)`, `B.inertiaGroup E` maps onto
`B.inertiaGroup K ⊓ E.fixingSubgroup`. -/
theorem map_inertiaGroup_intermediateField (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.inertiaGroup E).map
        (E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom) =
      B.inertiaGroup K ⊓ E.fixingSubgroup := by
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, Subgroup.mem_inf]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨(mem_inertiaGroup_intermediateField_iff B E τ).mp hτ,
      (E.fixingSubgroupEquiv.symm τ).2⟩
  · rintro ⟨hσB, hσE⟩
    refine ⟨E.fixingSubgroupEquiv ⟨σ, hσE⟩, ?_, by simp⟩
    rw [mem_inertiaGroup_intermediateField_iff]
    simpa using hσB

/-- **Kuhlmann, Lemma 7.7** (membership form for `G^r`): `τ : L ≃ₐ[E] L` belongs to
`B.ramificationGroup E` iff its image in `L ≃ₐ[K] L` belongs to `B.ramificationGroup K`. -/
theorem mem_ramificationGroup_intermediateField_iff (B : ValuationSubring L)
    (E : IntermediateField K L) (τ : L ≃ₐ[E] L) :
    τ ∈ B.ramificationGroup E ↔
      (E.fixingSubgroupEquiv.symm τ).1 ∈ B.ramificationGroup K := by
  rw [mem_ramificationGroup_iff_mem_inertiaGroup_and,
    mem_ramificationGroup_iff_mem_inertiaGroup_and,
    mem_inertiaGroup_intermediateField_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  rw [congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]

/-- **Kuhlmann, Lemma 7.7** (subgroup form for `G^r`): under the canonical embedding
`(L ≃ₐ[E] L) →* (L ≃ₐ[K] L)`, `B.ramificationGroup E` maps onto
`B.ramificationGroup K ⊓ E.fixingSubgroup`. -/
theorem map_ramificationGroup_intermediateField (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.ramificationGroup E).map
        (E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom) =
      B.ramificationGroup K ⊓ E.fixingSubgroup := by
  ext σ
  simp only [Subgroup.mem_map, MonoidHom.comp_apply, Subgroup.coe_subtype,
    MulEquiv.coe_toMonoidHom, Subgroup.mem_inf]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨(mem_ramificationGroup_intermediateField_iff B E τ).mp hτ,
      (E.fixingSubgroupEquiv.symm τ).2⟩
  · rintro ⟨hσB, hσE⟩
    refine ⟨E.fixingSubgroupEquiv ⟨σ, hσE⟩, ?_, by simp⟩
    rw [mem_ramificationGroup_intermediateField_iff]
    simpa using hσB

section FieldForm

variable [Normal K L]

private theorem restrictScalars_eq_sup_of_fixingSubgroup
    (E F : IntermediateField K L) (FE : IntermediateField E L)
    (hF_le : F ≤ FE.restrictScalars K)
    (hFE_sep : FE ≤ separableClosure E L)
    (hFE_fix : ∀ τ : L ≃ₐ[E] L, (E.fixingSubgroupEquiv.symm τ).1 ∈ F.fixingSubgroup →
      ∀ x ∈ FE, τ x = x) :
    FE.restrictScalars K = E ⊔ F := by
  apply le_antisymm
  · intro x hx
    let M : IntermediateField E L := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    let SM : IntermediateField M L := separableClosure M L
    have hx_sepE : IsSeparable E x := mem_separableClosure_iff.mp (hFE_sep hx)
    have hx_SM : x ∈ SM := IsSeparable.tower_top M hx_sepE
    have hfixSM : ∀ ρ : Gal(SM/M), ρ ⟨x, hx_SM⟩ = ⟨x, hx_SM⟩ := by
      intro ρ
      let ρL : L ≃ₐ[M] L := ρ.liftNormal L
      let τE : L ≃ₐ[E] L := (M.fixingSubgroupEquiv.symm ρL).1
      have hτE_eq : ∀ y : L, τE y = ρL y := congrFun (M.coe_fixingSubgroupEquiv_symm_apply ρL)
      have hτE_fixF : (E.fixingSubgroupEquiv.symm τE).1 ∈ F.fixingSubgroup := by
        rw [IntermediateField.mem_fixingSubgroup_iff]
        intro y hy
        rw [congrFun (E.coe_fixingSubgroupEquiv_symm_apply τE) y, hτE_eq y]
        exact ρL.commutes ⟨y, (le_sup_right : F ≤ E ⊔ F) hy⟩
      apply Subtype.ext
      have h1 : (ρ ⟨x, hx_SM⟩ : L) = ρL x :=
        (AlgEquiv.liftNormal_commutes ρ L ⟨x, hx_SM⟩).symm
      rw [h1, ← hτE_eq x]
      exact hFE_fix τE hτE_fixF x hx
    obtain ⟨m, hm⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (⟨x, hx_SM⟩ : SM)).mpr hfixSM)
    have hval : (m : L) = x := congrArg Subtype.val hm
    exact hval ▸ m.2
  · refine sup_le ?_ hF_le
    intro e he
    exact FE.algebraMap_mem ⟨e, he⟩

/-- **Kuhlmann, Lemma 7.7** (field form for `Z`): for any intermediate field `E` of a normal
algebraic extension `L/K`, `(L/E, B)^d = E ⊔ (L/K, B)^d`. -/
theorem decompositionField_intermediateField_restrictScalars (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.decompositionField E).restrictScalars K = E ⊔ B.decompositionField K := by
  refine restrictScalars_eq_sup_of_fixingSubgroup E (B.decompositionField K)
    (B.decompositionField E) ?_ (decompositionField_le_separableClosure B) ?_
  · intro x hx
    rw [mem_decompositionField_iff] at hx
    exact mem_decompositionField_iff.mpr
      ⟨fun τ hτ ↦ by
        rw [← congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]
        exact hx.1 _ ((mem_decompositionSubgroup_intermediateField_iff B E τ).mp hτ),
      IsSeparable.tower_top E hx.2⟩
  · intro τ hτ x hx
    rw [fixingSubgroup_decompositionField] at hτ
    exact (mem_decompositionField_iff.mp hx).1 τ
      ((mem_decompositionSubgroup_intermediateField_iff B E τ).mpr hτ)

/-- **Kuhlmann, Lemma 7.7** (field form for `T`): for any intermediate field `E` of a normal
algebraic extension `L/K`, `(L/E, B)^i = E ⊔ (L/K, B)^i`. -/
theorem inertiaField_intermediateField_restrictScalars (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.inertiaField E).restrictScalars K = E ⊔ B.inertiaField K := by
  refine restrictScalars_eq_sup_of_fixingSubgroup E (B.inertiaField K)
    (B.inertiaField E) ?_ (inertiaField_le_separableClosure B) ?_
  · intro x hx
    rw [mem_inertiaField_iff] at hx
    exact mem_inertiaField_iff.mpr
      ⟨fun τ hτ ↦ by
        rw [← congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]
        exact hx.1 _ ((mem_inertiaGroup_intermediateField_iff B E τ).mp hτ),
      IsSeparable.tower_top E hx.2⟩
  · intro τ hτ x hx
    rw [fixingSubgroup_inertiaField] at hτ
    exact (mem_inertiaField_iff.mp hx).1 τ
      ((mem_inertiaGroup_intermediateField_iff B E τ).mpr hτ)

/-- **Kuhlmann, Lemma 7.7** (field form for `V`): for any intermediate field `E` of a normal
algebraic extension `L/K`, `(L/E, B)^r = E ⊔ (L/K, B)^r`. -/
theorem ramificationField_intermediateField_restrictScalars (B : ValuationSubring L)
    (E : IntermediateField K L) :
    (B.ramificationField E).restrictScalars K = E ⊔ B.ramificationField K := by
  refine restrictScalars_eq_sup_of_fixingSubgroup E (B.ramificationField K)
    (B.ramificationField E) ?_ (ramificationField_le_separableClosure B) ?_
  · intro x hx
    rw [mem_ramificationField_iff] at hx
    exact mem_ramificationField_iff.mpr
      ⟨fun τ hτ ↦ by
        rw [← congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ) x]
        exact hx.1 _ ((mem_ramificationGroup_intermediateField_iff B E τ).mp hτ),
      IsSeparable.tower_top E hx.2⟩
  · intro τ hτ x hx
    rw [fixingSubgroup_ramificationField] at hτ
    exact (mem_ramificationField_iff.mp hx).1 τ
      ((mem_ramificationGroup_intermediateField_iff B E τ).mpr hτ)

end FieldForm

end Subextension

section NormalSubextension

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Corollary 7.8** (group form for `G^i`): for a normal intermediate field `E` of
`L/K`, restriction sends `B.inertiaGroup K` into `(B.comap (algebraMap E L)).inertiaGroup K`. -/
theorem map_restrictNormalHom_inertiaGroup_le (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E) (B.inertiaGroup K) ≤
      (B.comap (algebraMap E L)).inertiaGroup K := by
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, mem_inertiaGroup_iff] at hσ
  rw [mem_inertiaGroup_iff]
  intro y hy
  have hcomm := AlgEquiv.restrictNormal_commutes σ E y
  change ((AlgEquiv.restrictNormalHom E σ) y : L) = σ y.1 at hcomm
  have hsub : ((AlgEquiv.restrictNormalHom E σ) y - y : E).1 = σ y.1 - y.1 := by
    change ((AlgEquiv.restrictNormalHom E σ) y : L) - y.1 = σ y.1 - y.1
    rw [hcomm]
  have hL := hσ y.1 hy
  rw [mem_nonunits_iff_or] at hL ⊢
  rcases hL with h0 | hinv
  · exact Or.inl (Subtype.ext (hsub.trans h0))
  · refine Or.inr fun hmem ↦ hinv ?_
    change E.val (((AlgEquiv.restrictNormalHom E σ) y - y)⁻¹) ∈ B at hmem
    rwa [map_inv₀, show E.val ((AlgEquiv.restrictNormalHom E σ) y - y) = σ y.1 - y.1 from hsub]
      at hmem

/-- **Kuhlmann, Corollary 7.8** (group form for `G^r`): for a normal intermediate field `E` of
`L/K`, restriction sends `B.ramificationGroup K` into
`(B.comap (algebraMap E L)).ramificationGroup K`. -/
theorem map_restrictNormalHom_ramificationGroup_le (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E) (B.ramificationGroup K) ≤
      (B.comap (algebraMap E L)).ramificationGroup K := by
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, mem_ramificationGroup_iff] at hσ
  rw [mem_ramificationGroup_iff]
  intro y hy0
  have hy0' : (y : L) ≠ 0 := fun h0 ↦ hy0 (Subtype.ext h0)
  have hcomm := AlgEquiv.restrictNormal_commutes σ E y
  change ((AlgEquiv.restrictNormalHom E σ) y : L) = σ y.1 at hcomm
  have hsub : ((AlgEquiv.restrictNormalHom E σ) y / y - 1 : E).1 = σ y.1 / y.1 - 1 := by
    simp [hcomm]
  have hL := hσ y.1 hy0'
  rw [mem_nonunits_iff_or] at hL ⊢
  rcases hL with h0 | hinv
  · exact Or.inl (Subtype.ext (hsub.trans h0))
  · refine Or.inr fun hmem ↦ hinv ?_
    change E.val (((AlgEquiv.restrictNormalHom E σ) y / y - 1)⁻¹) ∈ B at hmem
    rwa [map_inv₀,
      show E.val ((AlgEquiv.restrictNormalHom E σ) y / y - 1) = σ y.1 / y.1 - 1 from hsub]
      at hmem

/-- **Kuhlmann, Corollary 7.8** (field form for `T`): for a normal intermediate field `E` of `L/K`,
the inertia field of `E/K` is contained in `B.inertiaField K ⊓ E`. -/
theorem lift_inertiaField_le_inf (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    IntermediateField.lift ((B.comap (algebraMap E L)).inertiaField K) ≤
      B.inertiaField K ⊓ E := by
  intro x hx
  have hxE : x ∈ E := IntermediateField.lift_le _ hx
  have hxTE := (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mp hx
  rw [mem_inertiaField_iff] at hxTE
  refine ⟨mem_inertiaField_iff.mpr ⟨fun σ hσ ↦ ?_, ?_⟩, hxE⟩
  · have hres : AlgEquiv.restrictNormalHom E σ ∈ (B.comap (algebraMap E L)).inertiaGroup K :=
      map_restrictNormalHom_inertiaGroup_le B E ⟨σ, hσ, rfl⟩
    have h1 := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
    change ((AlgEquiv.restrictNormalHom E σ) ⟨x, hxE⟩ : L) = σ x at h1
    rw [hxTE.1 _ hres] at h1
    exact h1.symm
  · exact (map_mem_separableClosure_iff E.val).mpr hxTE.2

/-- **Kuhlmann, Corollary 7.8** (field form for `V`): for a normal intermediate field `E` of `L/K`,
the ramification field of `E/K` is contained in `B.ramificationField K ⊓ E`. -/
theorem lift_ramificationField_le_inf (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    IntermediateField.lift ((B.comap (algebraMap E L)).ramificationField K) ≤
      B.ramificationField K ⊓ E := by
  intro x hx
  have hxE : x ∈ E := IntermediateField.lift_le _ hx
  have hxVE := (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mp hx
  rw [mem_ramificationField_iff] at hxVE
  refine ⟨mem_ramificationField_iff.mpr ⟨fun σ hσ ↦ ?_, ?_⟩, hxE⟩
  · have hres : AlgEquiv.restrictNormalHom E σ ∈
        (B.comap (algebraMap E L)).ramificationGroup K :=
      map_restrictNormalHom_ramificationGroup_le B E ⟨σ, hσ, rfl⟩
    have h1 := AlgEquiv.restrictNormal_commutes σ E ⟨x, hxE⟩
    change ((AlgEquiv.restrictNormalHom E σ) ⟨x, hxE⟩ : L) = σ x at h1
    rw [hxVE.1 _ hres] at h1
    exact h1.symm
  · exact (map_mem_separableClosure_iff E.val).mpr hxVE.2

end NormalSubextension

end ValuationSubring

namespace ValuativeRel

section Functorial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]

/-- **Kuhlmann, Lemma 7.7** (`ValuativeRel` field form for `Z`):
`(L/E, v)^d = E ⊔ (L/K, v)^d`. -/
theorem decompositionField_intermediateField_restrictScalars (E : IntermediateField K L) :
    (decompositionField E (L := L)).restrictScalars K = E ⊔ decompositionField K (L := L) :=
  ValuationSubring.decompositionField_intermediateField_restrictScalars _ E

/-- **Kuhlmann, Lemma 7.7** (`ValuativeRel` field form for `T`):
`(L/E, v)^i = E ⊔ (L/K, v)^i`. -/
theorem inertiaField_intermediateField_restrictScalars (E : IntermediateField K L) :
    (inertiaField E (L := L)).restrictScalars K = E ⊔ inertiaField K (L := L) :=
  ValuationSubring.inertiaField_intermediateField_restrictScalars _ E

/-- **Kuhlmann, Lemma 7.7** (`ValuativeRel` field form for `V`):
`(L/E, v)^r = E ⊔ (L/K, v)^r`. -/
theorem ramificationField_intermediateField_restrictScalars (E : IntermediateField K L) :
    (ramificationField E (L := L)).restrictScalars K = E ⊔ ramificationField K (L := L) :=
  ValuationSubring.ramificationField_intermediateField_restrictScalars _ E

/-- **Kuhlmann, Corollary 7.8** (`ValuativeRel` field form for `T`): for a normal intermediate
field `E` of `L/K`, the inertia field of `E/K` is contained in `T ⊓ E`. -/
theorem lift_inertiaField_le_inf (E : IntermediateField K L) [Normal K E] :
    IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); inertiaField K (L := E)) ≤
      inertiaField K (L := L) ⊓ E := by
  let := ValuativeRel.comap (algebraMap E L)
  change IntermediateField.lift ((valuation E).valuationSubring.inertiaField K) ≤
    (valuation L).valuationSubring.inertiaField K ⊓ E
  rw [valuationSubring_comap]
  exact ValuationSubring.lift_inertiaField_le_inf (valuation L).valuationSubring E

/-- **Kuhlmann, Corollary 7.8** (`ValuativeRel` field form for `V`): for a normal intermediate
field `E` of `L/K`, the ramification field of `E/K` is contained in `V ⊓ E`. -/
theorem lift_ramificationField_le_inf (E : IntermediateField K L) [Normal K E] :
    IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); ramificationField K (L := E)) ≤
      ramificationField K (L := L) ⊓ E := by
  let := ValuativeRel.comap (algebraMap E L)
  change IntermediateField.lift ((valuation E).valuationSubring.ramificationField K) ≤
    (valuation L).valuationSubring.ramificationField K ⊓ E
  rw [valuationSubring_comap]
  exact ValuationSubring.lift_ramificationField_le_inf (valuation L).valuationSubring E

end Functorial

end ValuativeRel
