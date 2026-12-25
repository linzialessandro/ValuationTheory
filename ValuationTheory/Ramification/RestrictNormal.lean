/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.FixedFields

/-!
# Base-change restriction inclusions for ramification groups and fields (Kuhlmann, Lemma 7.26)

Let `(K'/K, v)` be an arbitrary extension of valued fields, `(L'/K', v)` a normal algebraic
extension, and `(L/K, v)` a normal algebraic subextension of `(L'/K, v)`.

This file proves **Kuhlmann, Lemma 7.26**:

* `ValuationSubring.restrictToNormalSubfield`: restriction `Aut(L'/K') →* Aut(L / (L ⊓ K'))`.
* `ValuationSubring.map_restrictToNormalSubfield_decompositionSubgroup_le`,
  `ValuationSubring.map_restrictToNormalSubfield_inertiaGroup_le`,
  `ValuationSubring.map_restrictToNormalSubfield_ramificationGroup_le`:
  restriction maps `G^d(L'/K')`, `G^i(L'/K')`, `G^r(L'/K')` into the corresponding groups of
  `L / (L ⊓ K')`.
* `ValuationSubring.lift_decompositionField_le_restrictScalars_inf`,
  `ValuationSubring.lift_inertiaField_le_restrictScalars_inf`,
  `ValuationSubring.lift_ramificationField_le_restrictScalars_inf` (and `ValuativeRel` versions):
  the decomposition, inertia, and ramification fields of `L / (L ⊓ K')` lie inside the
  intersections of those of `L'/K'` with `L`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Lemma 7.26.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuationSubring

section Lemma726

variable {K L' : Type*} [Field K] [Field L'] [Algebra K L']
  (K' L : IntermediateField K L') [Normal K L]

/-- An automorphism `σ ∈ Aut(L'/K')` preserves any normal algebraic intermediate field `L` of
`L'/K`. -/
theorem algEquiv_mem_normal_intermediateField (σ : L' ≃ₐ[K'] L') {x : L'} (hx : x ∈ L) :
    σ x ∈ L := by
  classical
  let xL : L := ⟨x, hx⟩
  have hsplit : ((minpoly K xL).map (algebraMap K L)).Splits := Normal.splits ‹Normal K L› xL
  have hmin : minpoly K xL = minpoly K x :=
    (minpoly.algHom_eq L.val L.val.injective xL).symm
  have hroot : Polynomial.aeval (σ x) (minpoly K x) = 0 := by
    have h1 := Polynomial.aeval_algHom_apply (σ.restrictScalars K).toAlgHom x (minpoly K x)
    rw [minpoly.aeval, map_zero] at h1
    simpa using h1
  have hroots : σ x ∈ ((minpoly K x).map (algebraMap K L')).roots :=
    (Polynomial.mem_roots (Polynomial.map_monic_ne_zero
      (hmin ▸ minpoly.monic (Algebra.IsIntegral.isIntegral xL)))).mpr
      (by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hroot)
  have hmap : (minpoly K x).map (algebraMap K L') =
      ((minpoly K xL).map (algebraMap K L)).map L.val.toRingHom := by
    rw [hmin, Polynomial.map_map]; rfl
  rw [hmap, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree L.val.injective
    (Polynomial.Splits.natDegree_eq_card_roots hsplit).symm] at hroots
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hroots
  exact hy ▸ y.2

/-- Restriction homomorphism `Aut(L'/K') →* Aut(L / (L ⊓ K'))` for an arbitrary intermediate field
`K'` and a normal algebraic intermediate field `L` of `L'/K` (Kuhlmann, §7.5 before Lemma 7.26).
-/
noncomputable def restrictToNormalSubfield :
    (L' ≃ₐ[K'] L') →*
      (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
        ≃ₐ[(L ⊓ K' : IntermediateField K L')]
       IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)) where
  toFun σ :=
    { toFun := fun x ↦ ⟨σ x.1, algEquiv_mem_normal_intermediateField K' L σ x.2⟩
      invFun := fun x ↦ ⟨σ.symm x.1, algEquiv_mem_normal_intermediateField K' L σ.symm x.2⟩
      left_inv := fun x ↦ Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (σ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.1 y.1)
      commutes' := fun c ↦ Subtype.ext (σ.commutes ⟨c.1, c.2.2⟩) }
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl

@[simp]
theorem coe_restrictToNormalSubfield_apply (σ : L' ≃ₐ[K'] L')
    (x : IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)) :
    (restrictToNormalSubfield K' L σ x : L') = σ x.1 :=
  rfl

/-- **Kuhlmann, Lemma 7.26** (group form for `G^d`):
`res_L(G^d(L'/K')) ≤ G^d(L / (L ⊓ K'))`. -/
theorem map_restrictToNormalSubfield_decompositionSubgroup_le (B : ValuationSubring L') :
    Subgroup.map (restrictToNormalSubfield K' L) (B.decompositionSubgroup K') ≤
      (B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).decompositionSubgroup (L ⊓ K' : IntermediateField K L') := by
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, mem_decompositionSubgroup_iff_forall_mem] at hσ
  rw [mem_decompositionSubgroup_iff_forall_mem]
  intro y
  exact hσ y.1

/-- Auxiliary instance: `L / (L ⊓ K')` is algebraic whenever `L / K` is normal. -/
private theorem isAlgebraic_extendScalars_inf_left :
    Algebra.IsAlgebraic (L ⊓ K' : IntermediateField K L')
      (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)) := by
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  have hK : Algebra.IsAlgebraic K L_over := by
    refine ⟨fun y ↦ ?_⟩
    have hy : IsIntegral K (⟨y.1, y.2⟩ : L) := Algebra.IsIntegral.isIntegral _
    have hmap : IsIntegral K (y : L') := by
      simpa using hy.map L.val
    exact (isIntegral_algHom_iff (L_over.restrictScalars K).val
      (L_over.restrictScalars K).val.injective).mp hmap |>.isAlgebraic
  exact Algebra.IsAlgebraic.tower_top
    (K := K) (L := (L ⊓ K' : IntermediateField K L')) (A := L_over)

/-- **Kuhlmann, Lemma 7.26** (group form for `G^i`):
`res_L(G^i(L'/K')) ≤ G^i(L / (L ⊓ K'))`. -/
theorem map_restrictToNormalSubfield_inertiaGroup_le [Algebra.IsAlgebraic K' L']
    (B : ValuationSubring L') :
    Subgroup.map (restrictToNormalSubfield K' L) (B.inertiaGroup K') ≤
      (B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).inertiaGroup (L ⊓ K' : IntermediateField K L') := by
  have := isAlgebraic_extendScalars_inf_left K' L
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, mem_inertiaGroup_iff] at hσ
  rw [mem_inertiaGroup_iff]
  intro y hy
  have hL := hσ y.1 hy
  rw [mem_nonunits_iff_or] at hL ⊢
  rcases hL with h0 | hinv
  · exact Or.inl (Subtype.ext h0)
  · refine Or.inr fun hmem ↦ hinv ?_
    simpa [map_inv₀, map_sub] using hmem

/-- **Kuhlmann, Lemma 7.26** (group form for `G^r`):
`res_L(G^r(L'/K')) ≤ G^r(L / (L ⊓ K'))`. -/
theorem map_restrictToNormalSubfield_ramificationGroup_le [Algebra.IsAlgebraic K' L']
    (B : ValuationSubring L') :
    Subgroup.map (restrictToNormalSubfield K' L) (B.ramificationGroup K') ≤
      (B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).ramificationGroup (L ⊓ K' : IntermediateField K L') := by
  have := isAlgebraic_extendScalars_inf_left K' L
  rintro _ ⟨σ, hσ, rfl⟩
  rw [SetLike.mem_coe, mem_ramificationGroup_iff] at hσ
  rw [mem_ramificationGroup_iff]
  intro y hy0
  have hy0' : (y : L') ≠ 0 := fun h0 ↦ hy0 (Subtype.ext h0)
  have hL := hσ y.1 hy0'
  rw [mem_nonunits_iff_or] at hL ⊢
  rcases hL with h0 | hinv
  · exact Or.inl (Subtype.ext h0)
  · refine Or.inr fun hmem ↦ hinv ?_
    simpa [map_inv₀, map_sub, map_div₀] using hmem

section FieldForm

omit [Normal K L] in
private theorem isSeparable_of_le {E₁ E₂ : IntermediateField K L'} (hle : E₁ ≤ E₂) {x : L'}
    (hx : IsSeparable E₁ x) : IsSeparable E₂ x := by
  let _ : Algebra E₁ E₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower E₁ E₂ L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact IsSeparable.tower_top E₂ hx

/-- **Kuhlmann, Lemma 7.26** (field form for `Z`):
`(L / (L ⊓ K'))^d ≤ L ⊓ (L'/K')^d`. -/
theorem lift_decompositionField_le_restrictScalars_inf (B : ValuationSubring L') :
    (IntermediateField.lift ((B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).decompositionField (L ⊓ K' : IntermediateField K L'))).restrictScalars K ≤
      (B.decompositionField K').restrictScalars K ⊓ L := by
  intro x hx
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  have hx' : x ∈ IntermediateField.lift ((B.comap (algebraMap L_over L')).decompositionField
      (L ⊓ K' : IntermediateField K L')) := hx
  have hxL_over : x ∈ L_over := IntermediateField.lift_le _ hx'
  have hxL : x ∈ L := hxL_over
  have hxF := (IntermediateField.mem_lift (⟨x, hxL_over⟩ : L_over)).mp hx'
  rw [mem_decompositionField_iff] at hxF
  rw [IntermediateField.mem_inf]
  constructor
  · change x ∈ B.decompositionField K'
    rw [mem_decompositionField_iff]
    constructor
    · intro σ hσ
      have hres := map_restrictToNormalSubfield_decompositionSubgroup_le K' L B ⟨σ, hσ, rfl⟩
      exact congrArg Subtype.val (hxF.1 _ hres)
    · have hsep_LK : IsSeparable (L ⊓ K' : IntermediateField K L') x :=
        mem_separableClosure_iff.mp
          ((map_mem_separableClosure_iff L_over.val).mpr (mem_separableClosure_iff.mpr hxF.2))
      exact isSeparable_of_le (inf_le_right : (L ⊓ K' : IntermediateField K L') ≤ K') hsep_LK
  · exact hxL

/-- **Kuhlmann, Lemma 7.26** (field form for `T`):
`(L / (L ⊓ K'))^i ≤ L ⊓ (L'/K')^i`. -/
theorem lift_inertiaField_le_restrictScalars_inf [Algebra.IsAlgebraic K' L']
    (B : ValuationSubring L') :
    (IntermediateField.lift ((B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).inertiaField (L ⊓ K' : IntermediateField K L'))).restrictScalars K ≤
      (B.inertiaField K').restrictScalars K ⊓ L := by
  intro x hx
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  have hx' : x ∈ IntermediateField.lift ((B.comap (algebraMap L_over L')).inertiaField
      (L ⊓ K' : IntermediateField K L')) := hx
  have hxL_over : x ∈ L_over := IntermediateField.lift_le _ hx'
  have hxL : x ∈ L := hxL_over
  have hxF := (IntermediateField.mem_lift (⟨x, hxL_over⟩ : L_over)).mp hx'
  rw [mem_inertiaField_iff] at hxF
  rw [IntermediateField.mem_inf]
  refine ⟨?_, hxL⟩
  change x ∈ B.inertiaField K'
  rw [mem_inertiaField_iff]
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have hres := map_restrictToNormalSubfield_inertiaGroup_le K' L B ⟨σ, hσ, rfl⟩
    exact congrArg Subtype.val (hxF.1 _ hres)
  · have hsep_LK : IsSeparable (L ⊓ K' : IntermediateField K L') x :=
      mem_separableClosure_iff.mp
        ((map_mem_separableClosure_iff L_over.val).mpr (mem_separableClosure_iff.mpr hxF.2))
    exact isSeparable_of_le (inf_le_right : (L ⊓ K' : IntermediateField K L') ≤ K') hsep_LK

/-- **Kuhlmann, Lemma 7.26** (field form for `V`):
`(L / (L ⊓ K'))^r ≤ L ⊓ (L'/K')^r`. -/
theorem lift_ramificationField_le_restrictScalars_inf [Algebra.IsAlgebraic K' L']
    (B : ValuationSubring L') :
    (IntermediateField.lift ((B.comap (algebraMap
        (IntermediateField.extendScalars (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L))
        L')).ramificationField (L ⊓ K' : IntermediateField K L'))).restrictScalars K ≤
      (B.ramificationField K').restrictScalars K ⊓ L := by
  intro x hx
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  have hx' : x ∈ IntermediateField.lift ((B.comap (algebraMap L_over L')).ramificationField
      (L ⊓ K' : IntermediateField K L')) := hx
  have hxL_over : x ∈ L_over := IntermediateField.lift_le _ hx'
  have hxL : x ∈ L := hxL_over
  have hxF := (IntermediateField.mem_lift (⟨x, hxL_over⟩ : L_over)).mp hx'
  rw [mem_ramificationField_iff] at hxF
  rw [IntermediateField.mem_inf]
  refine ⟨?_, hxL⟩
  change x ∈ B.ramificationField K'
  rw [mem_ramificationField_iff]
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · have hres := map_restrictToNormalSubfield_ramificationGroup_le K' L B ⟨σ, hσ, rfl⟩
    exact congrArg Subtype.val (hxF.1 _ hres)
  · have hsep_LK : IsSeparable (L ⊓ K' : IntermediateField K L') x :=
      mem_separableClosure_iff.mp
        ((map_mem_separableClosure_iff L_over.val).mpr (mem_separableClosure_iff.mpr hxF.2))
    exact isSeparable_of_le (inf_le_right : (L ⊓ K' : IntermediateField K L') ≤ K') hsep_LK

end FieldForm

end Lemma726

end ValuationSubring

namespace ValuativeRel

section Lemma726

variable {K L' : Type*} [Field K] [Field L'] [Algebra K L'] [ValuativeRel L']
  (K' L : IntermediateField K L') [Normal K L]

/-- **Kuhlmann, Lemma 7.26** (`ValuativeRel` field form for `Z`):
`(L / (L ⊓ K'))^d ≤ L ⊓ (L'/K')^d`. -/
theorem lift_decompositionField_le_restrictScalars_inf :
    let L_over := IntermediateField.extendScalars
      (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
    (IntermediateField.lift (letI := ValuativeRel.comap (algebraMap L_over L')
      decompositionField (L ⊓ K' : IntermediateField K L') (L := L_over))).restrictScalars K ≤
      (decompositionField K' (L := L')).restrictScalars K ⊓ L := by
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  let := ValuativeRel.comap (algebraMap L_over L')
  change (IntermediateField.lift
    ((valuation L_over).valuationSubring.decompositionField _)).restrictScalars K ≤ _
  rw [valuationSubring_comap]
  exact ValuationSubring.lift_decompositionField_le_restrictScalars_inf K' L _

/-- **Kuhlmann, Lemma 7.26** (`ValuativeRel` field form for `T`):
`(L / (L ⊓ K'))^i ≤ L ⊓ (L'/K')^i`. -/
theorem lift_inertiaField_le_restrictScalars_inf [Algebra.IsAlgebraic K' L'] :
    let L_over := IntermediateField.extendScalars
      (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
    (IntermediateField.lift (letI := ValuativeRel.comap (algebraMap L_over L')
      inertiaField (L ⊓ K' : IntermediateField K L') (L := L_over))).restrictScalars K ≤
      (inertiaField K' (L := L')).restrictScalars K ⊓ L := by
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  let := ValuativeRel.comap (algebraMap L_over L')
  change (IntermediateField.lift
    ((valuation L_over).valuationSubring.inertiaField _)).restrictScalars K ≤ _
  rw [valuationSubring_comap]
  exact ValuationSubring.lift_inertiaField_le_restrictScalars_inf K' L _

/-- **Kuhlmann, Lemma 7.26** (`ValuativeRel` field form for `V`):
`(L / (L ⊓ K'))^r ≤ L ⊓ (L'/K')^r`. -/
theorem lift_ramificationField_le_restrictScalars_inf [Algebra.IsAlgebraic K' L'] :
    let L_over := IntermediateField.extendScalars
      (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
    (IntermediateField.lift (letI := ValuativeRel.comap (algebraMap L_over L')
      ramificationField (L ⊓ K' : IntermediateField K L') (L := L_over))).restrictScalars K ≤
      (ramificationField K' (L := L')).restrictScalars K ⊓ L := by
  let L_over := IntermediateField.extendScalars
    (inf_le_left : (L ⊓ K' : IntermediateField K L') ≤ L)
  let := ValuativeRel.comap (algebraMap L_over L')
  change (IntermediateField.lift
    ((valuation L_over).valuationSubring.ramificationField _)).restrictScalars K ≤ _
  rw [valuationSubring_comap]
  exact ValuationSubring.lift_ramificationField_le_restrictScalars_inf K' L _

end Lemma726

end ValuativeRel
