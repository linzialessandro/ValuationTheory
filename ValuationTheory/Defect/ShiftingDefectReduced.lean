/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectAux

/-!
# Shifting the defect: the reduced case, part 2 (Kuhlmann, Lemma 11.78)

The `p'`-group and separability statements for `E ⊔ L` over `L`, and the reduced-case identity
`[E ⊔ L : L] / (e * f) = [E : K] / (e * f)` where `F ⊓ K^r = K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Lemma 11.78.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K


section ReducedCase

set_option maxHeartbeats 400000 in
-- Elaboration of `ValueGroupWithZero` / `ValuativeRel.comap` instances in this helper
theorem isPPrimeGroup_of_le_sup_absoluteRamificationField
    {V₀ E L : IntermediateField K K̃} (hV₀E : V₀ ≤ E) (hL : L ≤ absoluteRamificationField K)
    [Algebra (IntermediateField.extendScalars hV₀E)
      (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L))]
    [IsScalarTower (IntermediateField.extendScalars hV₀E)
      (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hV₀E) K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃)
    haveI : ValuativeExtension (IntermediateField.extendScalars hV₀E)
        (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      ⟨fun x y ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff,
          ← IsScalarTower.algebraMap_apply _ _ K̃, ← IsScalarTower.algebraMap_apply _ _ K̃]⟩
    IsPPrimeGroup (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupQuotient (IntermediateField.extendScalars hV₀E)
        (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L))) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let E_V := IntermediateField.extendScalars hV₀E
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  let := ValuativeRel.comap (algebraMap V₀ K̃)
  let := ValuativeRel.comap (algebraMap E_V K̃)
  let := ValuativeRel.comap (algebraMap EL K̃)
  have hKV₀ : ValuativeExtension K V₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField V₀
  have hV₀E_ext : ValuativeExtension V₀ E_V :=
    ValuativeExtension.valuativeExtension_extendScalars hV₀E
  have hE_EL_ext : ValuativeExtension E_V EL :=
    ⟨fun x y ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff,
        ← IsScalarTower.algebraMap_apply _ _ K̃, ← IsScalarTower.algebraMap_apply _ _ K̃]⟩
  have hE_Kt : ValuativeExtension E_V K̃ := ValuativeExtension.of_comap E_V K̃
  have hEL_Kt : ValuativeExtension EL K̃ := ValuativeExtension.of_comap EL K̃
  let V_E := ramificationField E_V (L := K̃)
  let := ValuativeRel.comap (algebraMap V_E K̃)
  have hVE_Kt : ValuativeExtension V_E K̃ := ValuativeExtension.of_comap V_E K̃
  have hcharE : ringExpChar 𝓀[E_V] = ringExpChar 𝓀[K] := by
    have hKE : ValuativeExtension K E_V :=
      ValuativeExtension.comp (K := K) (F := V₀) (L := E_V)
    have : ExpChar 𝓀[E_V] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[E_V]).injective _
    exact ringExpChar.eq 𝓀[E_V] (ringExpChar 𝓀[K])
  have hEL_le_VE : ∀ x : EL, (x : K̃) ∈ V_E := fun x ↦ by
    have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField E
    have hx : (x : K̃) ∈ E ⊔ absoluteRamificationField K := (sup_le_sup_left hL E) x.2
    rw [← hram] at hx
    exact hx
  intro q
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  let γ : (ValueGroupWithZero K̃)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero EL K̃).toMonoidHom u
  have hγ_mem : γ ∈ ValuativeExtension.valueGroupSubgroup V_E K̃ := by
    obtain ⟨y, hy⟩ := valuation_surjective (K := EL) u.1
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact u.ne_zero hy.symm
    let yV : V_E := ⟨y.1, hEL_le_VE y⟩
    have hyV0 : yV ≠ 0 := fun h0 ↦
      hy0 (Subtype.ext (congrArg (fun z : V_E ↦ (z : K̃)) h0))
    refine ⟨Units.mk0 (valuation _ yV) ((Valuation.ne_zero_iff _).mpr hyV0), Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero V_E K̃ (valuation _ yV) =
      ValuativeExtension.mapValueGroupWithZero EL K̃ u.1
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, ← hy,
      ValuativeExtension.mapValueGroupWithZero_valuation]
    rfl
  rw [ValuativeExtension.valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure
    (K := E_V) (L := K̃), hcharE] at hγ_mem
  obtain ⟨m, hm_pos, hm_cop, uE, huE⟩ := hγ_mem
  refine ⟨m, hm_pos, hm_cop, ?_⟩
  have hpow : u ^ m ∈ ValuativeExtension.valueGroupSubgroup E_V EL := by
    refine ⟨uE, ?_⟩
    apply Units.map_injective
      (f := (ValuativeExtension.mapValueGroupWithZero EL K̃).toMonoidHom)
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := EL) (B := K̃)).injective
    apply Units.ext
    change ValuativeExtension.mapValueGroupWithZero EL K̃
        (ValuativeExtension.mapValueGroupWithZero E_V EL uE.1) =
      ValuativeExtension.mapValueGroupWithZero EL K̃ (u ^ m).1
    have hcomp : ValuativeExtension.mapValueGroupWithZero EL K̃
        (ValuativeExtension.mapValueGroupWithZero E_V EL uE.1) =
        ValuativeExtension.mapValueGroupWithZero E_V K̃ uE.1 :=
      congrArg (fun f : _ →*₀ _ ↦ f uE.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := E_V) (F := EL) (L := K̃))
    rw [hcomp]
    simpa [γ, map_pow] using congrArg Units.val huE
  exact (map_pow (QuotientGroup.mk' (ValuativeExtension.valueGroupSubgroup E_V EL)) u m).symm.trans
    ((QuotientGroup.eq_one_iff (u ^ m)).mpr hpow)

theorem isSeparable_residueField_of_le_ramificationField
    {F E Ω : Type u} [Field F] [ValuativeRel F] [Field E] [ValuativeRel E]
    [Field Ω] [ValuativeRel Ω] [Algebra F Ω] [Normal F Ω] [ValuativeExtension F Ω]
    [Algebra F E] [ValuativeExtension F E] [Algebra E Ω] [IsScalarTower F E Ω]
    [ValuativeExtension E Ω]
    (hE : ∀ x : E, algebraMap E Ω x ∈ ramificationField F (L := Ω)) :
    Algebra.IsSeparable 𝓀[F] 𝓀[E] := by
  let Ti := inertiaField F (L := Ω)
  let Tr := IntermediateField.extendScalars (inertiaField_le_ramificationField (K := F) (L := Ω))
  let := ValuativeRel.comap (algebraMap Ti Ω)
  let := ValuativeRel.comap (algebraMap Tr Ω)
  have hFTi : ValuativeExtension F Ti :=
    ValuativeExtension.valuativeExtension_of_intermediateField Ti
  have hTiTr : ValuativeExtension Ti Tr :=
    ValuativeExtension.valuativeExtension_extendScalars _
  have hFTr : ValuativeExtension F Tr := ValuativeExtension.comp (K := F) (F := Ti) (L := Tr)
  let : Algebra E Tr := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨algebraMap E Ω x, hE x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have : IsScalarTower F E Tr :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      Subtype.ext (IsScalarTower.algebraMap_apply F E Ω x)
  have hETr : ValuativeExtension E Tr :=
    ⟨fun x y ↦ by
      rw [ValuativeRel.comap_vle_iff]
      exact ValuativeExtension.vle_iff_vle (A := E) (B := Ω) x y⟩
  have hsep_Ti : Algebra.IsSeparable 𝓀[F] 𝓀[Ti] :=
    ValuativeExtension.isSeparable_residueField_inertiaField (K := F) (L := Ω)
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, hy⟩ :=
    ValuativeExtension.residueField_ramificationField_surjective (K := F) (L := Ω)
      (algebraMap 𝓀[E] 𝓀[Tr] x)
  have hy_sep : IsSeparable 𝓀[F] (algebraMap 𝓀[Ti] 𝓀[Tr] y) := by
    have h1 := hsep_Ti.isSeparable 𝓀[F] y
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[Ti] 𝓀[Tr])
      (algebraMap 𝓀[Ti] 𝓀[Tr]).injective] at h1
  rw [hy] at hy_sep
  change IsSeparable 𝓀[F] ((IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr]) x) at hy_sep
  rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr])
    (algebraMap 𝓀[E] 𝓀[Tr]).injective] at hy_sep

theorem isSeparable_of_le_sup_absoluteRamificationField
    {V₀ E L : IntermediateField K K̃} (hV₀E : V₀ ≤ E) (hL : L ≤ absoluteRamificationField K)
    [Algebra (IntermediateField.extendScalars hV₀E)
      (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L))]
    [IsScalarTower (IntermediateField.extendScalars hV₀E)
      (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hV₀E) K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃)
    haveI : ValuativeExtension (IntermediateField.extendScalars hV₀E)
        (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      ⟨fun x y ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff,
          ← IsScalarTower.algebraMap_apply _ _ K̃, ← IsScalarTower.algebraMap_apply _ _ K̃]⟩
    Algebra.IsSeparable 𝓀[IntermediateField.extendScalars hV₀E]
      𝓀[IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)] := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let E_V := IntermediateField.extendScalars hV₀E
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  let := ValuativeRel.comap (algebraMap E_V K̃)
  let := ValuativeRel.comap (algebraMap EL K̃)
  have hE_EL_ext : ValuativeExtension E_V EL :=
    ⟨fun x y ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff,
        ← IsScalarTower.algebraMap_apply _ _ K̃, ← IsScalarTower.algebraMap_apply _ _ K̃]⟩
  have hE_Kt : ValuativeExtension E_V K̃ := ValuativeExtension.of_comap E_V K̃
  have hEL_Kt : ValuativeExtension EL K̃ := ValuativeExtension.of_comap EL K̃
  have : Normal V₀ K̃ := Normal.tower_top_of_normal K V₀ K̃
  have : Normal E_V K̃ := Normal.tower_top_of_normal V₀ E_V K̃
  have hEL_le_VE : ∀ x : EL, algebraMap EL K̃ x ∈ ramificationField E_V (L := K̃) := fun x ↦ by
    have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField E
    have hx : (x : K̃) ∈ E ⊔ absoluteRamificationField K := (sup_le_sup_left hL E) x.2
    rw [← hram] at hx
    exact hx
  exact isSeparable_residueField_of_le_ramificationField (F := E_V) (E := EL) (Ω := K̃) hEL_le_VE

set_option maxHeartbeats 400000 in
-- Elaboration of `ValueGroupWithZero` / `ValuativeRel.comap` instances in the diamond reduction
/-- Reduced case of **Kuhlmann, Lemma 11.78**: when `F / K` is finite normal, `V₀ = F ⊓ K^r`,
`V₀ ≤ E ≤ F`, and `V₀ ≤ L ≤ K^r`, we have `[E ⊔ L : L] = [E : V₀]`,
`e(E ⊔ L / L) = e(E / V₀)`, and `f(E ⊔ L / L) = f(E / V₀)`. -/
theorem finrank_ramificationIdx_inertiaDeg_eq_reduced
    {F V₀ E L : IntermediateField K K̃} [FiniteDimensional K F] [Normal K F]
    (hV₀ : V₀ = F ⊓ absoluteRamificationField K)
    (hV₀E : V₀ ≤ E) (hEF : E ≤ F) (hV₀L : V₀ ≤ L) (hL : L ≤ absoluteRamificationField K) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap V₀ K̃)
    letI := ValuativeRel.comap (algebraMap L K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hV₀E) K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃)
    haveI : ValuativeExtension V₀ (IntermediateField.extendScalars hV₀E) :=
      ValuativeExtension.valuativeExtension_extendScalars hV₀E
    haveI : ValuativeExtension L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    Module.finrank L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) =
        Module.finrank V₀ (IntermediateField.extendScalars hV₀E) ∧
      ValuativeExtension.ramificationIdx L
          (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) =
        ValuativeExtension.ramificationIdx V₀ (IntermediateField.extendScalars hV₀E) ∧
      ValuativeExtension.inertiaDeg L
          (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) =
        ValuativeExtension.inertiaDeg V₀ (IntermediateField.extendScalars hV₀E) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hV₀F : V₀ ≤ F := hV₀.symm ▸ inf_le_left
  have hV₀Kr : V₀ ≤ absoluteRamificationField K := hV₀.symm ▸ inf_le_right
  let F_V : IntermediateField V₀ K̃ := IntermediateField.extendScalars hV₀F
  let E_V : IntermediateField V₀ K̃ := IntermediateField.extendScalars hV₀E
  let L_V : IntermediateField V₀ K̃ := IntermediateField.extendScalars hV₀L
  let Kr_V : IntermediateField V₀ K̃ := IntermediateField.extendScalars hV₀Kr
  have : FiniteDimensional K F_V :=
    ({ toFun := fun x ↦ ⟨x.1, x.2⟩
       invFun := fun x ↦ ⟨x.1, x.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : F ≃ₗ[K] F_V).finiteDimensional
  have : FiniteDimensional K E := by
    let : Algebra E F := RingHom.toAlgebra (IntermediateField.inclusion hEF).toRingHom
    have : IsScalarTower K E F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact FiniteDimensional.left K E F
  have : FiniteDimensional K E_V :=
    ({ toFun := fun x ↦ ⟨x.1, x.2⟩
       invFun := fun x ↦ ⟨x.1, x.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : E ≃ₗ[K] E_V).finiteDimensional
  have hF_V_fin : FiniteDimensional V₀ F_V := FiniteDimensional.right K V₀ F_V
  have hE_V_fin : FiniteDimensional V₀ E_V := FiniteDimensional.right K V₀ E_V
  have hKr_V_gal : IsGalois V₀ Kr_V := by
    let eKr : absoluteRamificationField K ≃ₐ[K] Kr_V :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have : Normal K Kr_V := Normal.of_algEquiv eKr
    have : Algebra.IsSeparable K Kr_V :=
      Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl K) eKr.toRingEquiv (by ext x; rfl)
    have hnorm : Normal V₀ Kr_V := Normal.tower_top_of_normal K V₀ Kr_V
    have hsep : Algebra.IsSeparable V₀ Kr_V :=
      ⟨fun x ↦ IsSeparable.tower_top V₀ (Algebra.IsSeparable.isSeparable K x)⟩
    exact ⟨⟩
  have hinf_V : F_V ⊓ Kr_V = ⊥ := by
    ext x
    rw [IntermediateField.mem_inf, IntermediateField.mem_bot]
    change x ∈ F ∧ x ∈ absoluteRamificationField K ↔ ∃ y : V₀, (y : K̃) = x
    rw [← IntermediateField.mem_inf, ← hV₀]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hld_FKr : F_V.LinearDisjoint Kr_V :=
    linearDisjoint_of_isGalois_of_inf_eq_bot hinf_V
  have hld_EL : E_V.LinearDisjoint L_V :=
    hld_FKr.of_le (fun _ hx ↦ hEF hx) (fun _ hx ↦ hL hx)
  have hFL_inf : (F ⊔ L) ⊓ absoluteRamificationField K = L := by
    have h1 := sup_inf_eq_right_of_linearDisjoint hld_FKr (show L_V ≤ Kr_V from fun _ hx ↦ hL hx)
    have h2 := congrArg (IntermediateField.restrictScalars K) h1
    rw [← IntermediateField.restrictScalars_inf, ← IntermediateField.restrictScalars_sup,
      IntermediateField.extendScalars_restrictScalars,
      IntermediateField.extendScalars_restrictScalars,
      IntermediateField.extendScalars_restrictScalars] at h2
    exact h2
  have hdeg : Module.finrank L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) =
      Module.finrank V₀ E_V := by
    have h1 := finrank_extendScalars_sup_eq_of_linearDisjoint hld_EL
    let eL : L_V ≃+* L :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hsup_eq : (E_V ⊔ L_V).restrictScalars K = E ⊔ L := by
      rw [← IntermediateField.restrictScalars_sup, IntermediateField.extendScalars_restrictScalars,
        IntermediateField.extendScalars_restrictScalars]
    have hsup_mem : ∀ x : K̃, x ∈ E_V ⊔ L_V ↔ x ∈ E ⊔ L := fun x ↦ by
      change x ∈ (E_V ⊔ L_V).restrictScalars K ↔ x ∈ E ⊔ L
      rw [hsup_eq]
    let eEL : IntermediateField.extendScalars (le_sup_right : L_V ≤ E_V ⊔ L_V) ≃+*
        IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L) :=
      { toFun := fun x ↦ ⟨x.1, (hsup_mem x.1).mp x.2⟩
        invFun := fun x ↦ ⟨x.1, (hsup_mem x.1).mpr x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [← Algebra.finrank_eq_of_equiv_equiv eL eEL rfl]
    exact h1
  let := ValuativeRel.comap (algebraMap V₀ K̃)
  let := ValuativeRel.comap (algebraMap L K̃)
  let := ValuativeRel.comap (algebraMap E_V K̃)
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  let := ValuativeRel.comap (algebraMap EL K̃)
  have hKV₀ : ValuativeExtension K V₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField V₀
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hV₀E_ext : ValuativeExtension V₀ E_V :=
    ValuativeExtension.valuativeExtension_extendScalars hV₀E
  let : Algebra V₀ L := RingHom.toAlgebra (IntermediateField.inclusion hV₀L).toRingHom
  have : IsScalarTower K V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLEL_ext : ValuativeExtension L EL :=
    ValuativeExtension.valuativeExtension_extendScalars le_sup_right
  let : Algebra V₀ EL := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨x.1, (hV₀L.trans le_sup_right) x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower V₀ L EL := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra E_V EL := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨x.1, (le_sup_left : E ≤ E ⊔ L) x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower V₀ E_V EL := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E_V EL K̃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hV₀EL_ext : ValuativeExtension V₀ EL :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hE_EL_ext : ValuativeExtension E_V EL :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  -- p-group and purely inseparable for EL / L and E_V / V₀
  obtain ⟨hp_EL_L, hpi_EL_L⟩ :=
    isPGroup_and_isPurelyInseparable_of_inf_ramificationField_eq hEF hL hFL_inf
  have hFV₀_inf : (F ⊔ V₀) ⊓ absoluteRamificationField K = V₀ := by
    rw [sup_eq_left.mpr hV₀F, hV₀]
  obtain ⟨hp_E_V₀', hpi_E_V₀'⟩ :=
    isPGroup_and_isPurelyInseparable_of_inf_ramificationField_eq hEF hV₀Kr hFV₀_inf
  have hEV₀_eq : E ⊔ V₀ = E := sup_eq_left.mpr hV₀E
  let eEV₀ : IntermediateField.extendScalars (le_sup_right : V₀ ≤ E ⊔ V₀) ≃ₐ[V₀] E_V :=
    IntermediateField.equivOfEq (by
      apply IntermediateField.restrictScalars_injective K
      simpa [E_V] using hEV₀_eq)
  have hp_E_V₀ : IsPGroup (ringExpChar 𝓀[K]) (ValuativeExtension.valueGroupQuotient V₀ E_V) := by
    let E₀ := IntermediateField.extendScalars (le_sup_right : V₀ ≤ E ⊔ V₀)
    let := ValuativeRel.comap (algebraMap E₀ K̃)
    have hV₀E₀ : ValuativeExtension V₀ E₀ :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    let : Algebra E₀ E_V := eEV₀.toRingHom.toAlgebra
    have hE₀E_V : ValuativeExtension E₀ E_V :=
      ⟨fun _ _ ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        rfl⟩
    have hsurj : Function.Surjective (ValuativeExtension.mapValueGroupWithZero E₀ E_V) := by
      intro γ
      obtain ⟨x', hx'⟩ := valuation_surjective (K := E_V) γ
      refine ⟨valuation E₀ (eEV₀.symm x'), ?_⟩
      rw [ValuativeExtension.mapValueGroupWithZero_valuation]
      change valuation E_V (eEV₀ (eEV₀.symm x')) = γ
      rw [eEV₀.apply_symm_apply, hx']
    let φ : (ValueGroupWithZero E₀)ˣ ≃* (ValueGroupWithZero E_V)ˣ :=
      MulEquiv.ofBijective
        (Units.map (ValuativeExtension.mapValueGroupWithZero E₀ E_V).toMonoidHom)
        ⟨Units.map_injective
            (ValuativeExtension.mapValueGroupWithZero_strictMono
              (A := E₀) (B := E_V)).injective,
         fun u' ↦ by
           obtain ⟨γ, hγ⟩ := hsurj u'.1
           have hγ0 : γ ≠ 0 := by rintro rfl; rw [map_zero] at hγ; exact u'.ne_zero hγ.symm
           exact ⟨Units.mk0 γ hγ0, Units.ext hγ⟩⟩
    have hmap : (ValuativeExtension.valueGroupSubgroup V₀ E₀).map φ.toMonoidHom =
        ValuativeExtension.valueGroupSubgroup V₀ E_V := by
      ext u
      simp only [Subgroup.mem_map, ValuativeExtension.valueGroupSubgroup, MonoidHom.mem_range]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
        refine ⟨w, Units.ext ?_⟩
        obtain ⟨a, ha⟩ := valuation_surjective (K := V₀) w.1
        change ValuativeExtension.mapValueGroupWithZero V₀ E_V w.1 =
          ValuativeExtension.mapValueGroupWithZero E₀ E_V
            (ValuativeExtension.mapValueGroupWithZero V₀ E₀ w.1)
        rw [← ha, ValuativeExtension.mapValueGroupWithZero_valuation,
          ValuativeExtension.mapValueGroupWithZero_valuation,
          ValuativeExtension.mapValueGroupWithZero_valuation]
        exact congrArg (valuation E_V) (eEV₀.commutes a).symm
      · rintro ⟨w, rfl⟩
        refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero V₀ E₀).toMonoidHom w,
          ⟨w, rfl⟩, Units.ext ?_⟩
        obtain ⟨a, ha⟩ := valuation_surjective (K := V₀) w.1
        change ValuativeExtension.mapValueGroupWithZero E₀ E_V
            (ValuativeExtension.mapValueGroupWithZero V₀ E₀ w.1) =
          ValuativeExtension.mapValueGroupWithZero V₀ E_V w.1
        rw [← ha, ValuativeExtension.mapValueGroupWithZero_valuation,
          ValuativeExtension.mapValueGroupWithZero_valuation,
          ValuativeExtension.mapValueGroupWithZero_valuation]
        exact congrArg (valuation E_V) (eEV₀.commutes a)
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, hk⟩ := hp_E_V₀' (QuotientGroup.mk (φ.symm u))
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk ⊢
    have hmem :
        φ ((φ.symm u) ^ ringExpChar 𝓀[K] ^ k) ∈ ValuativeExtension.valueGroupSubgroup V₀ E_V := by
      rw [← hmap]
      exact ⟨_, hk, rfl⟩
    simpa [map_pow] using hmem
  have hpi_E_V₀ : IsPurelyInseparable 𝓀[V₀] 𝓀[E_V] := by
    let E₀ := IntermediateField.extendScalars (le_sup_right : V₀ ≤ E ⊔ V₀)
    let := ValuativeRel.comap (algebraMap E₀ K̃)
    have hV₀E₀ : ValuativeExtension V₀ E₀ :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    have hvV₀ : ∀ x y : V₀, RingEquiv.refl V₀ x ≤ᵥ RingEquiv.refl V₀ y ↔ x ≤ᵥ y :=
      fun _ _ ↦ Iff.rfl
    have hvE₀ : ∀ x y : E₀, eEV₀.toRingEquiv x ≤ᵥ eEV₀.toRingEquiv y ↔ x ≤ᵥ y := fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
      rfl
    exact ValuativeExtension.AbsoluteIntersection.isPurelyInseparable_of_ringEquiv
      (ValuativeExtension.AbsoluteIntersection.residueFieldEquivOfRingEquiv
        (RingEquiv.refl V₀) hvV₀)
      (ValuativeExtension.AbsoluteIntersection.residueFieldEquivOfRingEquiv
        eEV₀.toRingEquiv hvE₀)
      (ValuativeExtension.AbsoluteIntersection.residueFieldEquivOfRingEquiv_comp
        (RingEquiv.refl V₀) eEV₀.toRingEquiv hvV₀ hvE₀ fun a ↦ eEV₀.commutes a)
      hpi_E_V₀'
  -- p'-group and separable for L / V₀ and EL / E_V
  have hp'_L_V₀ : IsPPrimeGroup (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupQuotient V₀ L) := by
    have hp'KL := isPPrimeGroup_valueGroupQuotient_of_le_absoluteRamificationField L hL
    have hle : ValuativeExtension.valueGroupSubgroup K L ≤
        ValuativeExtension.valueGroupSubgroup V₀ L := by
      rintro _ ⟨u, rfl⟩
      refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero K V₀).toMonoidHom u,
        Units.ext ?_⟩
      exact congrArg (fun f : _ →*₀ _ ↦ f u.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := V₀) (L := L))
    let qmap := QuotientGroup.map _ _ (MonoidHom.id _) (by simpa using hle)
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨m, hm_pos, hm_cop, hpow⟩ := hp'KL (QuotientGroup.mk u)
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    have := congrArg qmap hpow
    simpa [qmap] using this
  have hsep_L_V₀ : Algebra.IsSeparable 𝓀[V₀] 𝓀[L] := by
    have hsepKL : Algebra.IsSeparable 𝓀[K] 𝓀[L] := by
      simpa [ResidueFieldSeparable] using residueFieldSeparable_of_le_absoluteRamificationField L hL
    exact ⟨fun x ↦ IsSeparable.tower_top 𝓀[V₀] (Algebra.IsSeparable.isSeparable 𝓀[K] x)⟩
  have hp'_EL_E := isPPrimeGroup_of_le_sup_absoluteRamificationField hV₀E hL
  have hsep_EL_E := isSeparable_of_le_sup_absoluteRamificationField hV₀E hL
  -- Deduce e(EL / L) = e(E_V / V₀) and f(EL / L) = f(E_V / V₀)
  have he : ValuativeExtension.ramificationIdx L EL =
      ValuativeExtension.ramificationIdx V₀ E_V :=
    ramificationIdx_eq_of_diamond hp_EL_L hp'_EL_E hp_E_V₀ hp'_L_V₀
  have hf : ValuativeExtension.inertiaDeg L EL = ValuativeExtension.inertiaDeg V₀ E_V :=
    inertiaDeg_eq_of_diamond hpi_EL_L hsep_EL_E hpi_E_V₀ hsep_L_V₀
  exact ⟨hdeg, he, hf⟩

end ReducedCase

end ValuativeRel
