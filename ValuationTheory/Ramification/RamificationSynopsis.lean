/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationProPPrime

/-!
# Defectlessness inside the ramification field (Kuhlmann, Corollary 7.22)

This file proves **Kuhlmann, Corollary 7.22**
(`finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`,
`isDefectlessIn_of_le_ramificationField`, `natCard_extensions_eq_one_of_decompositionField_le`),
and re-exports **Kuhlmann, Corollary 7.21** from `RamificationProPPrime.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Corollary 7.22.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Corollary722

/-- Core of **Kuhlmann, Corollary 7.22**: if `E/F` is a finite normal valuative extension whose
ramification field is `⊤`, then `[E : F] = e · f · g` and `E/F` is defectless. -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [Normal F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    (hV : ValuativeRel.ramificationField F (L := E) = ⊤) :
    Module.finrank F E =
      ramificationIdx F E * inertiaDeg F E * Nat.card (ValuativeRel.extensions F E) := by
  let Z := ValuativeRel.decompositionField F (L := E)
  let T := ValuativeRel.inertiaField F (L := E)
  let TZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := F) (L := E))
  have hZleT : Z ≤ T := ValuativeRel.decompositionField_le_inertiaField
  let : Algebra Z T := RingHom.toAlgebra (IntermediateField.inclusion hZleT).toRingHom
  have : IsScalarTower F Z T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Z T E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let := ValuativeRel.comap (algebraMap Z E)
  let := ValuativeRel.comap (algebraMap T E)
  let := ValuativeRel.comap (algebraMap TZ E)
  have hFZ : ValuativeExtension F Z := valuativeExtension_of_intermediateField Z
  have hFT : ValuativeExtension F T := valuativeExtension_of_intermediateField T
  have hZE : ValuativeExtension Z E := ValuativeExtension.of_comap Z E
  have hTE : ValuativeExtension T E := ValuativeExtension.of_comap T E
  have hZT : ValuativeExtension Z T :=
    { vle_iff_vle := fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        rfl }
  have hZTZ : ValuativeExtension Z TZ := valuativeExtension_extendScalars hZleT
  have hZ_imm : IsImmediate F Z := ValuativeRel.isImmediate_decompositionField (K := F) (L := E)
  have he_FZ : ramificationIdx F Z = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hZ_imm).1
  have hf_FZ : inertiaDeg F Z = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hZ_imm).2
  have hg_Z : Module.finrank F Z = Nat.card (ValuativeRel.extensions F E) :=
    (ValuativeRel.natCard_extensions_eq_finrank_decompositionField (K := F) (L := E)).symm
  have hT_gal : IsGalois Z TZ :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField
      (ValuativeRel.valuation E).valuationSubring
  have hdeg_TZ : Module.finrank Z TZ = inertiaDeg Z TZ :=
    finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField (K := F) (L := E) le_rfl hZleT le_rfl
  have he_FT : ramificationIdx F T = 1 :=
    ramificationIdx_eq_one_iff.mpr (mapValueGroupWithZero_inertiaField_surjective (K := F) (L := E))
  have he_ZT : ramificationIdx Z T = 1 := by
    have hmul := ramificationIdx_mul_ramificationIdx (K := F) (F := Z) (L := T)
    rw [he_FZ, one_mul, he_FT] at hmul
    exact hmul
  have hfin_ZT : Module.finrank Z T = inertiaDeg Z T := by
    have eTTZ : T ≃ₐ[Z] TZ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hfin1 : Module.finrank Z T = Module.finrank Z TZ := eTTZ.toLinearEquiv.finrank_eq
    have hf1 : inertiaDeg Z T = inertiaDeg Z TZ := rfl
    rw [hfin1, hf1, hdeg_TZ]
  have hsep_E : Algebra.IsSeparable F E := by
    have hle : (⊤ : IntermediateField F E) ≤ separableClosure F E := by
      rw [← hV]
      exact fun _ hx ↦ hx.2
    exact ⟨fun x ↦ mem_separableClosure_iff.mp (hle trivial)⟩
  have hgal_FE : IsGalois F E := { to_isSeparable := hsep_E, to_normal := inferInstance }
  have hgal_TE : IsGalois T E := IsGalois.tower_top_of_isGalois F T E
  have hGi_TE : ValuativeRel.inertiaGroup T (L := E) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    change σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup T
    rw [ValuationSubring.mem_inertiaGroup_iff]
    let e := ValuativeRel.fixingSubgroupEquivContinuous T
    have hσF : (e.symm σ).1 ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F := by
      rw [← ValuationSubring.fixingSubgroup_inertiaField]
      exact (e.symm σ).2
    intro x hx
    exact (ValuationSubring.mem_inertiaGroup_iff.mp hσF) x hx
  have hcop_TE : Nat.Coprime (Module.finrank T E) (ringExpChar 𝓀[T]) := by
    let VT := IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := F) (L := E))
    have eVTE : VT ≃ₐ[T] E :=
      { toFun := fun x ↦ x.1
        invFun := fun x ↦
          ⟨x, by change x ∈ ValuativeRel.ramificationField F (L := E); rw [hV]; trivial⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[F] := by
      have : ExpChar 𝓀[T] (ringExpChar 𝓀[F]) :=
        expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[T]).injective (ringExpChar 𝓀[F])
      exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[F])
    have hgalTV : IsGalois T VT :=
      ValuationSubring.isGalois_ramificationField_over_inertiaField
        (ValuativeRel.valuation E).valuationSubring
    rw [hcharT, ← eVTE.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank T VT]
    exact coprime_card_gal_ramificationField_over_inertiaField (K := F) (L := E)
  obtain ⟨hdeg_TE, hf_TE, _, _, _⟩ := tame_finite_galois_core (F := T) (E := E) hGi_TE hcop_TE
  have hfin_tower : Module.finrank F E =
      Module.finrank F Z * Module.finrank Z T * Module.finrank T E := by
    rw [Module.finrank_mul_finrank F Z T, Module.finrank_mul_finrank F T E]
  have he_tower : ramificationIdx F E = ramificationIdx T E := by
    rw [← ramificationIdx_mul_ramificationIdx (K := F) (F := T) (L := E), he_FT, one_mul]
  have hf_tower : inertiaDeg F E = inertiaDeg Z T := by
    rw [← inertiaDeg_mul_inertiaDeg (K := F) (F := T) (L := E), hf_TE, mul_one,
      ← inertiaDeg_mul_inertiaDeg (K := F) (F := Z) (L := T), hf_FZ, one_mul]
  rw [hfin_tower, hg_Z, hfin_ZT, hdeg_TE, he_tower, hf_tower]
  ring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]

/-- **Kuhlmann, Corollary 7.22** (`[K₁ : K₀] = e · f · g`): for any finite normal intermediate
extension `K ≤ K₀ ≤ K₁ ≤ V` inside the ramification field `V`,
`[K₁ : K₀] = ramificationIdx K₀ K₁ * inertiaDeg K₀ K₁ * Nat.card (extensions K₀ K₁)`. -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField
    {K₀ K₁ : IntermediateField K L}
    (h01 : K₀ ≤ K₁) (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)]
    [Normal K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Module.finrank K₀ (IntermediateField.extendScalars h01) =
      ramificationIdx K₀ (IntermediateField.extendScalars h01) *
        inertiaDeg K₀ (IntermediateField.extendScalars h01) *
        Nat.card (ValuativeRel.extensions K₀ (IntermediateField.extendScalars h01)) := by
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap E₁ L)
  have hK₀L : ValuativeExtension K₀ L := ValuativeExtension.of_comap K₀ L
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hV_K₀ : (ValuativeRel.ramificationField K₀ (L := L)).restrictScalars K =
      ValuativeRel.ramificationField K (L := L) := by
    rw [ValuativeRel.ramificationField_intermediateField_restrictScalars (K := K) (L := L) K₀,
      sup_eq_right.mpr (h01.trans hK₁V)]
  have hE₁_le_VK₀ : E₁ ≤ ValuativeRel.ramificationField K₀ (L := L) := fun x hx ↦ by
    have hxV : x ∈ ValuativeRel.ramificationField K (L := L) := hK₁V hx
    rw [← hV_K₀] at hxV
    exact hxV
  have hVE₁ : ValuativeRel.ramificationField K₀ (L := E₁) = ⊤ := by
    have hinf := ValuativeRel.ramificationField_inf_eq_lift (K := K₀) (L := L) E₁
    rw [inf_eq_right.mpr hE₁_le_VK₀] at hinf
    rw [eq_top_iff]
    intro x _
    have hx : (x : L) ∈ IntermediateField.lift (ValuativeRel.ramificationField K₀ (L := E₁)) := by
      rw [← hinf]
      exact x.2
    exact (IntermediateField.mem_lift x).mp hx
  exact finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top
    (F := K₀) (E := E₁) hVE₁

/-- **Kuhlmann, Corollary 7.22** (defectlessness): every finite normal intermediate extension
`K ≤ K₀ ≤ K₁ ≤ V` is defectless (`ValuativeRel.IsDefectlessIn K₀ K₁`). -/
theorem isDefectlessIn_of_le_ramificationField
    {K₀ K₁ : IntermediateField K L}
    (h01 : K₀ ≤ K₁) (hK₁V : K₁ ≤ ValuativeRel.ramificationField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)]
    [Normal K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) := by
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
  have : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
    valuativeExtension_extendScalars h01
  have hiff :=
    ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_normal
      (K := K₀) (L := IntermediateField.extendScalars h01)
  rw [hiff]
  exact (finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField
    h01 hK₁V).symm

/-- **Kuhlmann, Corollary 7.22** (`g = 1` when `Z ≤ K₀`): for any finite normal intermediate
extension `Z ≤ K₀ ≤ K₁ ≤ L`, there is a unique extension of the valuation from `K₀` to `K₁`. -/
theorem natCard_extensions_eq_one_of_decompositionField_le
    {K₀ K₁ : IntermediateField K L}
    (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (h01 : K₀ ≤ K₁)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)]
    [Normal K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) L)
    Nat.card (ValuativeRel.extensions K₀ (IntermediateField.extendScalars h01)) = 1 := by
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap E₁ L)
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hZK₀_bot : ValuativeRel.decompositionField K₀ (L := L) = ⊥ := by
    have h1 :=
      ValuativeRel.decompositionField_intermediateField_restrictScalars (K := K) (L := L) K₀
    rw [sup_eq_left.mpr hZK₀] at h1
    ext x
    constructor
    · intro hx; exact IntermediateField.mem_bot.mpr ⟨⟨x, h1 ▸ hx⟩, rfl⟩
    · intro hx; obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      exact (ValuativeRel.decompositionField K₀ (L := L)).algebraMap_mem c
  have hZE₁_bot : ValuativeRel.decompositionField K₀ (L := E₁) = ⊥ := by
    have hinf := ValuativeRel.decompositionField_inf_eq_lift (K := K₀) (L := L) E₁
    rw [hZK₀_bot, bot_inf_eq] at hinf
    rw [eq_bot_iff]
    intro x hx
    have hxl : (x : L) ∈ (⊥ : IntermediateField K₀ L) := by
      rw [hinf]
      exact (IntermediateField.mem_lift x).mpr hx
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxl
    exact IntermediateField.mem_bot.mpr ⟨c, Subtype.ext hc⟩
  rw [ValuativeRel.natCard_extensions_eq_finrank_decompositionField (K := K₀) (L := E₁),
    hZE₁_bot, IntermediateField.finrank_bot]

end Corollary722

end ValuativeExtension
