/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectTower

/-!
# Shifting the defect: the reduced case, part 1 (Kuhlmann, Lemma 11.78)

Value-group and residue-field consequences of `F ⊓ K^r = V₀` and the ramification-index and
inertia-degree diamond comparisons used in the reduced case of Lemma 11.78.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Lemma 11.78
  (Theorems 7.13, 7.16, 7.19; Lemma 7.7).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K


section ReducedCase

theorem isPGroup_of_ramificationField_eq_bot
    {F L : Type u} [Field F] [ValuativeRel F] [Field L] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] [Normal F L]
    (hram : ramificationField F (L := L) = ⊥) :
    IsPGroup (ringExpChar 𝓀[F]) (ValuativeExtension.valueGroupQuotient F L) := by
  have hp := ValuativeExtension.isPGroup_valueGroupQuotient_ramificationField (K := F) (L := L)
  let V := ramificationField F (L := L)
  let := ValuativeRel.comap (algebraMap V L)
  have hFV : ValuativeExtension F V :=
    ValuativeExtension.valuativeExtension_of_intermediateField V
  have hV_L : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hsub_eq : ValuativeExtension.valueGroupSubgroup V L =
      ValuativeExtension.valueGroupSubgroup F L := by
    ext u
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx⟩ := valuation_surjective (K := V) w.1
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact w.ne_zero hx.symm
      have hxbot : x.1 ∈ (⊥ : IntermediateField F L) := hram ▸ x.2
      obtain ⟨a, ha⟩ := hxbot
      have ha0 : a ≠ 0 := by rintro rfl; exact hx0 (Subtype.ext (by simpa using ha.symm))
      refine ⟨Units.mk0 (valuation F a) ((Valuation.ne_zero_iff _).mpr ha0), Units.ext ?_⟩
      change ValuativeExtension.mapValueGroupWithZero F L (valuation F a) =
        ValuativeExtension.mapValueGroupWithZero V L w.1
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, ← hx,
        ValuativeExtension.mapValueGroupWithZero_valuation]
      exact congrArg (valuation L) ha
    · rintro ⟨w, rfl⟩
      refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero F V).toMonoidHom w,
        Units.ext ?_⟩
      exact congrArg (fun f : _ →*₀ _ ↦ f w.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := V) (L := L))
  exact hp.of_equiv (QuotientGroup.quotientMulEquivOfEq hsub_eq)

theorem isPurelyInseparable_of_ramificationField_eq_bot
    {F L : Type u} [Field F] [ValuativeRel F] [Field L] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] [Normal F L]
    (hram : ramificationField F (L := L) = ⊥) :
    IsPurelyInseparable 𝓀[F] 𝓀[L] := by
  have hpi :=
    ValuativeExtension.isPurelyInseparable_residueField_ramificationField (K := F) (L := L)
  let V := ramificationField F (L := L)
  let := ValuativeRel.comap (algebraMap V L)
  have hFV : ValuativeExtension F V :=
    ValuativeExtension.valuativeExtension_of_intermediateField V
  have hV_L : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hV_eq : Function.Surjective (algebraMap 𝓀[F] 𝓀[V]) := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := (hram ▸ x.1.2 : (x.1 : L) ∈ (⊥ : IntermediateField F L))
    have ha_eq : algebraMap F V a = x.1 := Subtype.ext ha
    have ha_mem : a ∈ 𝒪[F] := by
      change ValuativeRel.valuation F a ≤ 1
      rw [← map_one (ValuativeRel.valuation F), ← (ValuativeRel.valuation F).vle_iff_le,
        ← ValuativeExtension.vle_iff_vle (A := F) (B := V), map_one, ha_eq,
        (ValuativeRel.valuation V).vle_iff_le, map_one]
      exact x.2
    refine ⟨IsLocalRing.residue 𝒪[F] ⟨a, ha_mem⟩, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[F] 𝒪[V])
        (IsLocalRing.residue 𝒪[F] ⟨a, ha_mem⟩) = IsLocalRing.residue 𝒪[V] x
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext ha_eq
  have hpi_FV : IsPurelyInseparable 𝓀[F] 𝓀[V] := by
    refine ⟨⟨fun y ↦ ?_⟩, fun y _ ↦ ?_⟩
    · obtain ⟨r, rfl⟩ := hV_eq y
      exact isIntegral_algebraMap
    · obtain ⟨r, rfl⟩ := hV_eq y
      exact ⟨r, rfl⟩
  exact IsPurelyInseparable.trans 𝓀[F] 𝓀[V] 𝓀[L]

/-- For `F / K` finite normal, `V₀ = F ⊓ K^r ≤ E ≤ F`, and `V₀ ≤ L ≤ K^r`,
`v(E ⊔ L) / v(L)` is a `p`-group and `𝓀[E ⊔ L] / 𝓀[L]` is purely inseparable. -/
theorem isPGroup_and_isPurelyInseparable_of_inf_ramificationField_eq
    {F E L : IntermediateField K K̃} [FiniteDimensional K F] [Normal K F]
    (hEF : E ≤ F) (hL : L ≤ absoluteRamificationField K)
    (hFL_inf : (F ⊔ L) ⊓ absoluteRamificationField K = L) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃)
    haveI : ValuativeExtension L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    IsPGroup (ringExpChar 𝓀[K])
        (ValuativeExtension.valueGroupQuotient L
          (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L))) ∧
      IsPurelyInseparable 𝓀[L]
        𝓀[IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)] := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  let FL := IntermediateField.extendScalars (le_sup_right : L ≤ F ⊔ L)
  let := ValuativeRel.comap (algebraMap EL K̃)
  let := ValuativeRel.comap (algebraMap FL K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hLKt : ValuativeExtension L K̃ := ValuativeExtension.of_comap L K̃
  have hL_EL : ValuativeExtension L EL :=
    ValuativeExtension.valuativeExtension_extendScalars le_sup_right
  have hL_FL : ValuativeExtension L FL :=
    ValuativeExtension.valuativeExtension_extendScalars le_sup_right
  have hFL_Kt : ValuativeExtension FL K̃ := ValuativeExtension.of_comap FL K̃
  have hFL_norm : Normal L FL := by
    have : Normal L K̃ := Normal.tower_top_of_normal K L K̃
    have hnc : IntermediateField.normalClosure L FL K̃ = FL := by
      refine le_antisymm ?_ (IntermediateField.le_normalClosure FL)
      rw [normalClosure_le_iff]
      intro f
      let σ : K̃ ≃ₐ[L] K̃ :=
        AlgEquiv.ofBijective (f.liftNormal K̃) (Normal.toIsAlgebraic.algHom_bijective _)
      have hsup : F ⊔ L ≤ (FL.comap σ.toAlgHom).restrictScalars K := by
        refine sup_le ?_ ?_
        · intro y hy
          change σ y ∈ F ⊔ L
          have h1 : (σ.restrictScalars K) y ∈ F := by
            have hcomm := AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) F ⟨y, hy⟩
            change ((σ.restrictScalars K).restrictNormal F ⟨y, hy⟩ : K̃) =
              (σ.restrictScalars K) y at hcomm
            rw [← hcomm]
            exact ((σ.restrictScalars K).restrictNormal F ⟨y, hy⟩).2
          exact (le_sup_left : F ≤ F ⊔ L) h1
        · intro y hy
          change σ y ∈ F ⊔ L
          have hσy : σ y = y := σ.commutes ⟨y, hy⟩
          rw [hσy]
          exact (le_sup_right : L ≤ F ⊔ L) hy
      rintro _ ⟨z, rfl⟩
      have hfz : f z = σ z.1 := by simpa [σ] using (AlgHom.liftNormal_commutes f K̃ z).symm
      change f z ∈ FL
      rw [hfz]
      exact hsup z.2
    exact Normal.of_algEquiv (IntermediateField.equivOfEq hnc)
  have hram_FL : ramificationField L (L := FL) = ⊥ := by
    have hinf := ramificationField_inf_eq_lift (K := L) (L := K̃) FL
    have hram_L := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
    have hram_L_eq : (ramificationField L (L := K̃)).restrictScalars K =
        absoluteRamificationField K := by
      rw [hram_L, sup_eq_right.mpr hL]
    have hlift_eq : (IntermediateField.lift (ramificationField L (L := FL))).restrictScalars K =
        L := by
      rw [← hinf]
      change (ramificationField L (L := K̃)).restrictScalars K ⊓ FL.restrictScalars K = L
      rw [hram_L_eq, IntermediateField.extendScalars_restrictScalars, inf_comm, hFL_inf]
    refine le_antisymm ?_ bot_le
    intro x hx
    have hxL : (x : K̃) ∈ L := by
      have : (x : K̃) ∈
          (IntermediateField.lift (ramificationField L (L := FL))).restrictScalars K :=
        ⟨x, hx, rfl⟩
      rwa [hlift_eq] at this
    exact ⟨⟨(x : K̃), hxL⟩, rfl⟩
  have hcharL : ringExpChar 𝓀[L] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[L] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective _
    exact ringExpChar.eq 𝓀[L] (ringExpChar 𝓀[K])
  have hp_FL : IsPGroup (ringExpChar 𝓀[K]) (ValuativeExtension.valueGroupQuotient L FL) := by
    rw [← hcharL]
    exact isPGroup_of_ramificationField_eq_bot hram_FL
  have hpi_FL : IsPurelyInseparable 𝓀[L] 𝓀[FL] :=
    isPurelyInseparable_of_ramificationField_eq_bot hram_FL
  have hEL_le : E ⊔ L ≤ F ⊔ L := sup_le_sup_right hEF L
  let : Algebra EL FL := RingHom.toAlgebra (IntermediateField.inclusion hEL_le).toRingHom
  have : IsScalarTower L EL FL := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hEL_FL : ValuativeExtension EL FL :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  refine ⟨?_, IsPurelyInseparable.tower_bot 𝓀[L] 𝓀[EL] 𝓀[FL]⟩
  let φ : (ValueGroupWithZero EL)ˣ →* (ValueGroupWithZero FL)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero EL FL).toMonoidHom
  have hle : ValuativeExtension.valueGroupSubgroup L EL ≤
      (ValuativeExtension.valueGroupSubgroup L FL).comap φ := by
    rintro _ ⟨u, rfl⟩
    exact ⟨u, Units.ext (congrArg (fun f : _ →*₀ _ ↦ f u.1)
      (ValuativeExtension.mapValueGroupWithZero_comp (K := L) (F := EL) (L := FL))).symm⟩
  let ψ : ValuativeExtension.valueGroupQuotient L EL →*
      ValuativeExtension.valueGroupQuotient L FL :=
    QuotientGroup.map _ _ φ hle
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [show ψ (QuotientGroup.mk u) = QuotientGroup.mk (φ u) from rfl,
      QuotientGroup.eq_one_iff] at hq
    rw [QuotientGroup.eq_one_iff]
    rcases hq with ⟨v, hv⟩
    refine ⟨v, ?_⟩
    apply Units.map_injective
      (f := (ValuativeExtension.mapValueGroupWithZero EL FL).toMonoidHom)
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := EL) (B := FL)).injective
    rw [← hv]
    exact Units.ext (congrArg (fun f : _ →*₀ _ ↦ f v.1)
      (ValuativeExtension.mapValueGroupWithZero_comp (K := L) (F := EL) (L := FL)))
  exact hp_FL.of_injective ψ hinj

theorem ramificationIdx_eq_of_diamond
    {F E L EL : Type u} [Field F] [ValuativeRel F] [Field E] [ValuativeRel E]
    [Field L] [ValuativeRel L] [Field EL] [ValuativeRel EL]
    [Algebra F E] [ValuativeExtension F E]
    [Algebra F L] [ValuativeExtension F L]
    [Algebra F EL] [ValuativeExtension F EL]
    [Algebra E EL] [ValuativeExtension E EL] [IsScalarTower F E EL]
    [Algebra L EL] [ValuativeExtension L EL] [IsScalarTower F L EL]
    {p : ℕ}
    (hp_L_EL : IsPGroup p (ValuativeExtension.valueGroupQuotient L EL))
    (hp'_E_EL : IsPPrimeGroup p (ValuativeExtension.valueGroupQuotient E EL))
    (hp_F_E : IsPGroup p (ValuativeExtension.valueGroupQuotient F E))
    (hp'_F_L : IsPPrimeGroup p (ValuativeExtension.valueGroupQuotient F L)) :
    ValuativeExtension.ramificationIdx L EL = ValuativeExtension.ramificationIdx F E := by
  let HK := ValuativeExtension.valueGroupSubgroup F EL
  let HE := ValuativeExtension.valueGroupSubgroup E EL
  let HL := ValuativeExtension.valueGroupSubgroup L EL
  have hKE : HK ≤ HE := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (ValuativeExtension.mapValueGroupWithZero F E).toMonoidHom u,
      Units.ext (congrArg (fun f : _ →*₀ _ ↦ f u.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := E) (L := EL)))⟩
  have hKL_sub : HK ≤ HL := by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (ValuativeExtension.mapValueGroupWithZero F L).toMonoidHom u,
      Units.ext (congrArg (fun f : _ →*₀ _ ↦ f u.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := L) (L := EL)))⟩
  let ιE : (ValueGroupWithZero E)ˣ →* (ValueGroupWithZero EL)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero E EL).toMonoidHom
  let eE : (ValueGroupWithZero E)ˣ ≃* HE :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict ιE)
      ⟨fun _ _ h ↦ Units.map_injective
          (ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := EL)).injective
          (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have hmapE : (ValuativeExtension.valueGroupSubgroup F E).map eE.toMonoidHom =
      HK.subgroupOf HE := by
    ext ⟨γ, u, hu⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, eE, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hv⟩
      refine ⟨w, ?_⟩
      have h1 := congrArg (fun z : HE ↦ z.1.1) hv
      have hcomp := congrArg (fun f : _ →*₀ _ ↦ f w.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := E) (L := EL))
      exact Units.ext (hcomp.symm.trans h1)
    · rintro ⟨w, hw⟩
      refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero F E).toMonoidHom w,
        ⟨w, rfl⟩, Subtype.ext (Units.ext ?_)⟩
      have hcomp := congrArg (fun f : _ →*₀ _ ↦ f w.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := E) (L := EL))
      exact hcomp.trans (congrArg Units.val hw)
  let ιL : (ValueGroupWithZero L)ˣ →* (ValueGroupWithZero EL)ˣ :=
    Units.map (ValuativeExtension.mapValueGroupWithZero L EL).toMonoidHom
  let eL : (ValueGroupWithZero L)ˣ ≃* HL :=
    MulEquiv.ofBijective (MonoidHom.rangeRestrict ιL)
      ⟨fun _ _ h ↦ Units.map_injective
          (ValuativeExtension.mapValueGroupWithZero_strictMono (A := L) (B := EL)).injective
          (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  have hmapL : (ValuativeExtension.valueGroupSubgroup F L).map eL.toMonoidHom =
      HK.subgroupOf HL := by
    ext ⟨γ, u, hu⟩
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, eL, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, hv⟩
      refine ⟨w, ?_⟩
      have h1 := congrArg (fun z : HL ↦ z.1.1) hv
      have hcomp := congrArg (fun f : _ →*₀ _ ↦ f w.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := L) (L := EL))
      exact Units.ext (hcomp.symm.trans h1)
    · rintro ⟨w, hw⟩
      refine ⟨Units.map (ValuativeExtension.mapValueGroupWithZero F L).toMonoidHom w,
        ⟨w, rfl⟩, Subtype.ext (Units.ext ?_)⟩
      have hcomp := congrArg (fun f : _ →*₀ _ ↦ f w.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := F) (F := L) (L := EL))
      exact hcomp.trans (congrArg Units.val hw)
  have hpE_sub : IsPGroup p (HE ⧸ HK.subgroupOf HE) :=
    hp_F_E.of_equiv (QuotientGroup.congr _ _ eE hmapE)
  have hp'L_sub : IsPPrimeGroup p (HL ⧸ HK.subgroupOf HL) := by
    let eqL := QuotientGroup.congr _ _ eL hmapL
    intro q
    obtain ⟨m, hm_pos, hm_cop, hpow⟩ := hp'_F_L (eqL.symm q)
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    have := congrArg eqL hpow
    simpa using this
  have hind := index_eq_of_isPGroup_of_isPPrimeGroup hKE hKL_sub hp_L_EL hp'_E_EL hpE_sub hp'L_sub
  have hind_E : (HK.subgroupOf HE).index = ValuativeExtension.ramificationIdx F E := by
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card, Subgroup.index_eq_card]
    exact (Nat.card_congr (QuotientGroup.congr _ _ eE hmapE).toEquiv).symm
  rw [ValuativeExtension.ramificationIdx, hind, hind_E]

theorem inertiaDeg_eq_of_diamond
    {F E L EL : Type u} [Field F] [ValuativeRel F] [Field E] [ValuativeRel E]
    [Field L] [ValuativeRel L] [Field EL] [ValuativeRel EL]
    [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E]
    [Algebra F L] [ValuativeExtension F L]
    [Algebra F EL] [ValuativeExtension F EL]
    [Algebra E EL] [ValuativeExtension E EL] [IsScalarTower F E EL]
    [Algebra L EL] [ValuativeExtension L EL] [IsScalarTower F L EL]
    (hpi_L_EL : IsPurelyInseparable 𝓀[L] 𝓀[EL])
    (hsep_E_EL : Algebra.IsSeparable 𝓀[E] 𝓀[EL])
    (hpi_F_E : IsPurelyInseparable 𝓀[F] 𝓀[E])
    (hsep_F_L : Algebra.IsSeparable 𝓀[F] 𝓀[L]) :
    ValuativeExtension.inertiaDeg L EL = ValuativeExtension.inertiaDeg F E := by
  let kE : IntermediateField 𝓀[F] 𝓀[EL] :=
    (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[EL]).fieldRange
  let kL : IntermediateField 𝓀[F] 𝓀[EL] :=
    (IsScalarTower.toAlgHom 𝓀[F] 𝓀[L] 𝓀[EL]).fieldRange
  let ekE : 𝓀[E] ≃ₐ[𝓀[F]] kE :=
    AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[EL])
  let ekL : 𝓀[L] ≃ₐ[𝓀[F]] kL :=
    AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom 𝓀[F] 𝓀[L] 𝓀[EL])
  have : FiniteDimensional 𝓀[F] 𝓀[E] :=
    ValuativeExtension.finite_residueField_extension (K := F) (L := E)
  have hkE_fin : FiniteDimensional 𝓀[F] kE := ekE.toLinearEquiv.finiteDimensional
  have hkE_pi : IsPurelyInseparable 𝓀[F] kE :=
    ⟨Algebra.IsIntegral.of_finite 𝓀[F] kE, fun x hx ↦ by
      obtain ⟨a, rfl⟩ := ekE.surjective x
      have ha : IsSeparable 𝓀[F] a := by
        rwa [IsSeparable, ← minpoly.algHom_eq ekE.toAlgHom ekE.injective]
      obtain ⟨r, hr⟩ := IsPurelyInseparable.inseparable' a ha
      exact ⟨r, by simpa using congrArg ekE hr⟩⟩
  have hkL_sep : Algebra.IsSeparable 𝓀[F] kL :=
    Algebra.IsSeparable.of_equiv_equiv (RingEquiv.refl 𝓀[F]) ekL.toRingEquiv (by ext x; simp)
  have hkL_EL_pi : IsPurelyInseparable kL 𝓀[EL] := by
    refine ⟨⟨fun x ↦ ?_⟩, fun x hx ↦ ?_⟩
    · obtain ⟨p, hp_monic, hp_eval⟩ :=
        (IsPurelyInseparable.isIntegral (F := 𝓀[L]) (E := 𝓀[EL])).isIntegral x
      refine ⟨p.map ekL.toRingHom, hp_monic.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hp_eval
    · have hmin_eq : (minpoly 𝓀[L] x).map ekL.toRingHom = minpoly kL x := by
        have hint : IsIntegral 𝓀[L] x :=
          (IsPurelyInseparable.isIntegral (F := 𝓀[L]) (E := 𝓀[EL])).isIntegral x
        apply minpoly.eq_of_irreducible_of_monic
        · exact (minpoly.irreducible hint).map (Polynomial.mapEquiv ekL.toRingEquiv)
        · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          exact minpoly.aeval 𝓀[L] x
        · exact (minpoly.monic hint).map _
      have hx' : IsSeparable 𝓀[L] x := by
        have hsep_map : ((minpoly 𝓀[L] x).map ekL.toRingHom).Separable := by
          rw [hmin_eq]
          exact hx
        have hsep_back := Polynomial.Separable.map (f := ekL.symm.toRingHom) hsep_map
        rw [Polynomial.map_map] at hsep_back
        have hcomp : ekL.symm.toRingHom.comp ekL.toRingHom = RingHom.id _ := by
          ext a; exact ekL.symm_apply_apply a
        rwa [hcomp, Polynomial.map_id] at hsep_back
      obtain ⟨r, hr⟩ := IsPurelyInseparable.inseparable' (F := 𝓀[L]) x hx'
      exact ⟨ekL r, hr⟩
  have hkE_EL_sep : Algebra.IsSeparable kE 𝓀[EL] :=
    ⟨fun x ↦ by
      have hx := Algebra.IsSeparable.isSeparable 𝓀[E] x
      have heq : (minpoly 𝓀[E] x).map ekE.toRingHom = minpoly kE x := by
        apply minpoly.eq_of_irreducible_of_monic
        · exact (minpoly.irreducible (Algebra.IsSeparable.isIntegral 𝓀[E] x)).map
            (Polynomial.mapEquiv ekE.toRingEquiv)
        · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          exact minpoly.aeval 𝓀[E] x
        · exact (minpoly.monic (Algebra.IsSeparable.isIntegral 𝓀[E] x)).map _
      rw [IsSeparable, ← heq]
      exact Polynomial.Separable.map hx⟩
  have hfin := finrank_eq_of_isPurelyInseparable_of_isSeparable (A := kE) (B := kL)
  have hf_L : Module.finrank 𝓀[L] 𝓀[EL] = Module.finrank kL 𝓀[EL] :=
    Algebra.finrank_eq_of_equiv_equiv ekL.toRingEquiv (RingEquiv.refl 𝓀[EL]) rfl
  change Module.finrank 𝓀[L] 𝓀[EL] = Module.finrank 𝓀[F] 𝓀[E]
  rw [hf_L, hfin, ← ekE.toLinearEquiv.finrank_eq]

end ReducedCase

end ValuativeRel
