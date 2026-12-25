/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteIntersectionRamificationResidue

/-!
# Intersection with the absolute ramification field, part 2 (Kuhlmann, Lemma 7.32(b))

Internal degree-formula lemmas for finite extensions `L / K` lying between the absolute inertia
field and the absolute ramification field (namespace `ValuativeExtension.AbsoluteIntersection`),
used in the proof of **Kuhlmann, Lemma 7.32(b)** in `AbsoluteIntersectionRamificationPGroup` and
`AbsoluteIntersectionRamification`. This file contains no public statements.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(b).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

open AbsoluteIntersection

section RamificationIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

namespace AbsoluteIntersection

/-- For a normal extension `N` of `K` inside `AlgebraicClosure K` and `V = N ⊓ K^r ≤ M ≤ N`,
`valueGroupQuotient V M` is a `p`-group for `p = ringExpChar 𝓀[K]` (by Lemma 7.31 + Thm 7.16). -/
theorem isPGroup_valueGroupQuotient_of_inf_absoluteRamificationField_le
    {N M : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (hVM : N ⊓ ValuativeRel.absoluteRamificationField K ≤ M) (hMN : M ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
    letI : Algebra (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      RingHom.toAlgebra (IntermediateField.inclusion hVM).toRingHom
    haveI : ValuativeExtension (N ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) M :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸
        valueGroupSubgroup (N ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) M) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let V : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteRamificationField K
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
  have hKN : ValuativeExtension K N := valuativeExtension_of_intermediateField N
  let : Algebra V M := RingHom.toAlgebra (IntermediateField.inclusion hVM).toRingHom
  let : Algebra M N := RingHom.toAlgebra (IntermediateField.inclusion hMN).toRingHom
  let : Algebra V N :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V ≤ N)).toRingHom
  have : IsScalarTower V M N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hVM_ext : ValuativeExtension V M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hMN_ext : ValuativeExtension M N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVN_ext : ValuativeExtension V N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  let VN : IntermediateField K N := ValuativeRel.ramificationField K (L := N)
  let := ValuativeRel.comap (algebraMap VN N)
  have hVNN : ValuativeExtension VN N := ValuativeExtension.of_comap VN N
  have hlift : V = IntermediateField.lift VN := by
    change N ⊓ ValuativeRel.absoluteRamificationField K = IntermediateField.lift VN
    rw [inf_comm]
    exact ValuativeRel.absoluteRamificationField_inf_eq_lift N
  have hp_N : IsPGroup (ringExpChar 𝓀[K])
      ((ValuativeRel.ValueGroupWithZero N)ˣ ⧸ valueGroupSubgroup VN N) :=
    isPGroup_valueGroupQuotient_ramificationField (K := K) (L := N)
  have hsub_eq : valueGroupSubgroup V N = valueGroupSubgroup VN N := by
    ext γ
    simp only [valueGroupSubgroup, MonoidHom.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := V) u.1
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
      have hx_mem : x.1 ∈ IntermediateField.lift VN := hlift ▸ x.2
      obtain ⟨y, hy, hyx⟩ := hx_mem
      let yVN : VN := ⟨y, hy⟩
      have hy0 : yVN ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by
        have h1 : y = 0 := congrArg (Subtype.val : VN → N) h0
        rw [← hyx, h1]; rfl))
      refine ⟨Units.mk0 (ValuativeRel.valuation VN yVN) ((Valuation.ne_zero_iff _).mpr hy0),
        Units.ext ?_⟩
      change mapValueGroupWithZero VN N (ValuativeRel.valuation VN yVN) =
        mapValueGroupWithZero V N u.1
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation N) (Subtype.ext hyx)
    · rintro ⟨u, rfl⟩
      obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := VN) u.1
      have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
      let xV : V := ⟨x.1.1, hlift ▸ ⟨x.1, x.2, rfl⟩⟩
      have hxV0 : xV ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (Subtype.ext
        (congrArg (Subtype.val : V → AlgebraicClosure K) h0)))
      refine ⟨Units.mk0 (ValuativeRel.valuation V xV) ((Valuation.ne_zero_iff _).mpr hxV0),
        Units.ext ?_⟩
      change mapValueGroupWithZero V N (ValuativeRel.valuation V xV) =
        mapValueGroupWithZero VN N u.1
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation]
      rfl
  let ι : (ValuativeRel.ValueGroupWithZero M)ˣ →* (ValuativeRel.ValueGroupWithZero N)ˣ :=
    Units.map (mapValueGroupWithZero M N).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (mapValueGroupWithZero_strictMono (A := M) (B := N)).injective
  let f : ((ValuativeRel.ValueGroupWithZero M)ˣ ⧸ valueGroupSubgroup V M) →*
      ((ValuativeRel.ValueGroupWithZero N)ˣ ⧸ valueGroupSubgroup VN N) :=
    QuotientGroup.map (valueGroupSubgroup V M) (valueGroupSubgroup VN N) ι (by
      rw [← hsub_eq]
      rintro _ ⟨u, rfl⟩
      refine ⟨u, Units.ext ?_⟩
      change mapValueGroupWithZero V N u.1 =
        mapValueGroupWithZero M N (mapValueGroupWithZero V M u.1)
      exact (congrArg (fun g : _ →*₀ _ ↦ g u.1)
        (mapValueGroupWithZero_comp (K := V) (F := M) (L := N))).symm)
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    intro q hq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    have hmem : ι u ∈ valueGroupSubgroup VN N := (QuotientGroup.eq_one_iff (ι u)).mp hq
    rw [← hsub_eq] at hmem
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, hι_inj ?_⟩
    rw [← hv]
    apply Units.ext
    change mapValueGroupWithZero M N (mapValueGroupWithZero V M v.1) =
      mapValueGroupWithZero V N v.1
    exact congrArg (fun g : _ →*₀ _ ↦ g v.1) (mapValueGroupWithZero_comp (K := V) (F := M) (L := N))
  exact hp_N.of_injective f hf_inj

end AbsoluteIntersection

open AbsoluteIntersection

/-- For a henselian base `F`, a normal extension `Ω / F`, and a finite normal intermediate field
`E ≤ ramificationField F Ω`, we have `[E : F] = ramificationIdx F E * inertiaDeg F E` and
`𝓀[E] / 𝓀[F]` is separable. -/
private theorem finrank_eq_ramificationIdx_mul_inertiaDeg_and_isSeparable_of_le_ramificationField
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    [ValuativeRel F] [ValuativeRel Ω] [ValuativeExtension F Ω] [ValuativeRel.IsHenselian F]
    (E : IntermediateField F Ω) [FiniteDimensional F E] [Normal F E]
    (hE : E ≤ ValuativeRel.ramificationField F (L := Ω)) :
    letI := ValuativeRel.comap (algebraMap E Ω)
    haveI : ValuativeExtension F E := valuativeExtension_of_intermediateField E
    Module.finrank F E = ramificationIdx F E * inertiaDeg F E ∧ Algebra.IsSeparable 𝓀[F] 𝓀[E] := by
  let := ValuativeRel.comap (algebraMap E Ω)
  have hFE : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  constructor
  · let Ebot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField F Ω) ≤ E)
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F Ω) Ω)
    let := ValuativeRel.comap (algebraMap Ebot Ω)
    have : ValuativeExtension (⊥ : IntermediateField F Ω) Ebot :=
      valuativeExtension_extendScalars bot_le
    let eAlg : E ≃ₐ[F] Ebot :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have hfin_bot : FiniteDimensional (⊥ : IntermediateField F Ω) Ebot := by
      have : FiniteDimensional F Ebot := eAlg.toLinearEquiv.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite F _ _
    have hnorm_bot : Normal (⊥ : IntermediateField F Ω) Ebot := by
      have : Normal F Ebot := Normal.of_algEquiv eAlg
      exact Normal.tower_top_of_normal F _ Ebot
    have hdef_bot : ValuativeRel.IsDefectlessIn (⊥ : IntermediateField F Ω) Ebot :=
      isDefectlessIn_of_le_ramificationField (K := F) (L := Ω) bot_le hE
    let eBot : (⊥ : IntermediateField F Ω) ≃+* F := (IntermediateField.botEquiv F Ω).toRingEquiv
    let eTop : Ebot ≃+* E := eAlg.symm.toRingEquiv
    have hcomm : ∀ a : (⊥ : IntermediateField F Ω),
        eTop (algebraMap _ Ebot a) = algebraMap F E (eBot a) := by
      intro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      apply Subtype.ext
      change algebraMap F Ω c = algebraMap F Ω (eBot ⟨algebraMap F Ω c, _⟩)
      congr 1
      exact ((IntermediateField.botEquiv F Ω).commutes c).symm
    have hvBot : ∀ x y : (⊥ : IntermediateField F Ω), eBot x ≤ᵥ eBot y ↔ x ≤ᵥ y := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
      obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hy
      have ha : eBot ⟨algebraMap F Ω a, hx⟩ = a := (IntermediateField.botEquiv F Ω).commutes a
      have hb : eBot ⟨algebraMap F Ω b, hy⟩ = b := (IntermediateField.botEquiv F Ω).commutes b
      rw [ha, hb, ValuativeRel.comap_vle_iff]
      exact (ValuativeExtension.vle_iff_vle (A := F) (B := Ω) a b).symm
    have hvTop : ∀ x y : Ebot, eTop x ≤ᵥ eTop y ↔ x ≤ᵥ y := fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
    have hbot_hens : ValuativeRel.IsHenselian (⊥ : IntermediateField F Ω) := by
      have : ValuativeExtension F (⊥ : IntermediateField F Ω) :=
        valuativeExtension_of_intermediateField _
      exact ValuativeRel.IsHenselian.of_algebraic (K := F) (L := _)
    have := ValuativeRel.IsHenselian.subsingleton_extensions
      (K := (⊥ : IntermediateField F Ω)) (L := Ebot)
    have hbot_eq : Module.finrank (⊥ : IntermediateField F Ω) Ebot =
        ramificationIdx (⊥ : IntermediateField F Ω) Ebot *
          inertiaDeg (⊥ : IntermediateField F Ω) Ebot :=
      ((ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
        _ Ebot).mp hdef_bot).symm
    have hfin_eq := Algebra.finrank_eq_of_equiv_equiv eBot eTop
      (RingHom.ext fun a ↦ (hcomm a).symm)
    have he_eq := ramificationIdx_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
    have hf_eq := inertiaDeg_eq_of_ringEquiv eBot eTop hvBot hvTop hcomm
    rw [← hfin_eq, ← he_eq, ← hf_eq]
    exact hbot_eq
  · let Ti := ValuativeRel.inertiaField F (L := Ω)
    let Tr := IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := F) (L := Ω))
    let := ValuativeRel.comap (algebraMap Ti Ω)
    let := ValuativeRel.comap (algebraMap Tr Ω)
    have hFTi : ValuativeExtension F Ti := valuativeExtension_of_intermediateField Ti
    have hTiTr : ValuativeExtension Ti Tr := valuativeExtension_extendScalars _
    have hFTr : ValuativeExtension F Tr := ValuativeExtension.comp (K := F) (F := Ti) (L := Tr)
    let : Algebra E Tr := RingHom.toAlgebra (IntermediateField.inclusion hE).toRingHom
    have : IsScalarTower F E Tr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hETr : ValuativeExtension E Tr :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hsep_Ti : Algebra.IsSeparable 𝓀[F] 𝓀[Ti] :=
      isSeparable_residueField_inertiaField (K := F) (L := Ω)
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨y, hy⟩ := residueField_ramificationField_surjective (K := F) (L := Ω)
      (algebraMap 𝓀[E] 𝓀[Tr] x)
    have hy_sep : IsSeparable 𝓀[F] (algebraMap 𝓀[Ti] 𝓀[Tr] y) := by
      have h1 := hsep_Ti.isSeparable 𝓀[F] y
      rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[Ti] 𝓀[Tr])
        (algebraMap 𝓀[Ti] 𝓀[Tr]).injective] at h1
    rw [hy] at hy_sep
    change IsSeparable 𝓀[F] ((IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr]) x) at hy_sep
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Tr])
      (algebraMap 𝓀[E] 𝓀[Tr]).injective] at hy_sep

namespace AbsoluteIntersection

/-- Helper for Lemma 7.32(b): for finite normal `LV / L` with `L ≤ LT ≤ LV ≤ L ⊔ K^r` and
`IsPurelyInseparable 𝓀[LT] 𝓀[LV]`, we have `[LV : L] = ramificationIdx L LV * inertiaDeg L LT`. -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_ramification
    {L LT LV : IntermediateField K (AlgebraicClosure K)}
    (hLLT : L ≤ LT) (hLTLV : LT ≤ LV)
    (hLV_le : LV ≤ L ⊔ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional L (IntermediateField.extendScalars (hLLT.trans hLTLV))]
    [Normal L (IntermediateField.extendScalars (hLLT.trans hLTLV))]
    (hpi :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
      letI : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
      haveI : ValuativeExtension LT LV :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      IsPurelyInseparable 𝓀[LT] 𝓀[LV]) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
    letI : Algebra L LV :=
      RingHom.toAlgebra (IntermediateField.inclusion (hLLT.trans hLTLV)).toRingHom
    haveI : ValuativeExtension L LT :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension L LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Module.finrank L (IntermediateField.extendScalars (hLLT.trans hLTLV)) =
      ramificationIdx L LV * inertiaDeg L LT := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let LV_L := IntermediateField.extendScalars (hLLT.trans hLTLV)
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LT (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV_L (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  let : Algebra L LT := RingHom.toAlgebra (IntermediateField.inclusion hLLT).toRingHom
  let : Algebra LT LV := RingHom.toAlgebra (IntermediateField.inclusion hLTLV).toRingHom
  let : Algebra L LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (hLLT.trans hLTLV)).toRingHom
  have : IsScalarTower L LT LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hLLT_ext : ValuativeExtension L LT :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLTLV_ext : ValuativeExtension LT LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_L : ValuativeExtension L LV_L := valuativeExtension_of_intermediateField LV_L
  have hLV_le_Lr : LV_L ≤ ValuativeRel.ramificationField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteRamificationField K := hLV_le hx
    rw [← ValuativeRel.ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField
      L] at hx'
    exact hx'
  obtain ⟨hdeg_L, hsep_LV_L⟩ :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_and_isSeparable_of_le_ramificationField
      LV_L hLV_le_Lr
  let eLV : LV_L ≃+* LV :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvLV : ∀ x y : LV_L, eLV x ≤ᵥ eLV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_LV := @ramificationIdx_eq_of_ringEquiv L LV_L L LV _ _ _ _ _ _ _ _ _ _ hLLV_L hLLV_ext
    (RingEquiv.refl L) eLV (fun _ _ ↦ Iff.rfl) hvLV (fun _ ↦ rfl)
  have hf_LV := @inertiaDeg_eq_of_ringEquiv L LV_L L LV _ _ _ _ _ _ _ _ _ _ hLLV_L hLLV_ext
    (RingEquiv.refl L) eLV (fun _ _ ↦ Iff.rfl) hvLV (fun _ ↦ rfl)
  have hsep_LV : Algebra.IsSeparable 𝓀[L] 𝓀[LV] := by
    let eO : 𝒪[LV_L] ≃+* 𝒪[LV] :=
      { toFun := fun x ↦ ⟨eLV x.1, x.2⟩, invFun := fun x ↦ ⟨eLV.symm x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have : IsLocalHom eO.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eO.symm.toRingHom⟩
    let eRes : 𝓀[LV_L] ≃ₐ[𝓀[L]] 𝓀[LV] :=
      { IsLocalRing.ResidueField.mapEquiv eO with
        commutes' := fun ζ ↦ by
          obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
          change IsLocalRing.ResidueField.map eO.toRingHom
              (algebraMap 𝓀[L] 𝓀[LV_L] (IsLocalRing.residue 𝒪[L] a)) =
            algebraMap 𝓀[L] 𝓀[LV] (IsLocalRing.residue 𝒪[L] a)
          rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue,
            IsLocalRing.ResidueField.algebraMap_residue]
          rfl }
    exact Algebra.IsSeparable.of_algHom 𝓀[L] 𝓀[LV_L] eRes.symm.toAlgHom
  have hsep_LTLV : Algebra.IsSeparable 𝓀[LT] 𝓀[LV] :=
    ⟨fun x ↦ IsSeparable.tower_top 𝓀[LT] (hsep_LV.isSeparable 𝓀[L] x)⟩
  have hsurj : Function.Surjective (algebraMap 𝓀[LT] 𝓀[LV]) :=
    surjective_of_isSeparable_of_isPurelyInseparable
  have hf_one : inertiaDeg LT LV = 1 := inertiaDeg_eq_one_of_surjective hsurj
  have hfin_LV : FiniteDimensional L LV := by
    let eAlg : LV_L ≃ₐ[L] LV := { eLV with commutes' := fun _ ↦ rfl }
    exact eAlg.toLinearEquiv.finiteDimensional
  have hf_mul : inertiaDeg L LV = inertiaDeg L LT := by
    have hmul := inertiaDeg_mul_inertiaDeg (K := L) (F := LT) (L := LV)
    rw [hf_one, mul_one] at hmul
    exact hmul.symm
  exact hdeg_L.trans (by rw [he_LV, hf_LV, hf_mul])

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Abstract ramification diamond lemma on four intermediate fields `V₀ ≤ L, V ≤ LV`. -/
theorem ramificationIdx_eq_of_diamond
    {V₀ L V LV : IntermediateField K (AlgebraicClosure K)}
    (hV₀L : V₀ ≤ L) (hV₀V : V₀ ≤ V) (hLLV : L ≤ LV) (hVLV : V ≤ LV)
    [FiniteDimensional K LV]
    (heq_e :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
      letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
      letI : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
      letI : Algebra L LV := RingHom.toAlgebra (IntermediateField.inclusion hLLV).toRingHom
      haveI : ValuativeExtension V₀ V :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      haveI : ValuativeExtension L LV :=
        ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
      ramificationIdx V₀ V = ramificationIdx L LV) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
    letI : Algebra V₀ L := RingHom.toAlgebra (IntermediateField.inclusion hV₀L).toRingHom
    letI : Algebra V LV := RingHom.toAlgebra (IntermediateField.inclusion hVLV).toRingHom
    haveI : ValuativeExtension V₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    haveI : ValuativeExtension V LV :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    ramificationIdx V₀ L = ramificationIdx V LV := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap LV (AlgebraicClosure K))
  let : Algebra V₀ L := RingHom.toAlgebra (IntermediateField.inclusion hV₀L).toRingHom
  let : Algebra V₀ V := RingHom.toAlgebra (IntermediateField.inclusion hV₀V).toRingHom
  let : Algebra L LV := RingHom.toAlgebra (IntermediateField.inclusion hLLV).toRingHom
  let : Algebra V LV := RingHom.toAlgebra (IntermediateField.inclusion hVLV).toRingHom
  let : Algebra V₀ LV :=
    RingHom.toAlgebra (IntermediateField.inclusion (hV₀L.trans hLLV)).toRingHom
  have : IsScalarTower K V₀ LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower V₀ L LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower V₀ V LV := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀V_ext : ValuativeExtension V₀ V :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hLLV_ext : ValuativeExtension L LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hVLV_ext : ValuativeExtension V LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀LV_ext : ValuativeExtension V₀ LV :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : FiniteDimensional V₀ LV := Module.Finite.of_restrictScalars_finite K V₀ LV
  have : FiniteDimensional L LV := Module.Finite.of_restrictScalars_finite K L LV
  have hmul1 := ramificationIdx_mul_ramificationIdx (K := V₀) (F := L) (L := LV)
  have hmul2 := ramificationIdx_mul_ramificationIdx (K := V₀) (F := V) (L := LV)
  have hpos : 0 < ramificationIdx L LV :=
    Nat.pos_of_ne_zero (ramificationIdx_ne_zero (K := L) (L := LV))
  have hprod : ramificationIdx V₀ L * ramificationIdx L LV =
      ramificationIdx V LV * ramificationIdx L LV := by
    rw [hmul1, ← hmul2, ← heq_e, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hpos hprod

end AbsoluteIntersection

open AbsoluteIntersection

end RamificationIntersection

end ValuativeExtension
