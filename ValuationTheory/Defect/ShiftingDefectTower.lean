/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectBasic

/-!
# Shifting the defect: tower steps (Kuhlmann, Lemma 11.78)

Degree identities for `[E ⊔ L : L] / (e * f)` along a tame step `L ≤ K^r`, and the defectless
criterion `IsDefectlessIn` in towers over `⊥`, used in the proof of Lemma 11.78.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Lemma 11.78.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K


section TameStepAndTower

theorem comap_botEquiv_eq {F L : Type*} [Field F] [ValuativeRel F] [Field L]
    [ValuativeRel L] [Algebra F L] [ValuativeExtension F L] :
    ValuativeRel.comap (IntermediateField.botEquiv F L).toRingHom =
      ValuativeRel.comap (algebraMap (⊥ : IntermediateField F L) L) := by
  ext x y
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  have hx : x = algebraMap F _ a := Subtype.ext ha.symm
  have hy : y = algebraMap F _ b := Subtype.ext hb.symm
  rw [hx, hy]
  change (IntermediateField.botEquiv F L) (algebraMap F _ a) ≤ᵥ
      (IntermediateField.botEquiv F L) (algebraMap F _ b) ↔
    algebraMap F L a ≤ᵥ algebraMap F L b
  rw [AlgEquiv.commutes, AlgEquiv.commutes,
    ← ValuativeExtension.vle_iff_vle (A := F) (B := L)]
  simp

omit [ValuativeRel K] [IsHenselian K] in
theorem finiteDimensional_extendScalars_sup (L E : IntermediateField K K̃)
    [FiniteDimensional K E] :
    FiniteDimensional L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) := by
  have hadj : IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L) =
      IntermediateField.adjoin L (E : Set K̃) := by
    refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr
      fun x hx ↦ (le_sup_left : E ≤ E ⊔ L) hx)
    intro x hx
    have hle : E ⊔ L ≤ (IntermediateField.adjoin L (E : Set K̃)).restrictScalars K :=
      sup_le (fun y hy ↦ IntermediateField.subset_adjoin L (E : Set K̃) hy)
        (fun y hy ↦ (IntermediateField.adjoin L (E : Set K̃)).algebraMap_mem ⟨y, hy⟩)
    exact hle hx
  rw [hadj]
  let b := Module.finBasis K E
  have hspan : IntermediateField.adjoin L (E : Set K̃) =
      IntermediateField.adjoin L (Set.range (E.val ∘ b)) := by
    refine le_antisymm ?_
      (IntermediateField.adjoin.mono L _ _ (by rintro _ ⟨i, rfl⟩; exact (b i).2))
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hrepr := b.sum_repr ⟨x, hx⟩
    have hval : x = ∑ i, algebraMap K K̃ (b.repr ⟨x, hx⟩ i) * (b i : K̃) := by
      simpa [Algebra.smul_def] using congrArg Subtype.val hrepr.symm
    rw [hval]
    refine sum_mem fun i _ ↦ mul_mem ?_
      (IntermediateField.subset_adjoin L _ ⟨i, rfl⟩)
    exact (IntermediateField.adjoin L _).algebraMap_mem ⟨_, L.algebraMap_mem _⟩
  rw [hspan]
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral.tower_top

theorem isDefectlessIn_of_isDefectlessIn_bot
    {F L : Type u} [Field F] [ValuativeRel F] [IsHenselian F] [Field L] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L] [Algebra.IsAlgebraic F L]
    (N : IntermediateField F L) [FiniteDimensional F N]
    (hdef_N :
      letI := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F L) L)
      letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars (bot_le : ⊥ ≤ N)) L)
      IsDefectlessIn (⊥ : IntermediateField F L)
        (IntermediateField.extendScalars (bot_le : ⊥ ≤ N))) :
    letI := ValuativeRel.comap (algebraMap N L)
    IsDefectlessIn F N := by
  let N_bot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField F L) ≤ N)
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F L) L)
  let := ValuativeRel.comap (algebraMap N L)
  let := ValuativeRel.comap (algebraMap N_bot L)
  let eN : N ≃ₐ[F] N_bot :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hFN : ValuativeExtension F N :=
    ValuativeExtension.valuativeExtension_of_intermediateField N
  have hF_bot : ValuativeExtension F (⊥ : IntermediateField F L) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have hbot_Nbot : ValuativeExtension (⊥ : IntermediateField F L) N_bot :=
    ValuativeExtension.valuativeExtension_extendScalars bot_le
  have hF_Nbot : ValuativeExtension F N_bot :=
    ValuativeExtension.comp (K := F) (F := (⊥ : IntermediateField F L)) (L := N_bot)
  have hNbot_fin_F : FiniteDimensional F N_bot := eN.toLinearEquiv.finiteDimensional
  have hbot_Nbot_fin : FiniteDimensional (⊥ : IntermediateField F L) N_bot :=
    FiniteDimensional.right F (⊥ : IntermediateField F L) N_bot
  have hsubN : Subsingleton (extensions F N) := IsHenselian.subsingleton_extensions
  have hbot_hens : IsHenselian (⊥ : IntermediateField F L) :=
    IsHenselian.of_algebraic (K := F) (L := (⊥ : IntermediateField F L))
  have hsub_bot : Subsingleton (extensions (⊥ : IntermediateField F L) N_bot) :=
    IsHenselian.subsingleton_extensions
  have heN_comap : ValuativeRel.comap eN.toRingHom = ValuativeRel.comap (algebraMap N L) := by
    ext x y
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton F N]
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
    (⊥ : IntermediateField F L) N_bot] at hdef_N
  have he_eq : ValuativeExtension.ramificationIdx F N =
      ValuativeExtension.ramificationIdx (⊥ : IntermediateField F L) N_bot := by
    have hmul := ValuativeExtension.ramificationIdx_mul_ramificationIdx
      (K := F) (F := (⊥ : IntermediateField F L)) (L := N_bot)
    have hbot1 : ValuativeExtension.ramificationIdx F (⊥ : IntermediateField F L) = 1 := by
      rw [ValuativeExtension.ramificationIdx_eq_of_algEquiv (IntermediateField.botEquiv F L)
        comap_botEquiv_eq, ValuativeExtension.ramificationIdx_self]
    rw [hbot1, one_mul] at hmul
    rw [ValuativeExtension.ramificationIdx_eq_of_algEquiv eN heN_comap, ← hmul]
  have hf_eq : ValuativeExtension.inertiaDeg F N =
      ValuativeExtension.inertiaDeg (⊥ : IntermediateField F L) N_bot := by
    have hmul := ValuativeExtension.inertiaDeg_mul_inertiaDeg
      (K := F) (F := (⊥ : IntermediateField F L)) (L := N_bot)
    have hbot1 : ValuativeExtension.inertiaDeg F (⊥ : IntermediateField F L) = 1 := by
      rw [ValuativeExtension.inertiaDeg_eq_of_algEquiv (IntermediateField.botEquiv F L)
        comap_botEquiv_eq, ValuativeExtension.inertiaDeg_self]
    rw [hbot1, one_mul] at hmul
    rw [ValuativeExtension.inertiaDeg_eq_of_algEquiv eN heN_comap, ← hmul]
  have hn_eq : Module.finrank F N =
      Module.finrank (⊥ : IntermediateField F L) N_bot := by
    have : Module.Free (⊥ : IntermediateField F L) N_bot := Module.Free.of_divisionRing _ _
    have hmul := Module.finrank_mul_finrank F (⊥ : IntermediateField F L) N_bot
    have hbot1 : Module.finrank F (⊥ : IntermediateField F L) = 1 := by
      rw [(IntermediateField.botEquiv F L).toLinearEquiv.finrank_eq, Module.finrank_self]
    rw [hbot1, one_mul] at hmul
    rw [eN.toLinearEquiv.finrank_eq, ← hmul]
  rw [he_eq, hf_eq, hn_eq]
  exact hdef_N

/-- For any intermediate fields `M₁ ≤ M₂ ≤ M₁ ⊔ K^r` with `M₂ / M₁` finite,
`[M₂ : M₁] = e(M₂ / M₁) * f(M₂ / M₁)`. -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_absoluteRamificationField
    {M₁ M₂ : IntermediateField K K̃} (h12 : M₁ ≤ M₂)
    (hM₂ : M₂ ≤ M₁ ⊔ absoluteRamificationField K)
    [FiniteDimensional M₁ (IntermediateField.extendScalars h12)] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap M₁ K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h12) K̃)
    haveI : ValuativeExtension M₁ (IntermediateField.extendScalars h12) :=
      ValuativeExtension.valuativeExtension_extendScalars h12
    Module.finrank M₁ (IntermediateField.extendScalars h12) =
      ValuativeExtension.ramificationIdx M₁ (IntermediateField.extendScalars h12) *
        ValuativeExtension.inertiaDeg M₁ (IntermediateField.extendScalars h12) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap M₁ K̃)
  let E₂ := IntermediateField.extendScalars h12
  let := ValuativeRel.comap (algebraMap E₂ K̃)
  have hKM₁ : ValuativeExtension K M₁ :=
    ValuativeExtension.valuativeExtension_of_intermediateField M₁
  have hM₁E₂ : ValuativeExtension M₁ E₂ := ValuativeExtension.valuativeExtension_extendScalars h12
  have hM₁Kt : ValuativeExtension M₁ K̃ := ValuativeExtension.of_comap M₁ K̃
  have hM₁_hens : IsHenselian M₁ := IsHenselian.of_algebraic (K := K) (L := M₁)
  have hsub : Subsingleton (extensions M₁ E₂) := IsHenselian.subsingleton_extensions
  let N : IntermediateField M₁ K̃ := IntermediateField.normalClosure M₁ E₂ K̃
  have hE₂N : E₂ ≤ N := IntermediateField.le_normalClosure E₂
  have hN_le : N ≤ ramificationField M₁ (L := K̃) := by
    rw [normalClosure_le_iff]
    intro f y hy
    obtain ⟨z, rfl⟩ := hy
    let fL := f.liftNormal K̃
    let g₀ : K̃ ≃ₐ[M₁] K̃ :=
      AlgEquiv.ofBijective fL (fL.normal_bijective M₁ K̃ K̃)
    have hgz : g₀ z.1 = f z := by
      simpa [g₀, fL] using AlgHom.liftNormal_commutes f K̃ z
    have hstab : (ramificationField M₁ (L := K̃)).map g₀.toAlgHom =
        ramificationField M₁ (L := K̃) := by
      change ((valuation K̃).valuationSubring.ramificationField M₁).map g₀.toAlgHom =
        (valuation K̃).valuationSubring.ramificationField M₁
      rw [← ValuationSubring.ramificationField_smul g₀ _]
      congr 1
      exact smul_valuationSubring_eq_of_isHenselian (K := K) (g₀.restrictScalars K)
    have hz_mem : z.1 ∈ ramificationField M₁ (L := K̃) := by
      have hram := ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField M₁
      have hz' : z.1 ∈ M₁ ⊔ absoluteRamificationField K := hM₂ z.2
      rwa [← hram] at hz'
    have hmem : f z ∈ (ramificationField M₁ (L := K̃)).map g₀.toAlgHom :=
      (IntermediateField.mem_map _).mpr ⟨z.1, hz_mem, hgz⟩
    rwa [hstab] at hmem
  have hbotN : (⊥ : IntermediateField M₁ K̃) ≤ N := bot_le
  let N_bot := IntermediateField.extendScalars hbotN
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField M₁ K̃) K̃)
  let := ValuativeRel.comap (algebraMap N K̃)
  let := ValuativeRel.comap (algebraMap N_bot K̃)
  have hM₁_bot : ValuativeExtension M₁ (⊥ : IntermediateField M₁ K̃) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have hbot_Nbot : ValuativeExtension (⊥ : IntermediateField M₁ K̃) N_bot :=
    ValuativeExtension.valuativeExtension_extendScalars hbotN
  have hN_fin : FiniteDimensional M₁ N := normalClosure.is_finiteDimensional M₁ E₂ K̃
  have hNbot_fin_M₁ : FiniteDimensional M₁ N_bot :=
    ({ toFun := fun x ↦ ⟨x.1, x.2⟩
       invFun := fun x ↦ ⟨x.1, x.2⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : N ≃ₗ[M₁] N_bot).finiteDimensional
  have hbot_Nbot_fin : FiniteDimensional (⊥ : IntermediateField M₁ K̃) N_bot :=
    FiniteDimensional.right M₁ (⊥ : IntermediateField M₁ K̃) N_bot
  have hdef_N : IsDefectlessIn (⊥ : IntermediateField M₁ K̃) N_bot := by
    have : Normal (⊥ : IntermediateField M₁ K̃) N_bot := by
      let eN : N ≃ₐ[M₁] N_bot :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          commutes' := fun _ ↦ rfl }
      have : Normal M₁ N_bot := Normal.of_algEquiv eN
      exact Normal.tower_top_of_normal M₁ (⊥ : IntermediateField M₁ K̃) N_bot
    exact ValuativeExtension.isDefectlessIn_of_le_ramificationField (K := M₁) (L := K̃) hbotN hN_le
  have hdef_M₁N : IsDefectlessIn M₁ N := isDefectlessIn_of_isDefectlessIn_bot N hdef_N
  let : Algebra E₂ N := RingHom.toAlgebra (IntermediateField.inclusion hE₂N).toRingHom
  have : IsScalarTower M₁ E₂ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdef_E₂ : IsDefectlessIn M₁ E₂ := IsDefectlessIn.of_tower M₁ E₂ N hdef_M₁N
  exact ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton M₁ E₂).mp
    hdef_E₂).symm

/-- For a tower `M₀ ≤ M₁ ≤ M₂` inside `K̃` with `M₂ / M₀` finite and `M₂ ≤ M₁ ⊔ K^r`,
`[M₂ : M₀] / (e(M₂/M₀) * f(M₂/M₀)) = [M₁ : M₀] / (e(M₁/M₀) * f(M₁/M₀))`,
and if `M₁ ≤ M₀ ⊔ K^r` then it equals `[M₂ : M₁] / (e(M₂/M₁) * f(M₂/M₁))`. -/
theorem finrank_div_eq_of_tower_tame_top
    {M₀ M₁ M₂ : IntermediateField K K̃} (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂)
    [FiniteDimensional M₀ (IntermediateField.extendScalars (h01.trans h12))]
    (htame : M₂ ≤ M₁ ⊔ absoluteRamificationField K) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap M₀ K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01) K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars (h01.trans h12)) K̃)
    haveI : ValuativeExtension M₀ (IntermediateField.extendScalars h01) :=
      ValuativeExtension.valuativeExtension_extendScalars h01
    haveI : ValuativeExtension M₀ (IntermediateField.extendScalars (h01.trans h12)) :=
      ValuativeExtension.valuativeExtension_extendScalars (h01.trans h12)
    (Module.finrank M₀ (IntermediateField.extendScalars (h01.trans h12)) : ℚ) /
        (ValuativeExtension.ramificationIdx M₀ (IntermediateField.extendScalars (h01.trans h12)) *
          ValuativeExtension.inertiaDeg M₀ (IntermediateField.extendScalars (h01.trans h12))) =
      (Module.finrank M₀ (IntermediateField.extendScalars h01) : ℚ) /
        (ValuativeExtension.ramificationIdx M₀ (IntermediateField.extendScalars h01) *
          ValuativeExtension.inertiaDeg M₀ (IntermediateField.extendScalars h01)) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap M₀ K̃)
  let E₁ := IntermediateField.extendScalars h01
  let E₂ := IntermediateField.extendScalars (h01.trans h12)
  let E₂' := IntermediateField.extendScalars h12
  let := ValuativeRel.comap (algebraMap E₁ K̃)
  let := ValuativeRel.comap (algebraMap E₂ K̃)
  let := ValuativeRel.comap (algebraMap M₁ K̃)
  let := ValuativeRel.comap (algebraMap E₂' K̃)
  let : Algebra E₁ E₂ := RingHom.toAlgebra (IntermediateField.inclusion h12).toRingHom
  have : IsScalarTower M₀ E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE₁E₂ : ValuativeExtension E₁ E₂ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hM₀E₁ : ValuativeExtension M₀ E₁ := ValuativeExtension.valuativeExtension_extendScalars h01
  have hM₀E₂ : ValuativeExtension M₀ E₂ :=
    ValuativeExtension.valuativeExtension_extendScalars (h01.trans h12)
  have hM₁E₂' : ValuativeExtension M₁ E₂' := ValuativeExtension.valuativeExtension_extendScalars h12
  have hfin1 : FiniteDimensional M₀ E₁ :=
    FiniteDimensional.left M₀ E₁ E₂
  have hfin12 : FiniteDimensional E₁ E₂ :=
    FiniteDimensional.right M₀ E₁ E₂
  have hfin12' : FiniteDimensional M₁ E₂' := hfin12
  have htame_eq : Module.finrank E₁ E₂ =
      ValuativeExtension.ramificationIdx E₁ E₂ * ValuativeExtension.inertiaDeg E₁ E₂ :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_absoluteRamificationField h12 htame
  have : Module.Free E₁ E₂ := Module.Free.of_divisionRing E₁ E₂
  have hdeg := (Module.finrank_mul_finrank M₀ E₁ E₂).symm
  have he := (ValuativeExtension.ramificationIdx_mul_ramificationIdx
    (K := M₀) (F := E₁) (L := E₂)).symm
  have hf := (ValuativeExtension.inertiaDeg_mul_inertiaDeg
    (K := M₀) (F := E₁) (L := E₂)).symm
  have he1 : (ValuativeExtension.ramificationIdx M₀ E₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := M₀) (L := E₁))
  have hf1 : (ValuativeExtension.inertiaDeg M₀ E₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := M₀) (L := E₁)).ne'
  have he12 : (ValuativeExtension.ramificationIdx E₁ E₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := E₁) (L := E₂))
  have hf12 : (ValuativeExtension.inertiaDeg E₁ E₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := E₁) (L := E₂)).ne'
  change (Module.finrank M₀ E₂ : ℚ) /
      (ValuativeExtension.ramificationIdx M₀ E₂ * ValuativeExtension.inertiaDeg M₀ E₂) =
    (Module.finrank M₀ E₁ : ℚ) /
      (ValuativeExtension.ramificationIdx M₀ E₁ * ValuativeExtension.inertiaDeg M₀ E₁)
  rw [hdeg, he, hf, htame_eq]
  push_cast
  field_simp [he1, hf1, he12, hf12]

theorem finrank_div_eq_of_tower_tame_bot
    {M₀ M₁ M₂ : IntermediateField K K̃} (h01 : M₀ ≤ M₁) (h12 : M₁ ≤ M₂)
    [FiniteDimensional M₀ (IntermediateField.extendScalars (h01.trans h12))]
    (htame : M₁ ≤ M₀ ⊔ absoluteRamificationField K) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap M₀ K̃)
    letI := ValuativeRel.comap (algebraMap M₁ K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars (h01.trans h12)) K̃)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h12) K̃)
    haveI : ValuativeExtension M₀ (IntermediateField.extendScalars (h01.trans h12)) :=
      ValuativeExtension.valuativeExtension_extendScalars (h01.trans h12)
    haveI : ValuativeExtension M₁ (IntermediateField.extendScalars h12) :=
      ValuativeExtension.valuativeExtension_extendScalars h12
    (Module.finrank M₀ (IntermediateField.extendScalars (h01.trans h12)) : ℚ) /
        (ValuativeExtension.ramificationIdx M₀ (IntermediateField.extendScalars (h01.trans h12)) *
          ValuativeExtension.inertiaDeg M₀ (IntermediateField.extendScalars (h01.trans h12))) =
      (Module.finrank M₁ (IntermediateField.extendScalars h12) : ℚ) /
        (ValuativeExtension.ramificationIdx M₁ (IntermediateField.extendScalars h12) *
          ValuativeExtension.inertiaDeg M₁ (IntermediateField.extendScalars h12)) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap M₀ K̃)
  let E₁ := IntermediateField.extendScalars h01
  let E₂ := IntermediateField.extendScalars (h01.trans h12)
  let := ValuativeRel.comap (algebraMap E₁ K̃)
  let := ValuativeRel.comap (algebraMap E₂ K̃)
  let : Algebra E₁ E₂ := RingHom.toAlgebra (IntermediateField.inclusion h12).toRingHom
  have : IsScalarTower M₀ E₁ E₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE₁E₂ : ValuativeExtension E₁ E₂ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hM₀E₁ : ValuativeExtension M₀ E₁ := ValuativeExtension.valuativeExtension_extendScalars h01
  have hM₀E₂ : ValuativeExtension M₀ E₂ :=
    ValuativeExtension.valuativeExtension_extendScalars (h01.trans h12)
  have hfin1 : FiniteDimensional M₀ E₁ := FiniteDimensional.left M₀ E₁ E₂
  have hfin12 : FiniteDimensional E₁ E₂ := FiniteDimensional.right M₀ E₁ E₂
  have htame_eq : Module.finrank M₀ E₁ =
      ValuativeExtension.ramificationIdx M₀ E₁ * ValuativeExtension.inertiaDeg M₀ E₁ :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_sup_absoluteRamificationField h01 htame
  have : Module.Free E₁ E₂ := Module.Free.of_divisionRing E₁ E₂
  have hdeg := (Module.finrank_mul_finrank M₀ E₁ E₂).symm
  have he := (ValuativeExtension.ramificationIdx_mul_ramificationIdx
    (K := M₀) (F := E₁) (L := E₂)).symm
  have hf := (ValuativeExtension.inertiaDeg_mul_inertiaDeg
    (K := M₀) (F := E₁) (L := E₂)).symm
  have he1 : (ValuativeExtension.ramificationIdx M₀ E₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := M₀) (L := E₁))
  have hf1 : (ValuativeExtension.inertiaDeg M₀ E₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := M₀) (L := E₁)).ne'
  have he12 : (ValuativeExtension.ramificationIdx E₁ E₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := E₁) (L := E₂))
  have hf12 : (ValuativeExtension.inertiaDeg E₁ E₂ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := E₁) (L := E₂)).ne'
  change (Module.finrank M₀ E₂ : ℚ) /
      (ValuativeExtension.ramificationIdx M₀ E₂ * ValuativeExtension.inertiaDeg M₀ E₂) =
    (Module.finrank E₁ E₂ : ℚ) /
      (ValuativeExtension.ramificationIdx E₁ E₂ * ValuativeExtension.inertiaDeg E₁ E₂)
  rw [hdeg, he, hf, htame_eq]
  push_cast
  field_simp [he1, hf1, he12, hf12]

end TameStepAndTower

end ValuativeRel
