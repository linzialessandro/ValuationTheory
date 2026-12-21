/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Ramification.RamificationTowerArtinSchreier
public import FundamentalInequality.Tame.InseparablyDefectlessArtinSchreier

/-!
# Finite extensions of inseparably defectless fields (Kuhlmann, §14.7)

Formalizes **Kuhlmann, §14.7, Lemma 14.29**: every finite extension of an inseparably
defectless valued field of positive characteristic is inseparably defectless.
-/

@[expose] public section

open IntermediateField ValuativeExtension ValuativeRel
open scoped ValuativeRel

universe u v

namespace ValuativeRel

section OverAlgClosure

variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K

private theorem map_ramificationField_eq_abs [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K K̃) :
    letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := .of_algebraic (K := K) (L := L)
    ∃ e : K̃ ≃ₐ[L] AlgebraicClosure L,
      @ValuativeRel.comap _ _ _ _ (absoluteValuativeRel L) e.toRingHom = absoluteValuativeRel K ∧
      (ramificationField L (L := K̃)).map e.toAlgHom = absoluteRamificationField L := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃); have : ValuativeExtension L K̃ := of_comap L _
  have := valuativeExtension_of_intermediateField L
  have : IsHenselian L := .of_algebraic (K := K) (L := L)
  let φ : K̃ →ₐ[L] AlgebraicClosure L := IsAlgClosed.lift
  let ψ : AlgebraicClosure L →ₐ[L] K̃ := IsAlgClosed.lift
  let e : K̃ ≃ₐ[L] AlgebraicClosure L := AlgEquiv.ofBijective φ
    ⟨φ.injective, Function.Surjective.of_comp ((φ.comp ψ).normal_bijective L _ _).2⟩
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have he_c := comap_algEquiv_eq_of_isHenselian (F := L) e
  have he_lt (x y : K̃) :
      valuation (AlgebraicClosure L) (e x) < valuation (AlgebraicClosure L) (e y) ↔
        valuation K̃ x < valuation K̃ y := by
    rw [← (valuation (AlgebraicClosure L)).vlt_iff_lt, ← (valuation K̃).vlt_iff_lt]
    change ¬ e.toRingHom y ≤ᵥ e.toRingHom x ↔ ¬ y ≤ᵥ x
    rw [← @comap_vle_iff K̃ (AlgebraicClosure L) _ _ (absoluteValuativeRel L) e.toRingHom, he_c]
  have hconj (τ : K̃ ≃ₐ[L] K̃) : (e.symm.trans (τ.trans e)) ∈
      ramificationGroup L (L := AlgebraicClosure L) ↔ τ ∈ ramificationGroup L (L := K̃) := by
    rw [mem_ramificationGroup_iff_valuation_lt, mem_ramificationGroup_iff_valuation_lt]
    exact ⟨fun h x hx ↦ by simpa [← map_sub, he_lt] using h (e x) (by simpa using hx),
      fun h z hz ↦ by simpa [map_sub] using (he_lt _ _).mpr (h (e.symm z) (by simpa using hz))⟩
  refine ⟨e, he_c, SetLike.ext fun y ↦ ?_⟩
  rw [IntermediateField.mem_map]
  change (∃ x ∈ (valuation K̃).valuationSubring.ramificationField L, e x = y) ↔
    y ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun ⟨hfix, hsep⟩ ↦ ⟨e.symm y,
    (ValuationSubring.mem_ramificationField_iff).mpr
      ⟨fun τ hτ ↦ e.injective (by simpa using hfix _ ((hconj τ).mpr hτ)),
        by
          rw [IsSeparable, ← minpoly.algHom_eq e.toAlgHom e.injective]
          simpa [IsSeparable] using hsep⟩,
    e.apply_symm_apply y⟩⟩
  subst hxy; rw [ValuationSubring.mem_ramificationField_iff] at hx
  exact ⟨fun σ hσ ↦ by simpa using congrArg e (hx.1 (e.trans (σ.trans e.symm))
      ((hconj _).mp (by convert hσ using 1; ext z; simp))),
    by
      rw [IsSeparable]; change (minpoly L (e.toAlgHom x)).Separable
      rw [minpoly.algHom_eq e.toAlgHom e.injective]; exact hx.2⟩

/-- **Kuhlmann, §14.7, Lemma 14.29** (henselian case): every finite extension of a henselian
inseparably defectless valued field of char `p > 0` is inseparably defectless. -/
theorem IsInseparablyDefectless.of_finiteDimensional_of_isHenselian [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [hCharK : CharP K p] (hK : IsInseparablyDefectless K)
    (L : IntermediateField K K̃) [FiniteDimensional K L] :
    letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap L K̃)
    IsInseparablyDefectless L := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let Kr := absoluteRamificationField K; let Lr := L ⊔ Kr
  have hKr_id :=
    (isInseparablyDefectless_iff_of_le_absoluteRamificationField (p := p) Kr le_rfl).mpr hK
  have hrp : ringExpChar 𝓀[K] = p := ringExpChar_residueField (K := K) (p := p)
  have : FiniteDimensional Kr (extendScalars (le_sup_right : Kr ≤ L ⊔ Kr)) :=
    finiteDimensional_extendScalars_sup Kr L
  obtain ⟨m, F, hle, hF0, hFlast, hstep⟩ := by
    have : Fact (ringExpChar 𝓀[K]).Prime := hrp.symm ▸ hp
    have : CharP K (ringExpChar 𝓀[K]) := hrp.symm ▸ hCharK
    exact exists_tower_artinSchreier_or_purelyInseparable Kr Lr le_rfl (le_sup_right : Kr ≤ Lr)
  have hF_id : ∀ (k : ℕ) (hk : k ≤ m),
      letI := ValuativeRel.comap (algebraMap (F ⟨k, Nat.lt_succ_of_le hk⟩) K̃)
      IsInseparablyDefectless (F ⟨k, Nat.lt_succ_of_le hk⟩) := fun k ↦ by
    induction k with
    | zero => intro _; exact (isInsep_comap_congr (algebraMap (F 0) _) (algebraMap Kr _)
        (equivOfEq hF0).toRingEquiv fun _ ↦ rfl).mpr hKr_id
    | succ k ih =>
      intro hk; let i : Fin m := ⟨k, hk⟩; let A := F i.castSucc; let B := F i.succ
      let E := extendScalars (hle i)
      let := ValuativeRel.comap (algebraMap A K̃); let := ValuativeRel.comap (algebraMap B K̃)
      let := ValuativeRel.comap (algebraMap E K̃)
      have := valuativeExtension_of_intermediateField A
      have := valuativeExtension_extendScalars (hle i)
      have : IsHenselian A := .of_algebraic (K := K) (L := A)
      have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
      have hA_id : IsInseparablyDefectless A := ih (Nat.le_of_succ_le hk)
      suffices hE_id : IsInseparablyDefectless E from
        (isInsep_comap_congr (algebraMap E _) (algebraMap B _)
          (subRingEquiv (fun _ h ↦ h) (fun _ h ↦ h)) fun _ ↦ rfl).mp hE_id
      obtain ⟨_, hdeg, htype⟩ := hstep i; rw [hrp] at hdeg
      have : FiniteDimensional A E := Module.finite_of_finrank_pos (hdeg ▸ hp.out.pos)
      rcases htype with ⟨α, ⟨c, hα⟩, hadj⟩ | hpi
      · rw [hrp] at hα
        let ι : E →ₐ[A] AlgebraicClosure A := IsAlgClosed.lift; let ϑ := ι α
        have hϑ : ϑ ^ p - ϑ = algebraMap A _ c := by
          rw [← map_pow, ← map_sub, hα, ι.commutes]
        have hmem : ϑ ∉ (⊥ : IntermediateField A (AlgebraicClosure A)) := fun hbot ↦ by
          obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hbot
          have htop : (⊥ : IntermediateField A E) = ⊤ := top_le_iff.mp (hadj ▸
            adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr
              ⟨d, ι.injective (by
                change ι (algebraMap A E d) = ι α; rw [ι.commutes, hd])⟩))
          have hfin : Module.finrank A E = 1 := by
            let eA : A ≃ₗ[A] E := LinearEquiv.ofBijective (Algebra.linearMap A E)
              ⟨(algebraMap A E).injective,
                fun x ↦ IntermediateField.mem_bot.mp (htop.symm ▸ trivial)⟩
            rw [← eA.finrank_eq, Module.finrank_self]
          exact hp.out.ne_one (hdeg.symm.trans hfin)
        have hrange : ι.fieldRange = A⟮ϑ⟯ := by
          refine le_antisymm ?_ (adjoin_simple_le_iff.mpr ⟨α, rfl⟩)
          rintro _ ⟨x, rfl⟩
          let P : IntermediateField A E :=
            { A⟮ϑ⟯.toSubfield.comap ι.toRingHom with
              algebraMap_mem' := fun r ↦ by
                change ι (algebraMap A E r) ∈ A⟮ϑ⟯
                rw [ι.commutes]; exact A⟮ϑ⟯.algebraMap_mem r }
          have hleP : adjoin A ({α} : Set E) ≤ P :=
            adjoin_simple_le_iff.mpr (mem_adjoin_simple_self A ϑ)
          have hx : x ∈ adjoin A ({α} : Set E) := by rw [hadj]; trivial
          exact hleP hx
        let eE : E ≃ₐ[A] A⟮ϑ⟯ := ι.equivFieldRange.trans (equivOfEq hrange)
        let := absoluteValuativeRel A; have := absoluteValuativeExtension A
        let := ValuativeRel.comap (algebraMap A⟮ϑ⟯ (AlgebraicClosure A))
        have := valuativeExtension_of_intermediateField A⟮ϑ⟯
        exact (hA_id.of_artinSchreier hϑ hmem).of_ringEquiv eE.toRingEquiv
          (comap_algEquiv_eq_of_isHenselian (F := A) eE)
      · exact hA_id.of_isPurelyInseparable
  have hLr_id := (isInsep_comap_congr (algebraMap (F (Fin.last m)) _) (algebraMap Lr _)
    (equivOfEq hFlast).toRingEquiv fun _ ↦ rfl).mp (hF_id m le_rfl)
  let := ValuativeRel.comap (algebraMap L K̃); have := valuativeExtension_of_intermediateField L
  have : IsHenselian L := .of_algebraic (K := K) (L := L)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  obtain ⟨e, he_c, he_ram⟩ := map_ramificationField_eq_abs L
  have hLr_eq : (ramificationField L (L := K̃)).restrictScalars K = Lr :=
    ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L
  let eLr : Lr ≃+* absoluteRamificationField L :=
    ⟨⟨fun x ↦ ⟨e x.1, by
        have hx : x.1 ∈ ramificationField L := by
          change x.1 ∈ (ramificationField L).restrictScalars K; rw [hLr_eq]; exact x.2
        rw [← he_ram, IntermediateField.mem_map]; exact ⟨x.1, hx, rfl⟩⟩,
      fun y ↦ ⟨e.symm y.1, by
        have hy : y.1 ∈ (ramificationField L).map e.toAlgHom := he_ram.symm ▸ y.2
        rw [IntermediateField.mem_map] at hy; obtain ⟨x, hx, hxy⟩ := hy
        have hxLr : x ∈ Lr := by rw [← hLr_eq]; exact hx
        have heq : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
        exact heq ▸ hxLr⟩,
      fun x ↦ Subtype.ext (e.symm_apply_apply x.1),
      fun y ↦ Subtype.ext (e.apply_symm_apply y.1)⟩,
      fun _ _ ↦ Subtype.ext (map_mul e _ _), fun _ _ ↦ Subtype.ext (map_add e _ _)⟩
  exact (isInseparablyDefectless_iff_of_le_absoluteRamificationField (p := p) _ le_rfl).mp (by
    let := absoluteValuativeRel L; let := ValuativeRel.comap (algebraMap Lr K̃)
    let := ValuativeRel.comap (algebraMap (absoluteRamificationField L) (AlgebraicClosure L))
    exact (isInseparablyDefectless_congr_ringEquiv eLr (by
      ext x y
      change (ValuativeRel.comap eLr.toRingHom).vle x y ↔
        (ValuativeRel.comap (algebraMap Lr K̃)).vle x y
      rw [@comap_vle_iff Lr (absoluteRamificationField L) _ _
          (ValuativeRel.comap (algebraMap _ (AlgebraicClosure L))) eLr.toRingHom,
        @comap_vle_iff (absoluteRamificationField L) (AlgebraicClosure L) _ _
          (absoluteValuativeRel L),
        @comap_vle_iff Lr K̃ _ _ (absoluteValuativeRel K)]
      change (absoluteValuativeRel L).vle (e.toRingHom x.1) (e.toRingHom y.1) ↔
        (absoluteValuativeRel K).vle x.1 y.1
      rw [← @comap_vle_iff K̃ (AlgebraicClosure L) _ _ (absoluteValuativeRel L) e.toRingHom,
        he_c])).mp hLr_id)

/-- **Kuhlmann, §14.7, Lemma 14.29**: every finite extension of an inseparably defectless valued
field of characteristic `p > 0` is again an inseparably defectless field. -/
theorem IsInseparablyDefectless.of_finiteDimensional_of_charP {L : Type v} [Field L] [Algebra K L]
    [ValuativeRel K] [wL : ValuativeRel L] [hKL : ValuativeExtension K L] [FiniteDimensional K L]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K) :
    IsInseparablyDefectless L := by
  let ι : L →ₐ[K] K̃ := IsAlgClosed.lift; let L' := ι.fieldRange
  let eL : L ≃ₐ[K] L' := ι.equivFieldRange
  have : FiniteDimensional K L' := eL.toLinearEquiv.finiteDimensional
  have : CharP L' p := charP_of_injective_algebraMap (algebraMap K L').injective p
  let wL' : ValuativeRel L' := ValuativeRel.comap eL.symm.toRingHom
  have heL_c : @ValuativeRel.comap L L' _ _ wL' eL.toRingHom = wL := by
    ext x y
    rw [@comap_vle_iff L L' _ _ wL' eL.toRingHom, @comap_vle_iff L' L _ _ wL eL.symm.toRingHom]
    change wL.vle (eL.symm (eL x)) (eL.symm (eL y)) ↔ wL.vle x y
    rw [eL.symm_apply_apply, eL.symm_apply_apply]
  have hKL' : ValuativeExtension K L' := ⟨fun a b ↦ by
    change wL'.vle (algebraMap K L' a) (algebraMap K L' b) ↔ a ≤ᵥ b
    rw [@comap_vle_iff L' L _ _ wL eL.symm.toRingHom]
    change eL.symm (algebraMap K L' a) ≤ᵥ eL.symm (algebraMap K L' b) ↔ a ≤ᵥ b
    rw [eL.symm.commutes, eL.symm.commutes]; exact vle_iff_vle (A := K) (B := L) a b⟩
  obtain ⟨wK_L'⟩ := instNonemptyExtensions L' K̃
  let wK : extensions K K̃ :=
    ⟨wK_L'.1, by
      let := wK_L'.1
      exact ⟨fun a b ↦ by
        have h1 := wK_L'.2.vle_iff_vle (algebraMap K L' a) (algebraMap K L' b)
        rw [← IsScalarTower.algebraMap_apply K L' K̃,
          ← IsScalarTower.algebraMap_apply K L' K̃] at h1
        exact h1.trans (hKL'.vle_iff_vle a b)⟩⟩
  let Kh := henselization wK; let := henselizationValuativeRel wK
  have : IsHenselian Kh := henselization_isHenselian wK
  have : CharP Kh p := charP_of_injective_algebraMap (algebraMap K Kh).injective p
  have hKh_id :=
    (isInseparablyDefectless_iff_isInseparablyDefectless_henselization (p := p) wK).mp hK
  let Lh := extendScalars (le_sup_right : Kh ≤ L' ⊔ Kh)
  have : FiniteDimensional Kh Lh := finiteDimensional_extendScalars_sup Kh L'
  have : Module.IsTorsionFree Kh Lh := DivisionSemiring.to_moduleIsTorsionFree
  let φ : Lh →ₐ[Kh] AlgebraicClosure Kh := IsAlgClosed.lift
  let eLh : Lh ≃ₐ[Kh] φ.fieldRange := φ.equivFieldRange
  have : FiniteDimensional Kh φ.fieldRange := eLh.toLinearEquiv.finiteDimensional
  let wLh : ValuativeRel Lh := @ValuativeRel.comap Lh K̃ _ _ wK.1 (algebraMap Lh K̃)
  have : ValuativeExtension Kh Lh := ⟨fun _ _ ↦ by
    rw [@comap_vle_iff Lh K̃ _ _ wK.1, @comap_vle_iff Kh K̃ _ _ wK.1]; rfl⟩
  have : IsHenselian Lh := .of_algebraic (K := Kh) (L := Lh)
  have hLh_id : IsInseparablyDefectless Lh := by
    let := absoluteValuativeRel Kh; have := absoluteValuativeExtension Kh
    let := ValuativeRel.comap (algebraMap φ.fieldRange (AlgebraicClosure Kh))
    have := valuativeExtension_of_intermediateField φ.fieldRange
    have hRange_id : IsInseparablyDefectless φ.fieldRange :=
      hKh_id.of_finiteDimensional_of_isHenselian (p := p) φ.fieldRange
    have heLh_c : ValuativeRel.comap eLh.toRingHom = wLh :=
      comap_algEquiv_eq_of_isHenselian (F := Kh) eLh
    exact hRange_id.of_ringEquiv eLh.toRingEquiv heLh_c
  let ZL' : IntermediateField L' K̃ := letI := wK.1; decompositionField L' (L := K̃)
  have hZL'_eq : ZL'.restrictScalars K = L' ⊔ Kh :=
    decompositionField_intermediateField_eq_sup_henselization wK L'
  let wZL' : ValuativeRel ZL' := @ValuativeRel.comap ZL' K̃ _ _ wK.1 (algebraMap ZL' K̃)
  let eZL' : ZL' ≃+* Lh := subRingEquiv
    (fun x hx ↦ by change x ∈ L' ⊔ Kh; rw [← hZL'_eq]; exact hx)
    (fun x hx ↦ by change x ∈ ZL'.restrictScalars K; rw [hZL'_eq]; exact hx)
  have heZL'_c : @ValuativeRel.comap ZL' Lh _ _ wLh eZL'.toRingHom = wZL' := by
    ext x y; rw [@comap_vle_iff ZL' Lh _ _ wLh, @comap_vle_iff Lh K̃ _ _ wK.1,
      @comap_vle_iff ZL' K̃ _ _ wK.1]; rfl
  have hZL'_id := hLh_id.of_ringEquiv eZL' heZL'_c
  have : ValuativeExtension L' ZL' := ⟨fun a b ↦ by
    change wZL'.vle (algebraMap L' ZL' a) (algebraMap L' ZL' b) ↔ wL'.vle a b
    rw [@comap_vle_iff ZL' K̃ _ _ wK.1 (algebraMap ZL' K̃)]
    change wK_L'.1.vle (algebraMap L' K̃ a) (algebraMap L' K̃ b) ↔ wL'.vle a b
    exact wK_L'.2.vle_iff_vle a b⟩
  have : Algebra.IsSeparable L' ZL' := by
    let := wK.1; exact ValuationSubring.instIsSeparableDecompositionField _
  have : IsHenselization L' ZL' := ⟨inferInstance, IsHenselian.of_ringEquiv eZL' heZL'_c,
    fun E hE ↦ by
      let E' := IntermediateField.lift E; let := wK.1
      let eE : E ≃+* E' := ⟨⟨fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩,
        fun y ↦ ⟨⟨y.1, IntermediateField.lift_le E y.2⟩,
          (IntermediateField.mem_lift ⟨y.1, IntermediateField.lift_le E y.2⟩).mp y.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      have : letI := @ValuativeRel.comap E' K̃ _ _ wK.1 (algebraMap E' K̃); IsHenselian E' := by
        let := ValuativeRel.comap (algebraMap E ZL'); have : IsHenselian E := hE
        let := @ValuativeRel.comap E' K̃ _ _ wK.1 (algebraMap E' K̃)
        exact IsHenselian.of_ringEquiv eE.symm (by
          ext x y; rw [@comap_vle_iff E' E _ _ (ValuativeRel.comap (algebraMap E ZL')),
            @comap_vle_iff E ZL' _ _ wZL', @comap_vle_iff ZL' K̃ _ _ wK.1,
            @comap_vle_iff E' K̃ _ _ wK.1]; rfl)
      exact eq_top_iff.mpr fun x _ ↦ (IntermediateField.mem_lift x).mp
        ((subsingleton_extensions_iff_decompositionField_le E').mp (by
          let := @ValuativeRel.comap E' K̃ _ _ wK.1 (algebraMap E' K̃)
          exact IsHenselian.subsingleton_extensions) x.2)⟩
  obtain ⟨eH, heH_c⟩ :=
    IsHenselization.exists_algEquiv_henselization (K := L') (H := ZL') (defaultExtension L')
  exact (isInseparablyDefectless_congr_ringEquiv eL.toRingEquiv heL_c).mpr <|
    (isInseparablyDefectless_iff_isInseparablyDefectless_henselization (p := p)
      (defaultExtension L')).mpr (by
        let := henselizationValuativeRel (defaultExtension L')
        exact (isInseparablyDefectless_congr_ringEquiv eH.toRingEquiv heH_c).mp hZL'_id)

end OverAlgClosure

end ValuativeRel

