/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Lemma9_26
public import ValuationTheory.Tame.Lemma13_40Helpers

/-!
# Relatively algebraically closed subfields of tame fields (Kuhlmann, Lemma 13.40)

This file formalizes **Kuhlmann, Lemma 13.40** (§13.9): if `(L, v)` is a tame field,
`K ⊂ L` is relatively algebraically closed in `L`, and the residue field extension `𝓀[L] / 𝓀[K]`
is algebraic, then `(K, v)` is a tame field, `𝓀[K] = 𝓀[L]` (the residue field map is surjective),
and `vK` is pure in `vL`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Lemma 13.40.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

open IntermediateField in
private lemma lem13_40_isSeparable_residueField_of_algEquiv
    {K K₁ K₁' : Type*} [Field K] [Field K₁] [Field K₁'] [Algebra K K₁] [Algebra K K₁']
    [ValuativeRel K] [w₁ : ValuativeRel K₁] [ValuativeRel K₁']
    [ValuativeExtension K K₁] [ValuativeExtension K K₁']
    (e : K₁ ≃ₐ[K] K₁') (he : ValuativeRel.comap e.toRingHom = w₁)
    (hsep : Algebra.IsSeparable 𝓀[K] 𝓀[K₁']) : Algebra.IsSeparable 𝓀[K] 𝓀[K₁] := by
  let : Algebra K₁ K₁' := e.toRingHom.toAlgebra
  have : IsScalarTower K K₁ K₁' := .of_algebraMap_eq fun k ↦ (e.commutes k).symm
  have : ValuativeExtension K₁ K₁' := ⟨fun _ _ ↦ by rw [← he, ValuativeRel.comap_vle_iff]; rfl⟩
  have : IsScalarTower 𝓀[K] 𝓀[K₁] 𝓀[K₁'] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := K) (B := K₁) (C := K₁')]; rfl
  refine ⟨fun x ↦ ?_⟩
  have hx := hsep.isSeparable 𝓀[K] (algebraMap 𝓀[K₁] 𝓀[K₁'] x)
  rwa [IsSeparable, minpoly.algebraMap_eq (algebraMap 𝓀[K₁] 𝓀[K₁']).injective] at hx

private lemma lem13_40_eq_bot_of_finiteDimensional_of_isPurelyWild {K L : Type u}
    [Field K] [Field L] [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsHenselian K] [IsHenselian L] (hL : IsTameField L)
    (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    (hresAlg : Algebra.IsAlgebraic 𝓀[K] 𝓀[L])
    (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (K₁ : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K K₁]
    (hpw : IsPurelyWild K K₁) : K₁ = ⊥ := by
  have : ExpChar 𝓀[K] p := .prime hp.out; have hp_eq := ringExpChar.eq 𝓀[K] p
  have : PerfectField L := hL.perfectField
  have : PerfectField K := perfectField_of_relativelyAlgClosed hrel
  have : Algebra.IsSeparable K K₁ := inferInstance; have : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := hresAlg
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K K₁
  let f : K[X] := minpoly K α; have hα_int : IsIntegral K α := IsIntegral.of_finite K α
  have hf_monic : f.Monic := minpoly.monic hα_int
  have hf_deg : f.natDegree = Module.finrank K K₁ := by
    rw [← adjoin.finrank hα_int, hα]; exact topEquiv.toLinearEquiv.finrank_eq
  have hfL_irred :=
    lem13_40_irreducible_map_of_relativelyAlgClosed hrel hf_monic (minpoly.irreducible hα_int)
  let Lbar := AlgebraicClosure L
  let ι : K₁ →ₐ[K] Lbar := IsAlgClosed.lift; let K₁' : IntermediateField K Lbar := ι.fieldRange
  let eK₁ : K₁ ≃ₐ[K] K₁' := AlgEquiv.ofInjectiveField ι
  have : FiniteDimensional K K₁' := eK₁.toLinearEquiv.finiteDimensional
  have : Algebra.IsSeparable K K₁' := inferInstance
  let α' : Lbar := ι α; let M : IntermediateField L Lbar := L⟮α'⟯
  have hK₁'M : K₁' ≤ M.restrictScalars K := by
    have hle : (⊤ : IntermediateField K K₁) ≤ (M.restrictScalars K).comap ι :=
      hα ▸ adjoin_simple_le_iff.mpr (mem_adjoin_simple_self L α')
    rintro _ ⟨y, rfl⟩; exact hle (mem_top : y ∈ (⊤ : IntermediateField K K₁))
  let : Algebra K₁' M := (inclusion hK₁'M).toRingHom.toAlgebra
  have : IsScalarTower K K₁' M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let pb : PowerBasis K K₁' :=
    ((adjoin.powerBasis hα_int).map ((equivOfEq hα).trans topEquiv)).map eK₁
  have hα'_root : Polynomial.aeval α' (f.map (algebraMap K L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; change Polynomial.aeval (ι α) f = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hminL : minpoly L α' = f.map (algebraMap K L) :=
    (minpoly.eq_of_irreducible_of_monic hfL_irred hα'_root (hf_monic.map _)).symm
  have hα'_int_L : IsIntegral L α' := ⟨f.map (algebraMap K L), hf_monic.map _, hα'_root⟩
  have : FiniteDimensional L M := adjoin.finiteDimensional hα'_int_L
  let pbM : PowerBasis L M := adjoin.powerBasis hα'_int_L
  have hdim_eq : pbM.dim = pb.dim := by
    rw [← pbM.finrank, ← pb.finrank, adjoin.finrank hα'_int_L, hminL,
      Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hf_deg,
      eK₁.toLinearEquiv.finrank_eq]
  let bM : Module.Basis (Fin pb.dim) L M := pbM.basis.reindex (finCongr hdim_eq)
  have hb (i : Fin pb.dim) : bM i = algebraMap K₁' M (pb.basis i) := by
    apply Subtype.ext
    simp only [bM, Module.Basis.reindex_apply, finCongr_symm, pbM.basis_eq_pow, pb.basis_eq_pow,
      map_pow]
    change (pbM.gen : Lbar) ^ (i : ℕ) = (pb.gen : Lbar) ^ (i : ℕ); rfl
  have hsep_K₁'M : separableClosure K₁' M = ⊥ := separableClosure_eq_bot_of_relativelyAlgClosed
    (lem13_40_relativelyAlgClosed_of_common_basis hrel pb.basis bM hb)
  let := absoluteValuativeRel L; have := absoluteValuativeExtension L
  have : ValuativeExtension K Lbar := comp (K := K) (F := L) (L := Lbar)
  let := ValuativeRel.comap (algebraMap M Lbar); have := valuativeExtension_of_intermediateField M
  have : ValuativeExtension K M := comp (K := K) (F := L) (L := M)
  let := ValuativeRel.comap (algebraMap K₁' Lbar)
  have := valuativeExtension_of_intermediateField K₁'
  have : ValuativeExtension K₁' M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have : IsHenselian M := IsHenselian.of_algebraic (K := L) (L := M)
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let wK₁ : ValuativeRel K₁ := ValuativeRel.comap (algebraMap K₁ (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField K₁
  have heK₁ : ValuativeRel.comap eK₁.toRingHom = wK₁ := by
    have : Subsingleton (extensions K K₁) := IsHenselian.subsingleton_extensions
    let ext1 : extensions K K₁ := ⟨ValuativeRel.comap eK₁.toRingHom, by
      let := ValuativeRel.comap eK₁.toRingHom
      exact ⟨fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff]
        change eK₁ (algebraMap K K₁ a) ≤ᵥ eK₁ (algebraMap K K₁ b) ↔ a ≤ᵥ b
        rw [eK₁.commutes a, eK₁.commutes b, vle_iff_vle]⟩⟩
    let ext2 : extensions K K₁ := ⟨wK₁, ‹ValuativeExtension K K₁›⟩
    exact congrArg Subtype.val (Subsingleton.elim ext1 ext2)
  obtain ⟨n₁, hn₁⟩ := exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := K₁)
  have := finite_valueGroup_quotient (K := K) (L := K₁)
  obtain ⟨n₂, hn₂⟩ := IsPGroup.iff_card.mp (hp_eq ▸ hpw.1)
  have := finite_residueField_extension (K := K) (L := K₁)
  have : IsPurelyInseparable 𝓀[K] 𝓀[K₁] := hpw.2
  obtain ⟨n₃, hn₃⟩ :=
    lem13_40_exists_finrank_eq_pow_of_isPurelyInseparable (F := 𝓀[K]) (E := 𝓀[K₁]) p
  let m := n₁ + n₂ + n₃
  have hfinK₁_pow : Module.finrank K K₁ = p ^ m := by
    rw [hn₁, hp_eq, show ramificationIdx K K₁ = p ^ n₂ by
      rw [ramificationIdx, Subgroup.index_eq_card]; exact hn₂,
      show inertiaDeg K K₁ = p ^ n₃ from hn₃, ← pow_add, ← pow_add]
  have hfinK₁'_pow : Module.finrank K K₁' = p ^ m := by
    rw [← eK₁.toLinearEquiv.finrank_eq, hfinK₁_pow]
  have hfinM_pow : Module.finrank L M = p ^ m := by
    rw [pbM.finrank, hdim_eq, ← pb.finrank, hfinK₁'_pow]
  obtain ⟨hcop_LM, hsep_LM, hdef_LM⟩ := hL M le_top ‹FiniteDimensional L M›
  have hcop_LM' : Nat.Coprime (ramificationIdx L M) p := by
    simpa [RamificationIdxCoprime, (ringExpChar_residueField_eq K L).trans hp_eq] using hcop_LM
  have : Algebra.IsSeparable 𝓀[L] 𝓀[M] := by simpa [ResidueFieldSeparable] using hsep_LM
  have : Subsingleton (extensions L M) := IsHenselian.subsingleton_extensions
  have hef_LM : ramificationIdx L M * inertiaDeg L M = p ^ m := hfinM_pow ▸
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton L M).mp hdef_LM
  have he_LM : ramificationIdx L M = 1 := Nat.dvd_one.mp ((hcop_LM'.pow_right m).gcd_eq_one ▸
    Nat.dvd_gcd dvd_rfl ⟨inertiaDeg L M, hef_LM.symm⟩)
  have hf_LM : Module.finrank 𝓀[L] 𝓀[M] = p ^ m := by simpa [inertiaDeg, he_LM] using hef_LM
  have : IsScalarTower 𝓀[K] 𝓀[L] 𝓀[M] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := K) (B := L) (C := M)]; rfl
  have : IsScalarTower 𝓀[K] 𝓀[K₁'] 𝓀[M] := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [lem13_40_residue_algebraMap_comp (A := K) (B := K₁') (C := M)]; rfl
  have := finite_residueField_extension (K := L) (L := M)
  have := finite_residueField_extension (K := K) (L := K₁')
  have hdeg_le₃ : Module.finrank 𝓀[K] 𝓀[K₁'] ≤ p ^ m := by
    rw [← hfinK₁'_pow]; have h1 := ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K₁')
    have h2 := one_le_ramificationIdx (K := K) (L := K₁')
    exact le_trans (Nat.le_mul_of_pos_left _ h2) h1
  obtain ⟨hf_K₁', hsep_K₁'⟩ := lem13_40_residue_separable_and_finrank p m
    (separableClosure_residueField_eq_bot hsep_K₁'M) hf_LM hdeg_le₃
  have hf_K₁ : inertiaDeg K K₁ = Module.finrank K K₁ := by
    rw [inertiaDeg_eq_of_algEquiv eK₁ heK₁, inertiaDeg, hf_K₁', hfinK₁_pow]
  have he_K₁ : ramificationIdx K K₁ = 1 := by
    have h1 := ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K₁)
    have h2 := one_le_ramificationIdx (K := K) (L := K₁)
    have h3 : 0 < Module.finrank K K₁ := Module.finrank_pos
    rw [hf_K₁] at h1
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right (by simpa using h1) h3) h2
  have hdef_K₁ : IsDefectlessIn K K₁ := by
    have : Subsingleton (extensions K K₁) := IsHenselian.subsingleton_extensions
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K₁,
      he_K₁, hf_K₁, one_mul]
  have hsep_K₁ : Algebra.IsSeparable 𝓀[K] 𝓀[K₁] :=
    lem13_40_isSeparable_residueField_of_algEquiv eK₁ heK₁ hsep_K₁'
  have hle_ram := le_absoluteRamificationField_of_satisfiesTameExtensionConditions K₁
    ⟨by simp [RamificationIdxCoprime, he_K₁],
     by simpa [ResidueFieldSeparable] using hsep_K₁, hdef_K₁⟩
  have hinf_bot := inf_absoluteRamificationField_eq_bot_of_isPurelyWild hpw
  rwa [inf_eq_left.mpr hle_ram] at hinf_bot

/-! ### Kuhlmann, Lemma 13.40 -/

/-- **Kuhlmann, Lemma 13.40** (tameness part): if `(L, v)` is a tame field, `K` is relatively
algebraically closed in `L`, and `𝓀[L] / 𝓀[K]` is algebraic, then `(K, v)` is a tame field. -/
theorem isTameField_of_relativelyAlgClosed {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian K] [IsHenselian L]
    (hL : IsTameField L)
    (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    (hresAlg : Algebra.IsAlgebraic 𝓀[K] 𝓀[L]) : IsTameField K := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize ringExpChar 𝓀[K] = p at hp_exp
  cases hp_exp with
  | zero => exact isTameField_of_charZero_residueField
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    refine ((isTameField_tfae (K := K)).out 1 2).mpr fun K₁ hK₁_pw ↦ ?_
    refine eq_bot_iff.mpr (le_of_forall_finiteDimensional_le fun E hE _ ↦ ?_)
    have hE_pw : IsPurelyWild K E :=
      isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mpr <|
        le_bot_iff.mp ((inf_le_inf_right _ hE).trans
          (isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hK₁_pw).le)
    exact (lem13_40_eq_bot_of_finiteDimensional_of_isPurelyWild hL hrel hresAlg p E hE_pw).le

/-- **Kuhlmann, Lemma 13.40** (§13.9): if `(L, v)` is a tame field, `K` is relatively
algebraically closed in `L`, and `𝓀[L] / 𝓀[K]` is algebraic, then `(K, v)` is henselian and tame,
`𝓀[K] → 𝓀[L]` is surjective, and `vK` is pure in `vL`. -/
theorem lemma13_40 {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian L]
    (hL : IsTameField L)
    (hrel : ∀ x : L, IsAlgebraic K x → x ∈ Set.range (algebraMap K L))
    (hresAlg : Algebra.IsAlgebraic 𝓀[K] 𝓀[L]) :
    IsHenselian K ∧
      (∀ [IsHenselian K], IsTameField K) ∧
      Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) ∧
      ∀ {a : L}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : K}, b ≠ 0 →
        valuation L (a ^ n) = valuation L (algebraMap K L b) →
          ∃ x : K, x ≠ 0 ∧ valuation L (algebraMap K L x) = valuation L a := by
  have hsep : separableClosure K L = ⊥ := separableClosure_eq_bot_of_relativelyAlgClosed hrel
  have hHensK : IsHenselian K := isHenselian_of_separableClosure_eq_bot hsep
  have hK : IsTameField K := isTameField_of_relativelyAlgClosed hL hrel hresAlg
  have : PerfectField 𝓀[K] := hK.isClosedUnderPurelyWildPthRoots.perfectField_residueField
  have : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := hresAlg
  have : Algebra.IsSeparable 𝓀[K] 𝓀[L] := inferInstance
  have hsep_res : separableClosure 𝓀[K] 𝓀[L] = ⊥ := separableClosure_residueField_eq_bot hsep
  have hresSurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) := fun x ↦
    mem_bot.mp (hsep_res ▸ mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable 𝓀[K] x))
  have hdiv : ∀ y : K, y ≠ 0 →
      ∃ z : K, z ≠ 0 ∧ valuation K (z ^ ringExpChar 𝓀[K]) = valuation K y := fun y hy ↦ by
    obtain ⟨δ, hδ⟩ := hK.exists_pow_eq
      (Units.mk0 (valuation K y) ((Valuation.ne_zero_iff _).mpr hy))
    obtain ⟨z, hz⟩ := valuation_surjective (K := K) δ.1
    exact ⟨z, fun h0 ↦ δ.ne_zero (by rw [← hz, h0, map_zero]),
      by rw [map_pow, hz]; exact congrArg Units.val hδ⟩
  refine ⟨hHensK, fun {_} ↦ isTameField_of_relativelyAlgClosed hL hrel hresAlg, hresSurj,
    fun {_} ha {_} hn {_} hb hval ↦
      mem_range_valueGroup_of_pow_mem_of_isDivisible hsep hresSurj hdiv ha hn hb hval⟩

end ValuativeRel

end
