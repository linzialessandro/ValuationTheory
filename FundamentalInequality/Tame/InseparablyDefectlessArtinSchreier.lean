/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.ArtinSchreierPurelyInseparable
public import FundamentalInequality.Tame.InseparablyDefectlessTransfer

/-!
# Artin–Schreier step for inseparably defectless fields (Kuhlmann, §14.7)

Formalizes the Artin–Schreier step (`IsInseparablyDefectless.of_artinSchreier`) in the
proof of **Kuhlmann, §14.7, Lemma 14.29**.
-/

@[expose] public section

open IntermediateField ValuativeExtension ValuativeRel
open scoped ValuativeRel

universe u v

namespace ValuativeRel

private theorem isDefectlessIn_of_immediate_square {K L K₁ K₂ K₁₂ : Type*}
    [Field K] [Field L] [Field K₁] [Field K₂] [Field K₁₂]
    [Algebra K L] [Algebra L K₂] [Algebra K K₂] [IsScalarTower K L K₂]
    [Algebra K K₁] [Algebra K₁ K₁₂] [Algebra K K₁₂] [IsScalarTower K K₁ K₁₂]
    [FiniteDimensional K L] [FiniteDimensional L K₂] [FiniteDimensional K K₂]
    [FiniteDimensional K K₁] [FiniteDimensional K₁ K₁₂] [FiniteDimensional K K₁₂]
    [ValuativeRel K] [ValuativeRel L] [ValuativeRel K₁] [wK₂ : ValuativeRel K₂]
    [ValuativeRel K₁₂] [ValuativeExtension K L] [ValuativeExtension L K₂]
    [ValuativeExtension K K₂] [ValuativeExtension K K₁] [ValuativeExtension K₁ K₁₂]
    [ValuativeExtension K K₁₂] [IsHenselian K] [IsHenselian L]
    (eK₂ : K₁₂ ≃ₐ[K] K₂) (heK₂ : ValuativeRel.comap eK₂.symm.toRingHom = wK₂)
    (hdefK₁ : IsDefectlessIn K K₁)
    (himmL : ValuativeExtension.IsImmediate K L)
    (hK₁K₁₂_ef : ramificationIdx K₁ K₁₂ = 1 ∧ inertiaDeg K₁ K₁₂ = 1)
    (hd_eq : Module.finrank L K₂ = Module.finrank K K₁) : IsDefectlessIn L K₂ := by
  have hKL_ef := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himmL
  have he_eq : ramificationIdx L K₂ = ramificationIdx K K₁ := by
    rw [← one_mul (ramificationIdx L K₂), ← hKL_ef.1,
      ramificationIdx_mul_ramificationIdx (K := K) (F := L) (L := K₂),
      ramificationIdx_eq_of_algEquiv eK₂.symm heK₂,
      ← ramificationIdx_mul_ramificationIdx (K := K) (F := K₁) (L := K₁₂),
      hK₁K₁₂_ef.1, mul_one]
  have hf_eq : inertiaDeg L K₂ = inertiaDeg K K₁ := by
    rw [← one_mul (inertiaDeg L K₂), ← hKL_ef.2,
      inertiaDeg_mul_inertiaDeg (K := K) (F := L) (L := K₂),
      inertiaDeg_eq_of_algEquiv eK₂.symm heK₂,
      ← inertiaDeg_mul_inertiaDeg (K := K) (F := K₁) (L := K₁₂),
      hK₁K₁₂_ef.2, mul_one]
  have : Subsingleton (extensions K K₁) := IsHenselian.subsingleton_extensions
  have : Subsingleton (extensions L K₂) := IsHenselian.subsingleton_extensions
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton L K₂,
    he_eq, hf_eq, hd_eq]
  exact (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K₁).mp
    hdefK₁

section OverAlgClosure

variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K

private theorem eq_bot_of_isPurelyInseparable_of_isImmediate [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K)
    (E : IntermediateField K K̃) (hEpi : IsPurelyInseparable K E) (hEimm : IsImmediateIn K E) :
    E = ⊥ :=
  le_bot_iff.mp fun x hx ↦ by
    have hFxE : K⟮x⟯ ≤ E := adjoin_simple_le_iff.mpr hx
    have : FiniteDimensional K K⟮x⟯ :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hFxpi : IsPurelyInseparable K K⟮x⟯ := by
      have : ExpChar K p := .prime hp.out
      exact (isPurelyInseparable_iff_pow_mem K p).mpr fun y ↦
        let ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p (⟨y.1, hFxE y.2⟩ : E)
        ⟨n, c, Subtype.ext (by simpa using congrArg (Subtype.val : E → K̃) hc)⟩
    let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap K⟮x⟯ K̃)
    let := ValuativeRel.comap (algebraMap E K̃)
    have := valuativeExtension_of_intermediateField K⟮x⟯
    have := valuativeExtension_of_intermediateField E
    let : Algebra K⟮x⟯ E := (IntermediateField.inclusion hFxE).toAlgebra
    have : IsScalarTower K K⟮x⟯ E := .of_algebraMap_eq fun _ ↦ rfl
    have : ValuativeExtension K⟮x⟯ E :=
      ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
    have hFximm : ValuativeExtension.IsImmediate K K⟮x⟯ :=
      ⟨fun γ ↦ let ⟨δ, hδ⟩ := hEimm.1 (mapValueGroupWithZero K⟮x⟯ E γ)
        ⟨δ, (mapValueGroupWithZero_strictMono (A := K⟮x⟯) (B := E)).injective
          (hδ ▸ congrArg (fun f : _ →*₀ _ ↦ f δ)
            (mapValueGroupWithZero_comp (K := K) (F := K⟮x⟯) (L := E)))⟩,
        fun r ↦ let ⟨s, hs⟩ := hEimm.2 (algebraMap 𝓀[K⟮x⟯] 𝓀[E] r)
        ⟨s, (algebraMap 𝓀[K⟮x⟯] 𝓀[E]).injective
          (by rw [← IsScalarTower.algebraMap_apply 𝓀[K], hs])⟩⟩
    have : Subsingleton (extensions K K⟮x⟯) := IsHenselian.subsingleton_extensions
    exact (IntermediateField.finrank_eq_one_iff.mp
      (finrank_eq_one_of_isImmediate_of_isDefectlessIn K K⟮x⟯ hFximm
        (hK K⟮x⟯ hFxpi))) ▸ mem_adjoin_simple_self K x

private theorem isDefectlessIn_artinSchreier_case3 [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K) {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (K₁ : IntermediateField K K̃) [FiniteDimensional K K₁]
    [hK₁pi : IsPurelyInseparable K K₁]
    (φ : K̃ →ₐ[K₁] AlgebraicClosure K₁)
    (hφϑ : (φ ϑ) ^ p - φ ϑ = algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ a))
    (hmem₁ : φ ϑ ∉ (⊥ : IntermediateField K₁ (AlgebraicClosure K₁)))
    (e₁₂ : extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ K⟮ϑ⟯) ≃ₐ[K₁]
      K₁⟮φ ϑ⟯)
    (himm₁ : letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap K₁ K̃)
      haveI := valuativeExtension_of_intermediateField K₁
      haveI : IsHenselian K₁ := .of_algebraic (K := K) (L := K₁)
      IsImmediateIn K₁ K₁⟮φ ϑ⟯) :
    letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
    IsDefectlessIn K⟮ϑ⟯ (extendScalars (le_sup_right : K⟮ϑ⟯ ≤ K₁ ⊔ K⟮ϑ⟯)) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let L : IntermediateField K K̃ := K⟮ϑ⟯; let := ValuativeRel.comap (algebraMap L K̃)
  have := valuativeExtension_of_intermediateField L; have : CharP K̃ p := charP_algebraicClosure
  have : IsHenselian L := .of_algebraic (K := K) (L := L)
  have hdegL := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have : FiniteDimensional K L :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let K₂ := extendScalars (le_sup_right : L ≤ K₁ ⊔ L)
  have : FiniteDimensional L K₂ := finiteDimensional_extendScalars_sup L K₁
  have : FiniteDimensional K K₂ := .trans K L K₂
  let := ValuativeRel.comap (algebraMap K₁ K̃)
  have := valuativeExtension_of_intermediateField K₁
  have : IsHenselian K₁ := .of_algebraic (K := K) (L := K₁)
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K K₁).injective p
  have hK₁id : IsInseparablyDefectless K₁ := hK.of_isPurelyInseparable
  let K₁₂ := extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ L)
  let eK₂ : K₁₂ ≃ₐ[K] K₂ :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have : FiniteDimensional K K₁₂ := eK₂.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K₁ K₁₂ := .right K K₁ K₁₂
  have : FiniteDimensional K₁ K₁⟮φ ϑ⟯ := e₁₂.toLinearEquiv.finiteDimensional
  have hno_imm := eq_bot_of_isPurelyInseparable_of_isImmediate (p := p) hK₁id
  have himmL := (isIndependentArtinSchreierDefect_of_isPurelyInseparable
    (φ.restrictScalars K) hϑ hmem hmem₁ himm₁
    (isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable
      hno_imm (φ ϑ))).1
  let wK₂ : ValuativeRel K₂ := ValuativeRel.comap (algebraMap K₂ K̃)
  let wK₁₂ : ValuativeRel K₁₂ := ValuativeRel.comap (algebraMap K₁₂ K̃)
  have : ValuativeExtension L K₂ :=
    valuativeExtension_extendScalars (le_sup_right : L ≤ K₁ ⊔ L)
  have : ValuativeExtension K₁ K₁₂ :=
    valuativeExtension_extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ L)
  have : ValuativeExtension K K₂ := comp (K := K) (F := L) (L := K₂)
  have : ValuativeExtension K K₁₂ := comp (K := K) (F := K₁) (L := K₁₂)
  have hK₁K₁₂_ef : ramificationIdx K₁ K₁₂ = 1 ∧ inertiaDeg K₁ K₁₂ = 1 := by
    let := absoluteValuativeRel K₁; have := absoluteValuativeExtension K₁
    let := ValuativeRel.comap (algebraMap K₁⟮φ ϑ⟯ (AlgebraicClosure K₁))
    have : ValuativeExtension K₁ K₁⟮φ ϑ⟯ :=
      valuativeExtension_of_intermediateField K₁⟮φ ϑ⟯
    have h1 := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm₁
    have he₁₂ := comap_algEquiv_eq_of_isHenselian (F := K₁) e₁₂.symm
    exact ⟨(ramificationIdx_eq_of_algEquiv e₁₂.symm he₁₂).symm.trans h1.1,
      (inertiaDeg_eq_of_algEquiv e₁₂.symm he₁₂).symm.trans h1.2⟩
  have heK₂ : ValuativeRel.comap eK₂.symm.toRingHom = wK₂ := by
    ext x y; rw [@comap_vle_iff K₂ K₁₂ _ _ wK₁₂,
      @comap_vle_iff K₁₂ K̃ _ _ (absoluteValuativeRel K),
      @comap_vle_iff K₂ K̃ _ _ (absoluteValuativeRel K)]; rfl
  have hd_eq : Module.finrank L K₂ = Module.finrank K K₁ :=
    Nat.eq_of_mul_eq_mul_left hp.out.pos (by
      rw [← hdegL, Module.finrank_mul_finrank, ← eK₂.toLinearEquiv.finrank_eq,
        ← Module.finrank_mul_finrank K K₁ K₁₂, mul_comm, e₁₂.toLinearEquiv.finrank_eq,
        (finrank_adjoin_eq_prime_of_artinSchreier hφϑ hmem₁).1, hdegL])
  exact isDefectlessIn_of_immediate_square eK₂ heK₂
    (hK K₁ hK₁pi) himmL hK₁K₁₂_ef hd_eq

private theorem isDefectlessIn_artinSchreier_of_not_mem [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K) {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (K₁ : IntermediateField K K̃) [FiniteDimensional K K₁]
    [hK₁pi : IsPurelyInseparable K K₁]
    (φ : K̃ →ₐ[K₁] AlgebraicClosure K₁)
    (hmem₁ : φ ϑ ∉ (⊥ : IntermediateField K₁ (AlgebraicClosure K₁))) :
    letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
    IsDefectlessIn K⟮ϑ⟯ (extendScalars (le_sup_right : K⟮ϑ⟯ ≤ K₁ ⊔ K⟮ϑ⟯)) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let L : IntermediateField K K̃ := K⟮ϑ⟯; let := ValuativeRel.comap (algebraMap L K̃)
  have hKL := valuativeExtension_of_intermediateField L
  have : FiniteDimensional K L :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let K₂ := extendScalars (le_sup_right : L ≤ K₁ ⊔ L)
  have : FiniteDimensional L K₂ := finiteDimensional_extendScalars_sup L K₁
  have : FiniteDimensional K K₂ := .trans K L K₂
  let := ValuativeRel.comap (algebraMap K₁ K̃)
  have hKK₁ := valuativeExtension_of_intermediateField K₁
  have : IsHenselian K₁ := .of_algebraic (K := K) (L := K₁)
  have : CharP K₁ p := charP_of_injective_algebraMap (algebraMap K K₁).injective p
  let K₁₂ := extendScalars (le_sup_left : K₁ ≤ K₁ ⊔ L)
  let eK₂ : K₁₂ ≃ₐ[K] K₂ :=
    ⟨⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have : FiniteDimensional K K₁₂ := eK₂.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K₁ K₁₂ := .right K K₁ K₁₂
  have hφϑ : (φ ϑ) ^ p - φ ϑ =
      algebraMap K₁ (AlgebraicClosure K₁) (algebraMap K K₁ a) := by
    rw [← map_pow, ← map_sub, hϑ, IsScalarTower.algebraMap_apply K K₁ _, φ.commutes]
  have hrange : (φ.comp K₁₂.val).fieldRange = K₁⟮φ ϑ⟯ := by
    refine le_antisymm ?_ (adjoin_simple_le_iff.mpr
      ⟨⟨ϑ, (le_sup_right : L ≤ K₁ ⊔ L) (mem_adjoin_simple_self K ϑ)⟩, rfl⟩)
    rintro _ ⟨x, rfl⟩
    let P : IntermediateField K K̃ :=
      { K₁⟮φ ϑ⟯.toSubfield.comap φ.toRingHom with
        algebraMap_mem' := fun c ↦ by
          change φ (algebraMap K K̃ c) ∈ K₁⟮φ ϑ⟯
          rw [IsScalarTower.algebraMap_apply K K₁ K̃, φ.commutes]
          exact K₁⟮φ ϑ⟯.algebraMap_mem _ }
    exact (sup_le (fun y hy ↦ by
        change φ (algebraMap K₁ K̃ ⟨y, hy⟩) ∈ K₁⟮φ ϑ⟯
        rw [φ.commutes]; exact K₁⟮φ ϑ⟯.algebraMap_mem _)
      (adjoin_simple_le_iff.mpr (mem_adjoin_simple_self K₁ (φ ϑ))) : K₁ ⊔ L ≤ P) x.2
  let e₁₂ : K₁₂ ≃ₐ[K₁] K₁⟮φ ϑ⟯ :=
    (φ.comp K₁₂.val).equivFieldRange.trans (equivOfEq hrange)
  have : FiniteDimensional K₁ K₁⟮φ ϑ⟯ := e₁₂.toLinearEquiv.finiteDimensional
  by_cases hleast : ∃ γ, IsLeast (artinSchreierValueSet p (algebraMap K K₁ a)) γ
  · obtain ⟨γ, hγ⟩ := hleast
    have : Subsingleton (extensions K K₁) := IsHenselian.subsingleton_extensions
    have hdef1 : IsDefectlessIn K₁ K₁⟮φ ϑ⟯ :=
      (eq_or_lt_of_le (one_le_of_mem_artinSchreierValueSet hφϑ hmem₁ hγ.1)).elim
        (fun h1 ↦ ((artinSchreier_case1 hφϑ hmem₁ (h1.symm ▸ hγ)).1
          K₁⟮φ ϑ⟯ le_rfl inferInstance).2.2)
        (fun hgt ↦ (artinSchreier_case2 hφϑ hmem₁ ⟨γ, hγ, hgt⟩).1)
    exact IsDefectlessIn.tower_top K L K₂ ((isDefectlessIn_congr eK₂.symm).mpr
      (IsDefectlessIn.trans K K₁ K₁₂ (hK K₁ hK₁pi) fun w ↦ by
        rw [Subsingleton.elim w ⟨_, hKK₁⟩]
        exact (isDefectlessIn_congr e₁₂).mpr hdef1)) ⟨_, hKL⟩
  · exact isDefectlessIn_artinSchreier_case3 hK hϑ hmem K₁ φ hφϑ hmem₁ e₁₂
      (artinSchreier_case3 hφϑ hmem₁ hleast).1

/-- **Kuhlmann, §14.7** (Artin–Schreier step of Lemma 14.29): an Artin–Schreier extension of a
henselian inseparably defectless field of char `p > 0` is inseparably defectless. -/
theorem IsInseparablyDefectless.of_artinSchreier [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K) {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) :
    letI := absoluteValuativeRel K; letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
    IsInseparablyDefectless K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let L : IntermediateField K K̃ := K⟮ϑ⟯; let := ValuativeRel.comap (algebraMap L K̃)
  have hKL := valuativeExtension_of_intermediateField L
  have : CharP K̃ p := charP_algebraicClosure
  have : IsHenselian L := .of_algebraic (K := K) (L := L)
  have : IsGalois K L := isGalois_adjoin_artinSchreier hϑ
  have : FiniteDimensional K L :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  intro M _ hM; obtain ⟨M', _, _, ⟨eM⟩⟩ := exists_algEquiv_pi (F := L) (M := M) (Ω := K̃)
  obtain ⟨K₁, _, hK₁pi, hM'le⟩ :=
    exists_finiteDimensional_isPurelyInseparable_le_sup (p := p) L M'
  let K₂ := extendScalars (le_sup_right : L ≤ K₁ ⊔ L)
  have : FiniteDimensional L K₂ := finiteDimensional_extendScalars_sup L K₁
  suffices hdef : IsDefectlessIn L K₂ by
    let : Algebra M' K₂ := RingHom.toAlgebra (IntermediateField.inclusion hM'le).toRingHom
    have : IsScalarTower L M' K₂ := .of_algebraMap_eq fun _ ↦ rfl
    exact (isDefectlessIn_congr eM).mpr (IsDefectlessIn.of_tower L M' K₂ hdef)
  have : FiniteDimensional K K₂ := .trans K L K₂
  let φ : K̃ →ₐ[K₁] AlgebraicClosure K₁ := IsAlgClosed.lift
  by_cases hmem₁ : φ ϑ ∈ (⊥ : IntermediateField K₁ (AlgebraicClosure K₁))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem₁
    have hsup : K₁ ⊔ L = K₁ := sup_eq_left.mpr (adjoin_simple_le_iff.mpr
      ((φ.injective (hc.symm.trans (φ.commutes c).symm)).symm ▸ c.2))
    let eK₂K₁ : K₂ ≃ₐ[K] K₁ :=
      ⟨⟨fun x ↦ ⟨x.1, hsup ▸ x.2⟩,
        fun x ↦ ⟨x.1, (le_sup_left : K₁ ≤ K₁ ⊔ L) x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    exact IsDefectlessIn.tower_top K L K₂
      ((isDefectlessIn_congr eK₂K₁).mpr (hK K₁ hK₁pi)) ⟨_, hKL⟩
  · exact isDefectlessIn_artinSchreier_of_not_mem hK hϑ hmem K₁ φ hmem₁


end OverAlgClosure

end ValuativeRel
