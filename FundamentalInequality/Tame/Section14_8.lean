/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.Proposition14_27
public import FundamentalInequality.Tame.InseparablyDefectlessFinite
public import FundamentalInequality.Tame.DefectShift
public import FundamentalInequality.Ramification.RamificationTowerArtinSchreier

/-!
# A characterization of henselian defectless fields

In characteristic `p > 0`, a henselian valued field is defectless if and only
if it is separable-algebraically maximal and inseparably defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.8.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

private def extendScalarsEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    {E L : IntermediateField K F} (hEL : E ≤ L) :
    IntermediateField.extendScalars hEL ≃ₐ[K] L where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private def liftAlgEquiv {K F : Type*} [Field K] [Field F] [Algebra K F]
    {L : IntermediateField K F} (M : IntermediateField K L) :
    M ≃ₐ[K] IntermediateField.lift M where
  toFun x := ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩
  invFun y := ⟨⟨y.1, IntermediateField.lift_le M y.2⟩,
    (IntermediateField.mem_lift ⟨y.1, IntermediateField.lift_le M y.2⟩).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem eq_bot_of_isPurelyInseparable_of_isImmediate
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (hK : IsInseparablyDefectless K)
    (E : IntermediateField K (AlgebraicClosure K))
    (hEpi : IsPurelyInseparable K E) (hEimm : IsImmediateIn K E) :
    E = ⊥ :=
  le_bot_iff.mp fun x hx ↦ by
    have hFxE : K⟮x⟯ ≤ E := adjoin_simple_le_iff.mpr hx
    have : FiniteDimensional K K⟮x⟯ :=
      adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    have hFxpi : IsPurelyInseparable K K⟮x⟯ := by
      have : ExpChar K p := .prime hp.out
      exact (isPurelyInseparable_iff_pow_mem K p).mpr fun y ↦
        let ⟨n, c, hc⟩ := IsPurelyInseparable.pow_mem K p (⟨y.1, hFxE y.2⟩ : E)
        ⟨n, c, Subtype.ext (by simpa using congrArg (Subtype.val : E → AlgebraicClosure K) hc)⟩
    let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap K⟮x⟯ (AlgebraicClosure K))
    let := ValuativeRel.comap (algebraMap E (AlgebraicClosure K))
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

private theorem isDefectlessIn_artinSchreier
    {A : Type u} [Field A] [ValuativeRel A] [IsHenselian A]
    {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (hni : HasNoIndependentArtinSchreierDefect A p)
    (hinsep : IsInseparablyDefectless A)
    {a : A} {ϑ : AlgebraicClosure A}
    (hϑ : ϑ ^ p - ϑ = algebraMap A (AlgebraicClosure A) a)
    (hmem : ϑ ∉ (⊥ : IntermediateField A (AlgebraicClosure A))) :
    IsDefectlessIn A A⟮ϑ⟯ := by
  have : FiniteDimensional A A⟮ϑ⟯ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  by_cases hleast : ∃ γ, IsLeast (artinSchreierValueSet p a) γ
  · obtain ⟨γ, hγ⟩ := hleast
    exact (eq_or_lt_of_le (one_le_of_mem_artinSchreierValueSet hϑ hmem hγ.1)).elim
      (fun h1 ↦ ((artinSchreier_case1 hϑ hmem (h1.symm ▸ hγ)).1
        A⟮ϑ⟯ le_rfl inferInstance).2.2)
      (fun hgt ↦ (artinSchreier_case2 hϑ hmem ⟨γ, hγ, hgt⟩).1)
  · have himm : IsImmediateIn A A⟮ϑ⟯ := (artinSchreier_case3 hϑ hmem hleast).1
    have hind : IsIndependentArtinSchreierDefect p ϑ :=
      isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable
        (eq_bot_of_isPurelyInseparable_of_isImmediate (p := p) hinsep) ϑ
    exact (hni a ϑ hϑ hmem himm hind).elim

private theorem isDefectlessIn_of_artinSchreier_generator
    {A E : Type u} [Field A] [Field E] [Algebra A E] [ValuativeRel A] [IsHenselian A]
    {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (hni : HasNoIndependentArtinSchreierDefect A p)
    (hinsep : IsInseparablyDefectless A)
    (hdeg : Module.finrank A E = p)
    {α : E} {c : A} (hα : α ^ p - α = algebraMap A E c)
    (hadj : IntermediateField.adjoin A ({α} : Set E) = ⊤) :
    IsDefectlessIn A E := by
  have : FiniteDimensional A E := Module.finite_of_finrank_pos (hdeg ▸ hp.out.pos)
  let ι : E →ₐ[A] AlgebraicClosure A := IsAlgClosed.lift
  let ϑ : AlgebraicClosure A := ι α
  have hϑ : ϑ ^ p - ϑ = algebraMap A (AlgebraicClosure A) c := by
    rw [← map_pow, ← map_sub, hα, ι.commutes]
  have hmem : ϑ ∉ (⊥ : IntermediateField A (AlgebraicClosure A)) := fun hbot ↦ by
    obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp hbot
    have htop : (⊥ : IntermediateField A E) = ⊤ := top_le_iff.mp (hadj ▸
      adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr
        ⟨d, ι.injective (by change ι (algebraMap A E d) = ι α; rw [ι.commutes, hd])⟩))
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
          rw [ι.commutes]
          exact A⟮ϑ⟯.algebraMap_mem r }
    have hleP : adjoin A ({α} : Set E) ≤ P :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self A ϑ)
    have hx : x ∈ adjoin A ({α} : Set E) := by rw [hadj]; trivial
    exact hleP hx
  let eE : E ≃ₐ[A] A⟮ϑ⟯ := ι.equivFieldRange.trans (equivOfEq hrange)
  exact (isDefectlessIn_congr eE).mpr (isDefectlessIn_artinSchreier hni hinsep hϑ hmem)

/-- **Kuhlmann, §14.8 (Theorem 15.38, sufficiency)**: in characteristic `p > 0`, a henselian
valued field that is separable-algebraically maximal and inseparably defectless is defectless. -/
theorem isDefectless_of_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [hCharK : CharP K p]
    (hmax : IsSeparableAlgebraicallyMaximal K)
    (hinsep : IsInseparablyDefectless K) :
    IsDefectless K := by
  rw [isDefectless_iff_forall_normal]
  intro L _ _
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField L
  let K₀ : IntermediateField K L := ramificationField K (L := L)
  have hrp : ringExpChar 𝓀[K] = p := ringExpChar_residueField (K := K) (p := p)
  let eTop : extendScalars (le_top : K₀ ≤ ⊤) ≃ₐ[K] L :=
    (extendScalarsEquiv (le_top : K₀ ≤ ⊤)).trans IntermediateField.topEquiv
  have : FiniteDimensional K (extendScalars (le_top : K₀ ≤ ⊤)) :=
    eTop.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K₀ (extendScalars (le_top : K₀ ≤ ⊤)) :=
    FiniteDimensional.right K K₀ _
  obtain ⟨m, F, hle, hF0, hFlast, hstep⟩ := by
    have : Fact (ringExpChar 𝓀[K]).Prime := hrp.symm ▸ hp
    have : CharP K (ringExpChar 𝓀[K]) := hrp.symm ▸ hCharK
    exact exists_tower_artinSchreier_or_purelyInseparable K₀ ⊤ le_rfl (le_top : K₀ ≤ ⊤)
  have hF_def : ∀ (k : ℕ) (hk : k ≤ m),
      IsDefectlessIn K (IntermediateField.lift (F ⟨k, Nat.lt_succ_of_le hk⟩)) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      let N : IntermediateField K (AlgebraicClosure K) := IntermediateField.lift (F 0)
      have hNL : N ≤ L := IntermediateField.lift_le (F 0)
      have hfinN : FiniteDimensional K N :=
        FiniteDimensional.of_injective (IntermediateField.inclusion hNL).toLinearMap
          (IntermediateField.inclusion hNL).injective
      have hNKr : N ≤ absoluteRamificationField K := by
        change IntermediateField.lift (F 0) ≤ absoluteRamificationField K
        rw [hF0]
        dsimp only [K₀]
        rw [← absoluteRamificationField_inf_eq_lift L]
        exact inf_le_left
      exact ((isTame_iff_le_absoluteRamificationField N).mpr hNKr N le_rfl hfinN).2.2
    | succ k ih =>
      intro hk
      let i : Fin m := ⟨k, hk⟩
      let A₀ : IntermediateField K L := F i.castSucc
      let B₀ : IntermediateField K L := F i.succ
      let A : IntermediateField K (AlgebraicClosure K) := IntermediateField.lift A₀
      let B : IntermediateField K (AlgebraicClosure K) := IntermediateField.lift B₀
      have hAB : A ≤ B := fun x hx ↦
        (IntermediateField.mem_lift ⟨x, IntermediateField.lift_le A₀ hx⟩).mpr
          (hle i ((IntermediateField.mem_lift ⟨x, IntermediateField.lift_le A₀ hx⟩).mp hx))
      let E₀ : IntermediateField A₀ L := extendScalars (hle i)
      let E : IntermediateField A (AlgebraicClosure K) := extendScalars hAB
      let eA : A₀ ≃ₐ[K] A := liftAlgEquiv A₀
      let eE : E₀ ≃ₐ[K] E :=
        ((extendScalarsEquiv (hle i)).trans (liftAlgEquiv B₀)).trans
          (extendScalarsEquiv hAB).symm
      have heEA (a : A₀) : eE (algebraMap A₀ E₀ a) = algebraMap A E (eA a) := rfl
      have hAL : A ≤ L := IntermediateField.lift_le A₀
      have hBL : B ≤ L := IntermediateField.lift_le B₀
      have : FiniteDimensional K A :=
        FiniteDimensional.of_injective (IntermediateField.inclusion hAL).toLinearMap
          (IntermediateField.inclusion hAL).injective
      have : FiniteDimensional K B :=
        FiniteDimensional.of_injective (IntermediateField.inclusion hBL).toLinearMap
          (IntermediateField.inclusion hBL).injective
      have : FiniteDimensional K E :=
        (extendScalarsEquiv hAB).symm.toLinearEquiv.finiteDimensional
      have : FiniteDimensional K A₀ := eA.symm.toLinearEquiv.finiteDimensional
      have : FiniteDimensional K E₀ := eE.symm.toLinearEquiv.finiteDimensional
      have : FiniteDimensional A₀ E₀ := FiniteDimensional.right K A₀ E₀
      have : FiniteDimensional A E := FiniteDimensional.right K A E
      let := ValuativeRel.comap (algebraMap A (AlgebraicClosure K))
      have := valuativeExtension_of_intermediateField A
      have : IsHenselian A := .of_algebraic (K := K) (L := A)
      have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
      have hdefA : IsDefectlessIn K A := ih (Nat.le_of_succ_le hk)
      have hinsepA : IsInseparablyDefectless A :=
        hinsep.of_finiteDimensional_of_isHenselian (p := p) A
      have hniA : HasNoIndependentArtinSchreierDefect A p :=
        hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal hmax A hdefA
      obtain ⟨_, hdeg₀, htype⟩ := hstep i
      rw [hrp] at hdeg₀
      have hdeg : Module.finrank A E = p := by
        have h1 := Module.finrank_mul_finrank K A₀ E₀
        have h2 := Module.finrank_mul_finrank K A E
        rw [eA.toLinearEquiv.finrank_eq, eE.toLinearEquiv.finrank_eq, hdeg₀] at h1
        exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := A))
          (h2.trans h1.symm)
      have hdefAE : IsDefectlessIn A E := by
        rcases htype with ⟨α₀, ⟨c₀, hα₀⟩, hadj₀⟩ | hpi₀
        · rw [hrp] at hα₀
          let α : E := eE α₀
          let c : A := eA c₀
          have hα : α ^ p - α = algebraMap A E c := by
            rw [← map_pow, ← map_sub, hα₀, heEA]
          have hadj : adjoin A ({α} : Set E) = ⊤ := by
            rw [eq_top_iff]
            intro x _
            let P : IntermediateField A₀ E₀ :=
              { (adjoin A ({α} : Set E)).toSubfield.comap eE.toRingHom with
                algebraMap_mem' := fun r ↦ by
                  change eE (algebraMap A₀ E₀ r) ∈ adjoin A ({α} : Set E)
                  rw [heEA]
                  exact (adjoin A ({α} : Set E)).algebraMap_mem _ }
            have hleP : adjoin A₀ ({α₀} : Set E₀) ≤ P :=
              adjoin_simple_le_iff.mpr (mem_adjoin_simple_self A α)
            have hx₀ : eE.symm x ∈ adjoin A₀ ({α₀} : Set E₀) := by rw [hadj₀]; trivial
            have hxP : eE (eE.symm x) ∈ adjoin A ({α} : Set E) := hleP hx₀
            rwa [eE.apply_symm_apply] at hxP
          exact isDefectlessIn_of_artinSchreier_generator hniA hinsepA hdeg hα hadj
        · have : CharP A₀ p := charP_of_injective_algebraMap (algebraMap K A₀).injective p
          have : ExpChar A p := .prime hp.out
          have : ExpChar A₀ p := .prime hp.out
          have : IsPurelyInseparable A E := by
            rw [isPurelyInseparable_iff_pow_mem A p]
            intro x
            obtain ⟨n, a₀, ha₀⟩ := (isPurelyInseparable_iff_pow_mem A₀ p).mp hpi₀ (eE.symm x)
            refine ⟨n, eA a₀, ?_⟩
            rw [← heEA, ha₀, map_pow, eE.apply_symm_apply]
          exact hinsepA.isDefectlessIn
      have : Subsingleton (extensions K A) := IsHenselian.subsingleton_extensions
      have hdefKE : IsDefectlessIn K E :=
        IsDefectlessIn.trans K A E hdefA fun w ↦ by
          rw [Subsingleton.elim w ⟨_, valuativeExtension_of_intermediateField A⟩]
          exact hdefAE
      exact (isDefectlessIn_congr (extendScalarsEquiv hAB)).mp hdefKE
  have hlast_eq : IntermediateField.lift (F (Fin.last m)) = L := by
    rw [hFlast]
    exact le_antisymm (IntermediateField.lift_le _) fun x hx ↦
      (IntermediateField.mem_lift ⟨x, hx⟩).mpr mem_top
  exact hlast_eq ▸ hF_def m le_rfl

/-- **Kuhlmann, §14.8 (Theorem 15.38)**: in characteristic `p > 0`, a henselian valued field is
defectless if and only if it is separable-algebraically maximal and inseparably defectless. -/
theorem isDefectless_iff_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsDefectless K ↔ IsSeparableAlgebraicallyMaximal K ∧ IsInseparablyDefectless K :=
  ⟨fun hdef ↦
    haveI : IsDefectless K := hdef
    ⟨(isAlgebraicallyMaximal_of_isDefectless (K := K)).isSeparableAlgebraicallyMaximal,
      IsDefectless.isInseparablyDefectless⟩,
   fun ⟨hmax, hinsep⟩ ↦
    isDefectless_of_isSeparableAlgebraicallyMaximal_and_isInseparablyDefectless (p := p)
      hmax hinsep⟩

end ValuativeRel
