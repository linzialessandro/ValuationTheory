/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.Lemma14_26Packaged
public import FundamentalInequality.Tame.CoarseningMaximal
public import FundamentalInequality.Tame.CoarseningDefectless
public import FundamentalInequality.Tame.ArtinSchreierPersistence
public import FundamentalInequality.Tame.MaxMaximal

/-!
# Proposition 14.27

A finite defectless extension of a separable-algebraically maximal field
admits no independent Artin--Schreier defect extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-- A separable-algebraically maximal field is separable-algebraically closed
in every immediate extension (including transcendental ones), used in
**Kuhlmann, §14.6, Proposition 14.27**. -/
theorem mem_range_of_isSeparable_of_isImmediate
    {K0 M : Type u} [Field K0] [Field M] [Algebra K0 M]
    [ValuativeRel K0] [IsHenselian K0] [ValuativeRel M]
    [ValuativeExtension K0 M]
    (hmax : IsSeparableAlgebraicallyMaximal K0)
    (himm : IsImmediate K0 M)
    {y : M} (hsep : IsSeparable K0 y) :
    y ∈ Set.range (algebraMap K0 M) := by
  let E : IntermediateField K0 M := K0⟮y⟯
  have : FiniteDimensional K0 E :=
    IntermediateField.adjoin.finiteDimensional hsep.isIntegral
  let vE : ValuativeRel E := ValuativeRel.comap (algebraMap E M)
  letI := vE
  haveI : ValuativeExtension K0 E := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff (f := algebraMap E M),
      ← IsScalarTower.algebraMap_apply K0 E M,
      ← IsScalarTower.algebraMap_apply K0 E M]
    exact ValuativeExtension.vle_iff_vle (A := K0) (B := M) a b⟩
  haveI : ValuativeExtension E M := ⟨fun a b ↦
    (ValuativeRel.comap_vle_iff (f := algebraMap E M)).symm⟩
  have himmE : IsImmediate K0 E := by
    have happ :=
      (isImmediate_iff_forall_exists_valuation_sub_lt (K := K0) (L := M)).mp himm
    refine (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K0) (L := E)).mpr fun a ha ↦ ?_
    obtain ⟨c, hc⟩ := happ (algebraMap E M a)
      ((map_ne_zero (algebraMap E M)).mpr ha)
    refine ⟨c, ?_⟩
    have hmono := mapValueGroupWithZero_strictMono (A := E) (B := M)
    refine hmono.lt_iff_lt.mp ?_
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      map_sub, ← IsScalarTower.algebraMap_apply K0 E M]
    exact hc
  let φ : E →ₐ[K0] AlgebraicClosure K0 := IsAlgClosed.lift
  let F : IntermediateField K0 (AlgebraicClosure K0) :=
    { carrier := Set.range φ
      mul_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, map_mul φ a b⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add φ a b⟩
      algebraMap_mem' := fun r ↦ ⟨algebraMap K0 E r, φ.commutes r⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, map_inv₀ φ a⟩ }
  let yE : E := ⟨y, mem_adjoin_simple_self K0 y⟩
  have hsep_φy : IsSeparable K0 (φ yE) := by
    have hmin : Polynomial.aeval (φ yE) (minpoly K0 y) = 0 := by
      have h1 : Polynomial.aeval yE (minpoly K0 y) = 0 := by
        apply E.val.injective
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : E.val.toRingHom.comp (algebraMap K0 E) = algebraMap K0 M := by
          ext a
          rfl
        rw [hcomp, ← Polynomial.aeval_def]
        exact minpoly.aeval K0 y
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    exact hsep.of_dvd (minpoly.dvd K0 (φ yE) hmin)
  have hF_le_adjoin : F ≤ K0⟮φ yE⟯ := by
    let S : IntermediateField K0 M :=
      { carrier := {z : M | ∃ hz : z ∈ E, φ ⟨z, hz⟩ ∈ K0⟮φ yE⟯}
        mul_mem' := by
          rintro a b ⟨ha, hφa⟩ ⟨hb, hφb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          change φ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ K0⟮φ yE⟯
          rw [map_mul]
          exact mul_mem hφa hφb
        add_mem' := by
          rintro a b ⟨ha, hφa⟩ ⟨hb, hφb⟩
          refine ⟨add_mem ha hb, ?_⟩
          change φ (⟨a, ha⟩ + ⟨b, hb⟩) ∈ K0⟮φ yE⟯
          rw [map_add]
          exact add_mem hφa hφb
        algebraMap_mem' := fun r ↦ by
          refine ⟨IntermediateField.algebraMap_mem E r, ?_⟩
          change φ (algebraMap K0 E r) ∈ K0⟮φ yE⟯
          rw [φ.commutes r]
          exact IntermediateField.algebraMap_mem _ r
        inv_mem' := by
          rintro a ⟨ha, hφa⟩
          refine ⟨inv_mem ha, ?_⟩
          change φ (⟨a, ha⟩⁻¹) ∈ K0⟮φ yE⟯
          rw [map_inv₀]
          exact inv_mem hφa }
    have hES : E ≤ S :=
      adjoin_simple_le_iff.mpr
        ⟨mem_adjoin_simple_self K0 y, mem_adjoin_simple_self K0 (φ yE)⟩
    rintro _ ⟨a, rfl⟩
    obtain ⟨_, ha⟩ := hES a.2
    exact ha
  have hF_sep : F ≤ separableClosure K0 (AlgebraicClosure K0) :=
    hF_le_adjoin.trans
      (adjoin_simple_le_iff.mpr (mem_separableClosure_iff.mpr hsep_φy))
  have himmF : IsImmediateIntermediate (K := K0) F := by
    letI := absoluteValuativeRel K0
    haveI := absoluteValuativeExtension K0
    let wφ : ValuativeRel E := ValuativeRel.comap φ.toRingHom
    have hwφ_ext :
        @ValuativeExtension K0 E _ _ (inferInstance : ValuativeRel K0) wφ _ := by
      letI := wφ
      refine ⟨fun a b ↦ ?_⟩
      rw [ValuativeRel.comap_vle_iff (f := φ.toRingHom)]
      change φ (algebraMap K0 E a) ≤ᵥ φ (algebraMap K0 E b) ↔ a ≤ᵥ b
      rw [φ.commutes a, φ.commutes b]
      exact ValuativeExtension.vle_iff_vle
        (A := K0) (B := AlgebraicClosure K0) a b
    have : Subsingleton (extensions K0 E) := IsHenselian.subsingleton_extensions
    have hvE_mem : vE ∈ extensions K0 E := by
      change letI := vE; ValuativeExtension K0 E
      infer_instance
    have hwφ_eq : wφ = vE :=
      congrArg Subtype.val
        (Subsingleton.elim
          (⟨wφ, hwφ_ext⟩ : {w // w ∈ extensions K0 E})
          ⟨vE, hvE_mem⟩)
    have hφ_vle : ∀ a b : E, φ a ≤ᵥ φ b ↔ @ValuativeRel.vle E _ vE a b := by
      intro a b
      rw [← hwφ_eq]
      letI := wφ
      exact (ValuativeRel.comap_vle_iff (f := φ.toRingHom)).symm
    letI := ValuativeRel.comap (algebraMap F (AlgebraicClosure K0))
    haveI := valuativeExtension_of_intermediateField F
    refine (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K0) (L := F)).mpr fun z hz ↦ ?_
    obtain ⟨a, ha⟩ := z.2
    have ha0 : a ≠ 0 := by
      intro h0
      apply hz
      apply Subtype.ext
      rw [← ha, h0, map_zero]
      rfl
    letI := vE
    have happE :=
      (isImmediate_iff_forall_exists_valuation_sub_lt
        (K := K0) (L := E)).mp himmE
    obtain ⟨c, hc⟩ := happE a ha0
    refine ⟨c, lt_of_not_ge fun hge ↦ not_le_of_gt hc ?_⟩
    have hvleF : z ≤ᵥ z - algebraMap K0 F c := (valuation F).vle_iff_le.mpr hge
    have hvleA :
        (z : AlgebraicClosure K0) ≤ᵥ
          ((z - algebraMap K0 F c : F) : AlgebraicClosure K0) :=
      (ValuativeRel.comap_vle_iff
        (f := algebraMap F (AlgebraicClosure K0))).mp hvleF
    have hsubA :
        ((z - algebraMap K0 F c : F) : AlgebraicClosure K0) =
          φ (a - algebraMap K0 E c) := by
      change (z : AlgebraicClosure K0) - algebraMap K0 (AlgebraicClosure K0) c = _
      rw [← ha, map_sub, φ.commutes c]
    rw [← ha, hsubA] at hvleA
    exact (@valuation E _ vE).vle_iff_le.mp
      ((hφ_vle a (a - algebraMap K0 E c)).mp hvleA)
  have hFbot : F = ⊥ := hmax F hF_sep himmF
  have hφy_F : φ yE ∈ F := ⟨yE, rfl⟩
  have hφy_bot : φ yE ∈ (⊥ : IntermediateField K0 (AlgebraicClosure K0)) :=
    hFbot ▸ hφy_F
  obtain ⟨c, hc⟩ := mem_bot.mp hφy_bot
  refine ⟨c, ?_⟩
  have heq : algebraMap K0 E c = yE :=
    φ.injective (by
      change φ.toRingHom (algebraMap K0 E c) = φ.toRingHom yE
      rw [show φ.toRingHom (algebraMap K0 E c) = φ (algebraMap K0 E c) from rfl,
        φ.commutes c]
      exact hc)
  exact congrArg Subtype.val heq

private lemma exists_witness_of_val_eq {K : Type u} [Field K]
    {w₁ w₂ : ValuativeRel K} (heq : w₁ = w₂)
    (h : ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (wM : ValuativeRel M),
      letI := w₁; letI := wM; ∃ (_ : ValuativeExtension K M) (_ : IsHenselian M),
        ValuativeExtension.IsImmediate K M ∧ IsAlgebraicallyMaximal M ∧
        ∀ x : M, IsSeparable K x → x ∈ Set.range (algebraMap K M)) :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (wM : ValuativeRel M),
      letI := w₂; letI := wM; ∃ (_ : ValuativeExtension K M) (_ : IsHenselian M),
        ValuativeExtension.IsImmediate K M ∧ IsAlgebraicallyMaximal M ∧
        ∀ x : M, IsSeparable K x → x ∈ Set.range (algebraMap K M) :=
  heq ▸ h

/-- **Kuhlmann, §14.6, Proposition 14.27**: a finite defectless extension of a
separable-algebraically maximal valued field of characteristic `p > 0` admits
no independent Artin--Schreier defect extension. -/
theorem hasNoIndependentArtinSchreierDefect_of_isSeparableAlgebraicallyMaximal
    {K0 : Type u} [Field K0] [v0 : ValuativeRel K0] [hv0 : IsHenselian K0]
    {p : ℕ} [hp : Fact p.Prime] [CharP K0 p]
    (hmax0 : IsSeparableAlgebraicallyMaximal K0)
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K) :
    letI := absoluteValuativeRel K0
    letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
    haveI : ValuativeExtension K0 (AlgebraicClosure K0) :=
      absoluteValuativeExtension K0
    haveI : ValuativeExtension K0 K := valuativeExtension_of_intermediateField K
    haveI : IsHenselian K := IsHenselian.of_algebraic (K := K0) (L := K)
    haveI : CharP K p :=
      charP_of_injective_algebraMap (algebraMap K0 K).injective p
    HasNoIndependentArtinSchreierDefect K p := by
  let vA := absoluteValuativeRel K0
  let vK : ValuativeRel K :=
    @ValuativeRel.comap K (AlgebraicClosure K0) _ _ vA
      (algebraMap K (AlgebraicClosure K0))
  have hVA : @ValuativeExtension K0 (AlgebraicClosure K0) _ _ v0 vA _ :=
    absoluteValuativeExtension K0
  have hVK : @ValuativeExtension K0 K _ _ v0 vK _ := by
    letI := vA; haveI := hVA; letI := vK
    exact valuativeExtension_of_intermediateField K
  have hvK : @IsHenselian K _ vK := by
    letI := vK; haveI := hVK
    exact IsHenselian.of_algebraic (K := K0) (L := K)
  have hcharK : CharP K p :=
    charP_of_injective_algebraMap (algebraMap K0 K).injective p
  letI := vK
  haveI := hvK
  haveI := hcharK
  refine hasNoIndependentArtinSchreierDefect_of_forall_coarsening
    fun w hcw _hwK ↦ ?_
  let w0 : ValuativeRel K0 :=
    @ValuativeRel.comap K0 K _ _ w (algebraMap K0 K)
  have hcw0 : IsCoarsening v0 w0 := by
    intro x y hxy
    have h1 : vK.vle (algebraMap K0 K x) (algebraMap K0 K y) := by
      letI := v0; letI := vK; haveI := hVK
      exact (ValuativeExtension.vle_iff_vle (A := K0) (B := K) x y).mpr hxy
    change (@ValuativeRel.comap K0 K _ _ w (algebraMap K0 K)).vle x y
    rw [@ValuativeRel.comap_vle_iff K0 K _ _ w]
    exact hcw _ _ h1
  have hw0 : @IsHenselian K0 _ w0 :=
    isHenselian_of_isCoarsening (v := v0) hcw0
  let wA : ValuativeRel (AlgebraicClosure K0) :=
    @absoluteValuativeRel K0 _ w0 hw0
  let wK_abs : ValuativeRel K :=
    @ValuativeRel.comap K (AlgebraicClosure K0) _ _ wA
      (algebraMap K (AlgebraicClosure K0))
  have hwK_eq : wK_abs = w := by
    have hW1 : @ValuativeExtension K0 K _ _ w0 wK_abs _ := by
      letI := w0; haveI := hw0; letI := wA
      haveI := absoluteValuativeExtension K0
      letI := wK_abs
      exact valuativeExtension_of_intermediateField K
    have hW2 : @ValuativeExtension K0 K _ _ w0 w _ := by
      letI := w0; letI := w
      refine ⟨fun a b ↦ ?_⟩
      symm
      change (@ValuativeRel.comap K0 K _ _ w (algebraMap K0 K)).vle a b ↔ _
      rw [@ValuativeRel.comap_vle_iff K0 K _ _ w]
    have hsub : @Subsingleton (@extensions K0 K _ _ _ w0) := by
      letI := w0; haveI := hw0
      exact IsHenselian.subsingleton_extensions
    exact congrArg Subtype.val
      (@Subsingleton.elim _ hsub ⟨wK_abs, hW1⟩ ⟨w, hW2⟩)
  have hmax_w0 : @IsSeparableAlgebraicallyMaximal K0 _ w0 hw0 :=
    IsSeparableAlgebraicallyMaximal.of_coarsening
      (v := v0) (hv := hv0) hmax0 hcw0 hw0
  have hdef_w0 :
      (letI := w0; letI := hw0
       letI := absoluteValuativeRel K0
       letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
       IsDefectlessIn K0 K) :=
    isDefectlessIn_of_coarsening (v := v0) (hv := hv0) hcw0 hw0 K hdef
  obtain ⟨M, hFieldM, hAlgM, wM, hExtM, himmM, hMaxM⟩ :=
    @exists_maximal_immediate_extension K0 _ w0
  refine exists_witness_of_val_eq hwK_eq ?_
  letI := w0
  haveI := hw0
  letI := hFieldM
  letI := hAlgM
  letI := wM
  haveI := hExtM
  haveI : IsHenselian M := hMaxM.isHenselian
  have hclosedM :
      ∀ y : M, IsSeparable K0 y → y ∈ Set.range (algebraMap K0 M) :=
    fun y hy ↦ mem_range_of_isSeparable_of_isImmediate hmax_w0 himmM hy
  obtain ⟨hC_max, hC_imm, hC_sep⟩ :=
    lemma14_26 (K0 := K0) M hMaxM himmM hclosedM K hdef_w0
  let C := compositumInAlgClosure (K0 := K0) M K
  letI := absoluteValuativeRel M
  let wC : ValuativeRel C :=
    ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
  letI := wC
  letI := compositumAlgebra (K0 := K0) M K
  have hKC :
      @ValuativeExtension K C _ _ wK_abs wC
        (compositumAlgebra (K0 := K0) M K) :=
    ⟨fun x y ↦ toCompositum_vle_iff (K0 := K0) M K x y⟩
  have hC_hens : @IsHenselian C _ wC := hC_max.isHenselian
  exact ⟨C, inferInstance, compositumAlgebra (K0 := K0) M K, wC,
    hKC, hC_hens, hC_imm, hC_max.isAlgebraicallyMaximal,
    fun x hx ↦ hC_sep x hx⟩

end ValuativeRel
