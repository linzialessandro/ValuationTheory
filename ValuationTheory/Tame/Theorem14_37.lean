/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CompletionExtension
public import ValuationTheory.Tame.SeparablyTame
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Separably defectless fields and the completion (Kuhlmann, §14.10, Theorem 14.37)

Formalization of the forward direction of Kuhlmann's *Valuation Theory*, §14.10, Theorem 14.37:
if `(K, v)` is a henselian valued field whose completion `Completion K` is defectless, then
`(K, v)` is separably defectless.

## Main results

* `ValuativeRel.isSeparablyDefectless_of_isDefectless_completion` : for a henselian valued field
  `(K, v)`, if `Completion K` is defectless then `K` is separably defectless (characteristic
  `p > 0` is not needed for this direction).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.10, Theorem 14.37.
-/

@[expose] public section

open ValuativeExtension
open scoped IntermediateField Polynomial ValuativeRel

universe u

namespace ValuativeRel

private theorem valuation_sum_le_of_forall {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (g : ι → F) {M : ValueGroupWithZero F}
    (hg : ∀ i ∈ s, valuation F (g i) ≤ M) : valuation F (∑ i ∈ s, g i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add_le_max' (valuation F) _ _).trans (max_le
      (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private theorem valuation_sum_lt_of_forall {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (g : ι → F) {M : ValueGroupWithZero F} (hM : 0 < M)
    (hg : ∀ i ∈ s, valuation F (g i) < M) : valuation F (∑ i ∈ s, g i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add_le_max' (valuation F) _ _).trans_lt (max_lt
      (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private theorem exists_mapValueGroupWithZero_le_of_ne_zero {F : Type u} [Field F]
    [ValuativeRel F] [ValuativeRel (AlgebraicClosure F)]
    [ValuativeExtension F (AlgebraicClosure F)]
    {δ : ValueGroupWithZero (AlgebraicClosure F)} (hδ : δ ≠ 0) :
    ∃ γ : (ValueGroupWithZero F)ˣ,
      mapValueGroupWithZero F (AlgebraicClosure F) (γ : ValueGroupWithZero F) ≤ δ := by
  obtain ⟨z, rfl⟩ := valuation_surjective (K := AlgebraicClosure F) δ
  have hz : z ≠ 0 := fun h0 ↦ hδ (by simp [h0])
  by_cases h1 : 1 ≤ valuation (AlgebraicClosure F) z
  · exact ⟨1, by simpa using h1⟩
  · push_neg at h1
    have hint : IsIntegral F z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let p : F[X] := minpoly F z
    have hp_monic : p.Monic := minpoly.monic hint
    have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
    have hc0_ne : p.coeff 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
      rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with hX | hqU
      · exact Nat.one_ne_zero (by simpa using Polynomial.natDegree_eq_zero_of_isUnit hX)
      · obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hqU
        have hlc : c = 1 := by
          simpa [hq, ← hc, Polynomial.leadingCoeff_mul] using hp_monic.leadingCoeff
        exact hz (by simpa [p, hq, ← hc, hlc] using minpoly.aeval F z)
    let s : Finset ℕ := Finset.Icc 1 p.natDegree
    have hs_ne : s.Nonempty := ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hp_pos, le_rfl⟩⟩
    let M₀ : ValueGroupWithZero F := s.sup' hs_ne fun i ↦ valuation F (p.coeff i)
    have hM_pos : 0 < M₀ := zero_lt_one.trans_le (by
      have hle := Finset.le_sup' (f := fun i ↦ valuation F (p.coeff i))
        (Finset.mem_Icc.mpr ⟨hp_pos, le_rfl⟩)
      rwa [Polynomial.coeff_natDegree, hp_monic.leadingCoeff, map_one] at hle)
    let γ : (ValueGroupWithZero F)ˣ := Units.mk0 (valuation F (p.coeff 0) / M₀)
      (div_ne_zero ((Valuation.ne_zero_iff _).mpr hc0_ne) hM_pos.ne')
    refine ⟨γ, ?_⟩
    have hmapM_pos : 0 < mapValueGroupWithZero F (AlgebraicClosure F) M₀ := by
      simpa [map_zero] using
        mapValueGroupWithZero_strictMono (A := F) (B := AlgebraicClosure F) hM_pos
    have hsum0 : algebraMap F (AlgebraicClosure F) (p.coeff 0) =
        - ∑ i ∈ Finset.range p.natDegree,
          algebraMap F (AlgebraicClosure F) (p.coeff (i + 1)) * z ^ (i + 1) := by
      have haev : Polynomial.aeval z p = 0 := minpoly.aeval F z
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective
          (algebraMap F (AlgebraicClosure F)).injective,
        Finset.sum_range_succ', Polynomial.coeff_map, pow_zero, mul_one] at haev
      simp_rw [Polynomial.coeff_map] at haev
      exact eq_neg_of_add_eq_zero_right haev
    have hmul_le : mapValueGroupWithZero F (AlgebraicClosure F) (γ : ValueGroupWithZero F) *
        mapValueGroupWithZero F (AlgebraicClosure F) M₀ ≤
        valuation (AlgebraicClosure F) z * mapValueGroupWithZero F (AlgebraicClosure F) M₀ := by
      rw [← map_mul, show (γ : ValueGroupWithZero F) * M₀ = valuation F (p.coeff 0) from
        div_mul_cancel₀ _ hM_pos.ne', mapValueGroupWithZero_valuation, hsum0, Valuation.map_neg]
      refine valuation_sum_le_of_forall _ _ fun i hi ↦ ?_
      rw [map_mul, map_pow, pow_succ, ← mapValueGroupWithZero_valuation, mul_comm]
      have hz0 : 0 ≤ valuation (AlgebraicClosure F) z := zero_le
      have hpow : valuation (AlgebraicClosure F) z ^ i * valuation (AlgebraicClosure F) z ≤
          valuation (AlgebraicClosure F) z := by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le h1.le) hz0
      exact mul_le_mul' hpow
        ((mapValueGroupWithZero_strictMono (A := F) (B := AlgebraicClosure F)).monotone
          (Finset.le_sup' (f := fun j ↦ valuation F (p.coeff j))
            (show i + 1 ∈ s from
              Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)))
    have hinv : 0 ≤ (mapValueGroupWithZero F (AlgebraicClosure F) M₀)⁻¹ := zero_le
    simpa [mul_assoc, mul_inv_cancel₀ hmapM_pos.ne'] using
      mul_le_mul_of_nonneg_right hmul_le hinv

/-- **Kuhlmann, §14.10, Theorem 14.37** (forward direction): if `(K, v)` is a henselian valued
field whose completion `Completion K` is defectless, then `(K, v)` is separably defectless. -/
theorem isSeparablyDefectless_of_isDefectless_completion
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    (h : IsDefectless (Completion K)) : IsSeparablyDefectless K := by
  refine ⟨fun L _ hLsep ↦ ?_⟩
  haveI : Algebra.IsSeparable K L := ⟨fun x ↦ by
    have hx : IsSeparable K (x : AlgebraicClosure K) :=
      mem_separableClosure_iff.mp (hLsep x.2)
    rw [IsSeparable, ← minpoly.algHom_eq L.val Subtype.val_injective x]
    exact hx⟩
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element K L
  have hα_sep : IsSeparable K α := by
    have hx : IsSeparable K (α : AlgebraicClosure K) :=
      mem_separableClosure_iff.mp (hLsep α.2)
    rw [IsSeparable, ← minpoly.algHom_eq L.val Subtype.val_injective α]
    exact hx
  let E := AlgebraicClosure (Completion K)
  let pC : (Completion K)[X] := (minpoly K α).map (algebraMap K (Completion K))
  have hpC_deg_pos : 0 < pC.natDegree := by
    rw [natDegree_map_completion]
    exact minpoly.natDegree_pos hα_sep.isIntegral
  have hpE_deg : (pC.map (algebraMap (Completion K) E)).degree ≠ 0 := by
    have hpos : 0 < (pC.map (algebraMap (Completion K) E)).degree := by
      rw [← Polynomial.natDegree_pos_iff_degree_pos,
        Polynomial.natDegree_map_eq_of_injective (algebraMap (Completion K) E).injective]
      exact hpC_deg_pos
    exact hpos.ne'
  obtain ⟨β, hβ_root⟩ :=
    IsAlgClosed.exists_root (pC.map (algebraMap (Completion K) E)) hpE_deg
  have hβ_aeval : Polynomial.aeval β pC = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hβ_root
  let M : IntermediateField (Completion K) E := (Completion K)⟮β⟯
  have hβ_int : IsIntegral (Completion K) β :=
    (Algebra.IsAlgebraic.isAlgebraic (R := Completion K) β).isIntegral
  haveI : FiniteDimensional (Completion K) M :=
    IntermediateField.adjoin.finiteDimensional hβ_int
  let eL : K⟮α⟯ ≃ₐ[K] L :=
    (IntermediateField.equivOfEq hα_top).trans IntermediateField.topEquiv
  have hfin_eq : Module.finrank (Completion K) M = Module.finrank K L := by
    rw [finrank_adjoin_completion_of_aeval_eq_zero hα_sep hβ_aeval]
    exact eL.toLinearEquiv.finrank_eq
  let βM : M := ⟨β, IntermediateField.mem_adjoin_simple_self (Completion K) β⟩
  have hβM_aeval : Polynomial.aeval βM (minpoly K α) = 0 := by
    rw [← Polynomial.aeval_map_algebraMap (Completion K) βM (minpoly K α)]
    apply Subtype.val_injective
    change M.val (Polynomial.aeval βM pC) = M.val 0
    rw [← Polynomial.aeval_algHom_apply M.val βM pC, map_zero]
    exact hβ_aeval
  let pbL : PowerBasis K K⟮α⟯ := IntermediateField.adjoin.powerBasis hα_sep.isIntegral
  have hpbL_min : minpoly K pbL.gen = minpoly K α := by
    have hval : K⟮α⟯.val pbL.gen = α := by
      rw [IntermediateField.adjoin.powerBasis_gen hα_sep.isIntegral]
      rfl
    exact (minpoly.algHom_eq K⟮α⟯.val Subtype.val_injective pbL.gen).symm.trans
      (congrArg (minpoly K) hval)
  let ι : L →ₐ[K] M := (pbL.lift βM (hpbL_min.symm ▸ hβM_aeval)).comp eL.symm.toAlgHom
  have hια : ι α = βM := by
    have heL : eL.symm α = pbL.gen := eL.injective (by
      rw [eL.apply_symm_apply]
      change K⟮α⟯.val pbL.gen = α
      rw [IntermediateField.adjoin.powerBasis_gen hα_sep.isIntegral]
      rfl)
    change (pbL.lift βM (hpbL_min.symm ▸ hβM_aeval)) (eL.symm α) = βM
    rw [heL, PowerBasis.lift_gen]
  haveI : IsHenselian (Completion K) := isHenselian_completion
  letI : ValuativeRel E := absoluteValuativeRel (Completion K)
  haveI : ValuativeExtension (Completion K) E := absoluteValuativeExtension (Completion K)
  letI : ValuativeRel M := ValuativeRel.comap (algebraMap M E)
  haveI : ValuativeExtension M E :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (f := algebraMap M E)).symm⟩
  haveI : ValuativeExtension (Completion K) M :=
    ValuativeExtension.valuativeExtension_of_intermediateField M
  haveI : ValuativeExtension K M :=
    ValuativeExtension.comp (K := K) (F := Completion K) (L := M)
  letI : Algebra L M := ι.toRingHom.toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  letI : ValuativeRel L := ValuativeRel.comap (algebraMap L M)
  haveI : ValuativeExtension L M :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (f := algebraMap L M)).symm⟩
  haveI : ValuativeExtension K L := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff (f := algebraMap L M),
      ← IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply K L M]
    exact ValuativeExtension.vle_iff_vle (A := K) (B := M) a b⟩
  have hLM_imm : ValuativeExtension.IsImmediate L M := by
    rw [isImmediate_iff_forall_exists_valuation_sub_lt (K := L) (L := M)]
    intro z hz
    let pbM : PowerBasis (Completion K) M := IntermediateField.adjoin.powerBasis hβ_int
    let c : Fin pbM.dim → Completion K := fun i ↦ pbM.basis.repr z i
    have hz_eq : z = ∑ i : Fin pbM.dim, algebraMap (Completion K) M (c i) * βM ^ (i : ℕ) := by
      refine (pbM.basis.sum_repr z).symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Algebra.smul_def, pbM.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen hβ_int]
      rfl
    have hvz_pos : 0 < valuation M z := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
    have happrox : ∀ i : Fin pbM.dim, ∃ a : K,
        valuation M ((algebraMap (Completion K) M (c i) - algebraMap K M a) * βM ^ (i : ℕ)) <
          valuation M z := fun i ↦ by
      by_cases hβi : βM ^ (i : ℕ) = 0
      · exact ⟨0, by simpa [hβi] using hvz_pos⟩
      · have hvβ_ne : valuation M (βM ^ (i : ℕ)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hβi
        let δ : ValueGroupWithZero M := valuation M z / valuation M (βM ^ (i : ℕ))
        have hδ_ne : δ ≠ 0 := div_ne_zero hvz_pos.ne' hvβ_ne
        have hδE_ne : mapValueGroupWithZero M E δ ≠ 0 := fun h0 ↦
          hδ_ne ((mapValueGroupWithZero_strictMono (A := M) (B := E)).injective
            (h0.trans (map_zero _).symm))
        obtain ⟨η, hηE⟩ := exists_mapValueGroupWithZero_le_of_ne_zero
          (F := Completion K) hδE_ne
        have hη : mapValueGroupWithZero (Completion K) M
            (η : ValueGroupWithZero (Completion K)) ≤ δ := by
          refine (mapValueGroupWithZero_strictMono (A := M) (B := E)).le_iff_le.mp ?_
          have hcomp : mapValueGroupWithZero M E
              (mapValueGroupWithZero (Completion K) M (η : ValueGroupWithZero (Completion K))) =
              mapValueGroupWithZero (Completion K) E (η : ValueGroupWithZero (Completion K)) :=
            congrArg (fun f : _ →*₀ _ ↦ f (η : ValueGroupWithZero (Completion K)))
              (mapValueGroupWithZero_comp (K := Completion K) (F := M) (L := E))
          rw [hcomp]
          exact hηE
        obtain ⟨γ₀, hγ₀⟩ :=
          mapValueGroupWithZero_completion_surjective K (η : ValueGroupWithZero (Completion K))
        let γ : (ValueGroupWithZero K)ˣ :=
          Units.mk0 γ₀ fun h0 ↦ η.ne_zero (by rw [← hγ₀, h0, map_zero])
        obtain ⟨a, ha⟩ := exists_coe_sub_lt (c i) γ
        refine ⟨a, ?_⟩
        rw [map_mul]
        have hlt1 : valuation M (algebraMap (Completion K) M (c i) - algebraMap K M a) < δ := by
          have hsub : algebraMap (Completion K) M (c i) - algebraMap K M a =
              algebraMap (Completion K) M (c i - (a : Completion K)) := by
            rw [map_sub, IsScalarTower.algebraMap_apply K (Completion K) M]
            simp [UniformSpace.Completion.algebraMap_def]
          rw [hsub, ← mapValueGroupWithZero_valuation]
          have hlt2 := (mapValueGroupWithZero_strictMono (A := Completion K) (B := M)) ha
          have hcomp : mapValueGroupWithZero (Completion K) M
              (mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K)) =
              mapValueGroupWithZero (Completion K) M (η : ValueGroupWithZero (Completion K)) := by
            dsimp [γ]
            rw [hγ₀]
          exact hlt2.trans_le (hcomp.le.trans hη)
        have hle : valuation M (algebraMap (Completion K) M (c i) - algebraMap K M a) *
            valuation M (βM ^ (i : ℕ)) ≤ δ * valuation M (βM ^ (i : ℕ)) :=
          mul_le_mul_of_nonneg_right hlt1.le zero_le
        have hne : valuation M (algebraMap (Completion K) M (c i) - algebraMap K M a) *
            valuation M (βM ^ (i : ℕ)) ≠ δ * valuation M (βM ^ (i : ℕ)) := fun heq ↦
          hlt1.ne (mul_right_cancel₀ hvβ_ne heq)
        have hcancel : δ * valuation M (βM ^ (i : ℕ)) = valuation M z :=
          div_mul_cancel₀ _ hvβ_ne
        exact hcancel ▸ lt_of_le_of_ne hle hne
    choose a ha using happrox
    refine ⟨∑ i : Fin pbM.dim, algebraMap K L (a i) * α ^ (i : ℕ), ?_⟩
    have hw_map : algebraMap L M (∑ i : Fin pbM.dim, algebraMap K L (a i) * α ^ (i : ℕ)) =
        ∑ i : Fin pbM.dim, algebraMap K M (a i) * βM ^ (i : ℕ) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply K L M]
      change algebraMap K M (a i) * (ι α) ^ (i : ℕ) = _
      rw [hια]
    rw [hw_map, hz_eq, ← Finset.sum_sub_distrib]
    refine valuation_sum_lt_of_forall _ _ (hz_eq ▸ hvz_pos) fun i _ ↦ ?_
    rw [← sub_mul, ← hz_eq]
    exact ha i
  have he : ValuativeExtension.ramificationIdx (Completion K) M =
      ValuativeExtension.ramificationIdx K L :=
    ramificationIdx_completion_eq_of_isImmediate (K := K) (M := M) (L := L) hLM_imm
  have hf : ValuativeExtension.inertiaDeg (Completion K) M =
      ValuativeExtension.inertiaDeg K L :=
    inertiaDeg_completion_eq_of_isImmediate (K := K) (M := M) (L := L) hLM_imm
  haveI : IsDefectless (Completion K) := h
  have hdefM : IsDefectlessIn (Completion K) M :=
    IsDefectless.isDefectlessIn (K := Completion K) M
  haveI : Subsingleton (extensions (Completion K) M) :=
    IsHenselian.subsingleton_extensions (K := Completion K) (L := M)
  haveI : Subsingleton (extensions K L) :=
    IsHenselian.subsingleton_extensions (K := K) (L := L)
  have hmulM : ValuativeExtension.ramificationIdx (Completion K) M *
      ValuativeExtension.inertiaDeg (Completion K) M = Module.finrank (Completion K) M :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
      (Completion K) M).mp hdefM
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L,
    ← he, ← hf, ← hfin_eq]
  exact hmulM

end ValuativeRel
