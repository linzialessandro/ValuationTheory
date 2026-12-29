/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module
public import ValuationTheory.Tame.Theorem14_36
public import ValuationTheory.Tame.Theorem14_37
public import ValuationTheory.Tame.KrasnerSplitting
/-!
# Separably defectless fields and the completion (Kuhlmann, §14.10, Theorem 14.37)

Formalization of the reverse direction and full equivalence of Kuhlmann's *Valuation Theory*,
§14.10, Theorem 14.37: for a henselian valued field `(K, v)` of characteristic `p > 0`, `K` is
separably defectless if and only if its completion `Completion K` is defectless.

## Main results

* `ValuativeRel.isSeparablyDefectless_completion_of_isSeparablyDefectless` : if `(K, v)` is
  henselian and separably defectless, then `Completion K` is separably defectless (characteristic
  `p > 0` is not needed).
* `ValuativeRel.isDefectless_completion_of_isSeparablyDefectless` : if `(K, v)` is henselian of
  characteristic `p > 0` and separably defectless, then `Completion K` is defectless.
* `ValuativeRel.isSeparablyDefectless_iff_isDefectless_completion` : **Kuhlmann, §14.10,
  Theorem 14.37** (`IsSeparablyDefectless K ↔ IsDefectless (Completion K)`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.10, Theorem 14.37.
-/

@[expose] public section

open Polynomial ValuativeExtension
open scoped IntermediateField Polynomial ValuativeRel

universe u

namespace ValuativeRel

private theorem valuation_sum_lt {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (f : ι → F) {M : ValueGroupWithZero F} (hM : 0 < M)
    (hf : ∀ i ∈ s, valuation F (f i) < M) : valuation F (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Valuation.map_add_le_max' (valuation F) _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private theorem exists_mapValueGroupWithZero_le_of_pos {F : Type u} [Field F] [ValuativeRel F]
    [ValuativeRel (AlgebraicClosure F)] [ValuativeExtension F (AlgebraicClosure F)]
    {δ : ValueGroupWithZero (AlgebraicClosure F)} (hδ : 0 < δ) :
    ∃ γ : (ValueGroupWithZero F)ˣ,
      mapValueGroupWithZero F (AlgebraicClosure F) (γ : ValueGroupWithZero F) ≤ δ := by
  obtain ⟨z, rfl⟩ := valuation_surjective (K := AlgebraicClosure F) δ
  let q : F[X] := minpoly F z⁻¹
  have hq_monic : q.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic z⁻¹).isIntegral
  let M : ValueGroupWithZero F :=
    (Finset.range (q.natDegree + 1)).sup fun i ↦ valuation F (q.coeff i)
  have hM1 : 1 ≤ M := by
    simpa [coeff_natDegree, hq_monic.leadingCoeff] using Finset.le_sup
      (f := fun i ↦ valuation F (q.coeff i))
      (Finset.mem_range.mpr (Nat.lt_succ_self q.natDegree))
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hmapM_pos : 0 < mapValueGroupWithZero F (AlgebraicClosure F) M := by
    simpa [map_zero] using
      mapValueGroupWithZero_strictMono (A := F) (B := AlgebraicClosure F) hM_pos
  have hqM : ∀ i < q.natDegree,
      valuation (AlgebraicClosure F) (algebraMap F (AlgebraicClosure F) (q.coeff i)) ≤
        mapValueGroupWithZero F (AlgebraicClosure F) M := fun i hi ↦ by
    rw [← mapValueGroupWithZero_valuation]
    exact (mapValueGroupWithZero_strictMono (A := F) (B := AlgebraicClosure F)).monotone
      (Finset.le_sup (f := fun j ↦ valuation F (q.coeff j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)))
  have hinv_le : (valuation (AlgebraicClosure F) z)⁻¹ ≤
      mapValueGroupWithZero F (AlgebraicClosure F) M := by
    rw [← map_inv₀]
    exact valuation_le_of_aeval_eq_zero hq_monic
      (by simpa [map_one] using
        (mapValueGroupWithZero_strictMono (A := F) (B := AlgebraicClosure F)).monotone hM1)
      hqM (minpoly.aeval F z⁻¹)
  refine ⟨Units.mk0 M⁻¹ (inv_ne_zero hM_pos.ne'), ?_⟩
  change mapValueGroupWithZero F (AlgebraicClosure F) M⁻¹ ≤ valuation (AlgebraicClosure F) z
  rw [map_inv₀]
  have hmul := mul_le_mul' hinv_le (le_refl
    (valuation (AlgebraicClosure F) z * (mapValueGroupWithZero F (AlgebraicClosure F) M)⁻¹))
  rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul,
    mul_left_comm, mul_inv_cancel₀ hmapM_pos.ne', mul_one] at hmul

private def extendScalarsAlgEquiv {F : Type u} {E : Type*} [Field F] [Field E] [Algebra F E]
    {A B : IntermediateField F E} (hAB : A ≤ B) :
    IntermediateField.extendScalars hAB ≃ₐ[F] B where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem finiteDimensional_adjoin_roots {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p : F[X]} (hp : p.Monic) :
    FiniteDimensional F (IntermediateField.adjoin F {α : E | aeval α p = 0}) := by
  classical
  have hset : {α : E | aeval α p = 0} =
      ((p.map (algebraMap F E)).roots.toFinset : Set E) := by
    ext α
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
      mem_roots (map_ne_zero hp.ne_zero), IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
  rw [hset]
  refine IntermediateField.finiteDimensional_adjoin fun α hα ↦ ?_
  rw [← hset] at hα
  exact ⟨p, hp, (aeval_def α p).symm.trans hα⟩

private theorem exists_adjoin_simple_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    (L : IntermediateField F E) [FiniteDimensional F L] [Algebra.IsSeparable F L] :
    ∃ α : E, α ∈ L ∧ F⟮α⟯ = L := by
  obtain ⟨α, hα_top⟩ := Field.exists_primitive_element F L
  refine ⟨(α : E), α.2, le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr α.2) ?_⟩
  have hα_int : IsIntegral F α := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
  let pb : PowerBasis F F⟮α⟯ := IntermediateField.adjoin.powerBasis hα_int
  let e : F⟮α⟯ ≃ₐ[F] L := (IntermediateField.equivOfEq hα_top).trans IntermediateField.topEquiv
  have hgen : (e pb.gen : E) = (α : E) := by
    change L.val (F⟮α⟯.val pb.gen) = (α : E)
    rw [IntermediateField.adjoin.powerBasis_gen hα_int]
    rfl
  intro x hx
  let y : F⟮α⟯ := e.symm ⟨x, hx⟩
  have hy : x = ∑ i : Fin pb.dim,
      algebraMap F E (pb.basis.repr y i) * (α : E) ^ (i : ℕ) := by
    have hsum := congrArg (fun z : F⟮α⟯ ↦ (e z : E)) (pb.basis.sum_repr y).symm
    have hxy : (e y : E) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    rw [hxy] at hsum
    refine hsum.trans ?_
    change (L.val.comp e.toAlgHom) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, pb.basis_eq_pow, map_pow]
    exact congrArg (algebraMap F E (pb.basis.repr y i) * · ^ (i : ℕ)) hgen
  rw [hy]
  exact _root_.sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _)
    (pow_mem (IntermediateField.mem_adjoin_simple_self F (α : E)) _)

section Theorem14_37

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "Kc" => Completion K
local notation "Ec" => AlgebraicClosure (Completion K)

omit [IsHenselian K] in
private theorem isImmediate_of_adjoin_simple_completion
    [ValuativeRel Ec] [ValuativeExtension Kc Ec]
    (M : IntermediateField Kc Ec) [ValuativeRel M] [ValuativeExtension M Ec]
    [ValuativeExtension Kc M] {L : Type u} [Field L] [Algebra K L] [Algebra L M]
    [IsScalarTower K L M] [ValuativeRel L] [ValuativeExtension L M]
    {γ : Ec} (hγ_int : IsIntegral Kc γ) (hγM : Kc⟮γ⟯ = M)
    (γL : L) (γM : M) (hγM_val : (γM : Ec) = γ) (hγL : algebraMap L M γL = γM) :
    ValuativeExtension.IsImmediate L M := by
  let eM : Kc⟮γ⟯ ≃ₐ[Kc] M := IntermediateField.equivOfEq hγM
  rw [isImmediate_iff_forall_exists_valuation_sub_lt (K := L) (L := M)]
  intro z hz
  let pbM : PowerBasis Kc Kc⟮γ⟯ := IntermediateField.adjoin.powerBasis hγ_int
  let c : Fin pbM.dim → Kc := fun i ↦ pbM.basis.repr (eM.symm z) i
  have hz_eq : z = ∑ i : Fin pbM.dim, algebraMap Kc M (c i) * γM ^ (i : ℕ) := by
    have hsum := congrArg eM (pbM.basis.sum_repr (eM.symm z)).symm
    rw [eM.apply_symm_apply, map_sum] at hsum
    refine hsum.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Algebra.smul_def, map_mul, eM.commutes, pbM.basis_eq_pow, map_pow]
    have hgen : eM pbM.gen = γM := Subtype.ext (by
      rw [hγM_val]
      change (Kc⟮γ⟯.val pbM.gen : Ec) = γ
      rw [IntermediateField.adjoin.powerBasis_gen hγ_int]
      rfl)
    exact congrArg (algebraMap Kc M (c i) * · ^ (i : ℕ)) hgen
  have hvz_pos : 0 < valuation M z := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hz)
  have happrox : ∀ i : Fin pbM.dim, ∃ a : K,
      valuation M ((algebraMap Kc M (c i) - algebraMap K M a) * γM ^ (i : ℕ)) <
        valuation M z := fun i ↦ by
    by_cases hγi : γM ^ (i : ℕ) = 0
    · exact ⟨0, by simpa [hγi] using hvz_pos⟩
    · have hvγ_ne : valuation M (γM ^ (i : ℕ)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hγi
      let δ : ValueGroupWithZero M := valuation M z / valuation M (γM ^ (i : ℕ))
      have hδ_pos : 0 < δ := zero_lt_iff.mpr (div_ne_zero hvz_pos.ne' hvγ_ne)
      have hδE_pos : 0 < mapValueGroupWithZero M Ec δ := by
        simpa [map_zero] using mapValueGroupWithZero_strictMono (A := M) (B := Ec) hδ_pos
      obtain ⟨η, hηE⟩ := exists_mapValueGroupWithZero_le_of_pos (F := Kc) hδE_pos
      have hη : mapValueGroupWithZero Kc M (η : ValueGroupWithZero Kc) ≤ δ := by
        refine (mapValueGroupWithZero_strictMono (A := M) (B := Ec)).le_iff_le.mp ?_
        have hcomp : mapValueGroupWithZero M Ec
            (mapValueGroupWithZero Kc M (η : ValueGroupWithZero Kc)) =
            mapValueGroupWithZero Kc Ec (η : ValueGroupWithZero Kc) :=
          congrArg (fun f : _ →*₀ _ ↦ f (η : ValueGroupWithZero Kc))
            (mapValueGroupWithZero_comp (K := Kc) (F := M) (L := Ec))
        rw [hcomp]
        exact hηE
      obtain ⟨γ₀, hγ₀⟩ :=
        mapValueGroupWithZero_completion_surjective K (η : ValueGroupWithZero Kc)
      let γ' : (ValueGroupWithZero K)ˣ :=
        Units.mk0 γ₀ fun h0 ↦ η.ne_zero (by rw [← hγ₀, h0, map_zero])
      obtain ⟨a, ha⟩ := exists_coe_sub_lt (c i) γ'
      refine ⟨a, ?_⟩
      rw [map_mul]
      have hlt1 : valuation M (algebraMap Kc M (c i) - algebraMap K M a) < δ := by
        have hsub : algebraMap Kc M (c i) - algebraMap K M a =
            algebraMap Kc M (c i - (a : Kc)) := by
          rw [map_sub, IsScalarTower.algebraMap_apply K Kc M]
          simp [UniformSpace.Completion.algebraMap_def]
        rw [hsub, ← mapValueGroupWithZero_valuation]
        have hlt2 := (mapValueGroupWithZero_strictMono (A := Kc) (B := M)) ha
        have hcomp : mapValueGroupWithZero Kc M
            (mapValueGroupWithZero K Kc (γ' : ValueGroupWithZero K)) =
            mapValueGroupWithZero Kc M (η : ValueGroupWithZero Kc) := by
          dsimp [γ']
          rw [hγ₀]
        exact hlt2.trans_le (hcomp.le.trans hη)
      have hle : valuation M (algebraMap Kc M (c i) - algebraMap K M a) *
          valuation M (γM ^ (i : ℕ)) ≤ δ * valuation M (γM ^ (i : ℕ)) :=
        mul_le_mul_of_nonneg_right hlt1.le zero_le
      have hne : valuation M (algebraMap Kc M (c i) - algebraMap K M a) *
          valuation M (γM ^ (i : ℕ)) ≠ δ * valuation M (γM ^ (i : ℕ)) := fun heq ↦
        hlt1.ne (mul_right_cancel₀ hvγ_ne heq)
      have hcancel : δ * valuation M (γM ^ (i : ℕ)) = valuation M z :=
        div_mul_cancel₀ _ hvγ_ne
      exact hcancel ▸ lt_of_le_of_ne hle hne
  choose a ha using happrox
  refine ⟨∑ i : Fin pbM.dim, algebraMap K L (a i) * γL ^ (i : ℕ), ?_⟩
  have hw_map : algebraMap L M (∑ i : Fin pbM.dim, algebraMap K L (a i) * γL ^ (i : ℕ)) =
      ∑ i : Fin pbM.dim, algebraMap K M (a i) * γM ^ (i : ℕ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply K L M, hγL]
  rw [hw_map, hz_eq, ← Finset.sum_sub_distrib]
  refine valuation_sum_lt _ _ (hz_eq ▸ hvz_pos) fun i _ ↦ ?_
  rw [← sub_mul, ← hz_eq]
  exact ha i

/-- Reverse direction (separably defectless part) of **Kuhlmann, §14.10, Theorem 14.37**:
if `(K, v)` is henselian and separably defectless, then `Completion K` is separably defectless. -/
theorem isSeparablyDefectless_completion_of_isSeparablyDefectless
    (h : IsSeparablyDefectless K) : IsSeparablyDefectless (Completion K) := by
  refine ⟨fun L0 _ hL0sep ↦ ?_⟩
  have : Algebra.IsSeparable Kc L0 := ⟨fun x ↦ by
    have hx : IsSeparable Kc (x : Ec) := mem_separableClosure_iff.mp (hL0sep x.2)
    rw [IsSeparable, ← minpoly.algHom_eq L0.val Subtype.val_injective x]
    exact hx⟩
  obtain ⟨α, hα_mem, hαL0⟩ := exists_adjoin_simple_eq L0
  have hα_sep : IsSeparable Kc α := mem_separableClosure_iff.mp (hL0sep hα_mem)
  let f : Kc[X] := minpoly Kc α
  have hf_monic : f.Monic := minpoly.monic hα_sep.isIntegral
  have hf_sep : f.Separable := hα_sep
  let M : IntermediateField Kc Ec := splittingFieldIn f
  have hL0M : L0 ≤ M := by
    rw [← hαL0]
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (mem_splittingFieldIn_of_aeval_eq_zero (minpoly.aeval Kc α))
  have : FiniteDimensional Kc M := finiteDimensional_adjoin_roots hf_monic
  have : IsHenselian Kc := isHenselian_completion
  let : ValuativeRel Ec := absoluteValuativeRel Kc
  have : ValuativeExtension Kc Ec := absoluteValuativeExtension Kc
  obtain ⟨g, hg_monic, -, hg_sep, hsf⟩ :=
    exists_approx_polynomial_same_splittingField hf_monic hf_sep
  have hsf' : M = splittingFieldIn (g.map (algebraMap K Kc)) := hsf.symm
  let L : IntermediateField K Ec := IntermediateField.adjoin K {β : Ec | aeval β g = 0}
  have : FiniteDimensional K L := finiteDimensional_adjoin_roots hg_monic
  have hL_sep_closure : L ≤ separableClosure K Ec :=
    IntermediateField.adjoin_le_iff.mpr fun β hβ ↦
      mem_separableClosure_iff.mpr (hg_sep.of_dvd (minpoly.dvd K β hβ))
  have : Algebra.IsSeparable K L := ⟨fun x ↦ by
    have hx : IsSeparable K (x : Ec) := mem_separableClosure_iff.mp (hL_sep_closure x.2)
    rw [IsSeparable, ← minpoly.algHom_eq L.val Subtype.val_injective x]
    exact hx⟩
  have hLM : ∀ x ∈ L, x ∈ M := by
    have hle : L ≤ M.restrictScalars K := IntermediateField.adjoin_le_iff.mpr fun β hβ ↦ by
      change β ∈ M
      rw [hsf']
      exact mem_splittingFieldIn_of_aeval_eq_zero (by rwa [aeval_map_algebraMap])
    exact fun x hx ↦ hle hx
  obtain ⟨γ, hγ_mem, hγL⟩ := exists_adjoin_simple_eq L
  have hγ_sep : IsSeparable K γ := mem_separableClosure_iff.mp (hL_sep_closure hγ_mem)
  have hγ_int : IsIntegral Kc γ := (Algebra.IsAlgebraic.isAlgebraic (R := Kc) γ).isIntegral
  have hγM : Kc⟮γ⟯ = M := by
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr (hLM γ hγ_mem)) ?_
    rw [hsf', splittingFieldIn_le_iff]
    intro β hβ
    have hβL : β ∈ L := IntermediateField.subset_adjoin K {β : Ec | aeval β g = 0}
      (by rwa [aeval_map_algebraMap] at hβ)
    have hKγ_le : K⟮γ⟯ ≤ (Kc⟮γ⟯).restrictScalars K :=
      IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self Kc γ)
    exact hKγ_le (hγL.symm ▸ hβL)
  let eM : Kc⟮γ⟯ ≃ₐ[Kc] M := IntermediateField.equivOfEq hγM
  have hfin_eq : Module.finrank Kc M = Module.finrank K L :=
    eM.toLinearEquiv.finrank_eq.symm.trans (finrank_adjoin_completion_eq_finrank hγ_sep hγL)
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L' : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let eL : L ≃ₐ[K] L' := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K L' := eL.toLinearEquiv.finiteDimensional
  have hL'_sep : L' ≤ separableClosure K (AlgebraicClosure K) := by
    intro x hx
    obtain ⟨y, rfl⟩ := AlgHom.mem_fieldRange.mp hx
    rw [mem_separableClosure_iff, IsSeparable, minpoly.algHom_eq φ φ.injective y,
      ← minpoly.algHom_eq L.val Subtype.val_injective y]
    exact mem_separableClosure_iff.mp (hL_sep_closure y.2)
  have hdefL : IsDefectlessIn K L :=
    (isDefectlessIn_congr eL).mpr (h.isDefectlessIn_intermediateField L' hL'_sep)
  let : ValuativeRel M := ValuativeRel.comap (algebraMap M Ec)
  have : ValuativeExtension M Ec :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (f := algebraMap M Ec)).symm⟩
  have : ValuativeExtension Kc M :=
    ValuativeExtension.valuativeExtension_of_intermediateField M
  have : ValuativeExtension K M :=
    ValuativeExtension.comp (K := K) (F := Kc) (L := M)
  let ι : L →ₐ[K] M :=
    { toFun := fun x ↦ ⟨x.1, hLM x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ Subtype.ext <| by
        change algebraMap L Ec (algebraMap K L r) = algebraMap M Ec (algebraMap K M r)
        rw [← IsScalarTower.algebraMap_apply K L Ec,
          IsScalarTower.algebraMap_apply K Kc M,
          ← IsScalarTower.algebraMap_apply Kc M Ec,
          ← IsScalarTower.algebraMap_apply K Kc Ec] }
  let : Algebra L M := ι.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (ι.commutes x).symm
  let : ValuativeRel L := ValuativeRel.comap (algebraMap L M)
  have : ValuativeExtension L M :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (f := algebraMap L M)).symm⟩
  have : ValuativeExtension K L := ⟨fun a b ↦ by
    rw [ValuativeRel.comap_vle_iff (f := algebraMap L M),
      ← IsScalarTower.algebraMap_apply K L M, ← IsScalarTower.algebraMap_apply K L M]
    exact ValuativeExtension.vle_iff_vle (A := K) (B := M) a b⟩
  let γL : L := ⟨γ, hγ_mem⟩
  let γM : M := ⟨γ, hLM γ hγ_mem⟩
  have hLM_imm : ValuativeExtension.IsImmediate L M :=
    isImmediate_of_adjoin_simple_completion M hγ_int hγM γL γM rfl rfl
  have he : ValuativeExtension.ramificationIdx Kc M = ValuativeExtension.ramificationIdx K L :=
    ramificationIdx_completion_eq_of_isImmediate (K := K) (M := M) (L := L) hLM_imm
  have hf : ValuativeExtension.inertiaDeg Kc M = ValuativeExtension.inertiaDeg K L :=
    inertiaDeg_completion_eq_of_isImmediate (K := K) (M := M) (L := L) hLM_imm
  have : Subsingleton (extensions Kc M) :=
    IsHenselian.subsingleton_extensions (K := Kc) (L := M)
  have : Subsingleton (extensions K L) :=
    IsHenselian.subsingleton_extensions (K := K) (L := L)
  have hmulL : ValuativeExtension.ramificationIdx K L *
      ValuativeExtension.inertiaDeg K L = Module.finrank K L :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L).mp hdefL
  have hdefM : IsDefectlessIn Kc M :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton Kc M).mpr
      (by rw [he, hf, hfin_eq]; exact hmulL)
  let M_L0 := IntermediateField.extendScalars hL0M
  let eML0 : M_L0 ≃ₐ[Kc] M := extendScalarsAlgEquiv hL0M
  have : FiniteDimensional Kc M_L0 := eML0.symm.toLinearEquiv.finiteDimensional
  exact IsDefectlessIn.of_tower Kc L0 M_L0 ((isDefectlessIn_congr eML0).mpr hdefM)

end Theorem14_37

/-- Reverse direction of **Kuhlmann, §14.10, Theorem 14.37**: if `(K, v)` is henselian of
characteristic `p > 0` and separably defectless, then `Completion K` is defectless. -/
theorem isDefectless_completion_of_isSeparablyDefectless
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : IsSeparablyDefectless K) : IsDefectless (Completion K) :=
  isDefectless_completion_of_isSeparablyDefectless_completion (p := p)
    (isSeparablyDefectless_completion_of_isSeparablyDefectless h)

/-- Kuhlmann, §14.10, Theorem 14.37. -/
theorem isSeparablyDefectless_iff_isDefectless_completion
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsSeparablyDefectless K ↔ IsDefectless (Completion K) :=
  ⟨isDefectless_completion_of_isSeparablyDefectless (p := p),
    isSeparablyDefectless_of_isDefectless_completion⟩

end ValuativeRel
