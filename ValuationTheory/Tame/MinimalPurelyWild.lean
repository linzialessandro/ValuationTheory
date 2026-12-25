/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ProfiniteMaximalSubgroup
public import ValuationTheory.Ramification.Absolute
public import ValuationTheory.Ramification.AbsoluteProps
public import ValuationTheory.Tame.PurelyWildConverse
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Minimal separable purely wild extensions (Kuhlmann, §13.6, Theorem 13.24, Part 1)

Galois and ramification structure of minimal separable purely wild extensions
of henselian valued fields, following Kuhlmann, §13.6, Theorem 13.24 (Part 1).
-/

@[expose] public section

open scoped ValuativeRel
universe u
namespace ValuativeRel

section Theorem1324

/-- A minimal purely wild extension of a henselian valued field `K` (**Kuhlmann, §13.6,
Theorem 13.24**). -/
def IsMinimalPurelyWild (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  IsPurelyWild K L ∧ IsAtom L

private theorem transfer_galois_structure {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω]
    [IsGalois K₀ Ω] {N : Type*} [Group N] [TopologicalSpace N] {D : Subgroup N} [D.Normal] {p : ℕ}
    (hDopen : IsOpen (D : Set N)) (hDcomm : IsMulCommutative (N ⧸ D))
    (hDpow : ∀ q : N ⧸ D, q ^ p = 1) (eN : N ≃ₜ* (Ω ≃ₐ[K₀] Ω))
    (E : IntermediateField K₀ Ω) (hmap : D.map eN.toMonoidHom = E.fixingSubgroup) :
    FiniteDimensional K₀ E ∧ IsGalois K₀ E ∧
      IsMulCommutative (E ≃ₐ[K₀] E) ∧ ∀ σ : E ≃ₐ[K₀] E, σ ^ p = 1 := by
  have hopen : IsOpen (E.fixingSubgroup : Set (Ω ≃ₐ[K₀] Ω)) := by
    rw [← hmap, show (D.map eN.toMonoidHom : Set _) = eN.symm ⁻¹' (D : Set N) by
      ext τ; exact ⟨by rintro ⟨σ, hσ, rfl⟩; change eN.symm (eN σ) ∈ D; rwa [eN.symm_apply_apply],
        fun h ↦ ⟨eN.symm τ, h, eN.apply_symm_apply τ⟩⟩]
    exact hDopen.preimage eN.symm.continuous
  have hfin : FiniteDimensional K₀ E := (InfiniteGalois.isOpen_iff_finite E).mp hopen
  have hgal : IsGalois K₀ E := (InfiniteGalois.normal_iff_isGalois E).mp
    (hmap ▸ Subgroup.Normal.map ‹D.Normal› eN.toMonoidHom eN.surjective)
  let φ : N →* (E ≃ₐ[K₀] E) := (AlgEquiv.restrictNormalHom E).comp eN.toMonoidHom
  have hφ_ker : φ.ker = D := by
    ext σ
    have h1 : φ σ = 1 ↔ eN σ ∈ E.fixingSubgroup :=
      ⟨fun h x ↦ (AlgEquiv.restrictNormal_commutes (eN σ) E x).symm.trans
        (congrArg Subtype.val (AlgEquiv.congr_fun h x)),
       fun h ↦ AlgEquiv.ext fun x ↦ Subtype.ext <|
        (AlgEquiv.restrictNormal_commutes (eN σ) E x).trans (h x)⟩
    rw [MonoidHom.mem_ker, h1, ← hmap]
    exact ⟨by rintro ⟨τ, hτ, h⟩; exact eN.injective h ▸ hτ, fun h ↦ ⟨σ, h, rfl⟩⟩
  let e := (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((AlgEquiv.restrictNormalHom_surjective Ω).comp eN.surjective))
  refine ⟨hfin, hgal, ⟨⟨fun a b ↦ ?_⟩⟩, fun σ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective a; obtain ⟨y, rfl⟩ := e.surjective b
    rw [← map_mul, ← map_mul, hDcomm.is_comm.comm]
  · obtain ⟨x, rfl⟩ := e.surjective σ; rw [← map_pow, hDpow x, map_one]

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ}
  [hp : Fact p.Prime] [CharP 𝓀[K] p]

local notation "K̃" => AlgebraicClosure K
local notation "Ksep" => separableClosure K (AlgebraicClosure K)
local notation "Kr" => absoluteRamificationField K
local notation "Ksep_r" => separableClosure (absoluteRamificationField K) (AlgebraicClosure K)

private def toSepField (E : IntermediateField K K̃) : IntermediateField K Ksep where
  carrier := {x : Ksep | x.1 ∈ E}
  mul_mem' ha hb := E.mul_mem ha hb; add_mem' ha hb := E.add_mem ha hb
  algebraMap_mem' a := E.algebraMap_mem a; inv_mem' _ hx := E.inv_mem hx

private def toSepFieldEquiv {E : IntermediateField K K̃} (hE : E ≤ Ksep) :
    toSepField E ≃ₐ[K] E where
  toFun x := ⟨x.1.1, x.2⟩; invFun y := ⟨⟨y.1, hE y.2⟩, y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private def toSepFieldR (E : IntermediateField K K̃) (hKrE : Kr ≤ E) :
    IntermediateField Kr Ksep_r where
  carrier := {x : Ksep_r | x.1 ∈ E}
  mul_mem' ha hb := E.mul_mem ha hb; add_mem' ha hb := E.add_mem ha hb
  algebraMap_mem' r := hKrE r.2; inv_mem' _ hx := E.inv_mem hx

private def toSepFieldREquiv {E : IntermediateField K K̃} (hKrE : Kr ≤ E) (hEsep : E ≤ Ksep) :
    toSepFieldR E hKrE ≃ₐ[Kr] IntermediateField.extendScalars hKrE where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, by
    change y.1 ∈ (Ksep_r).restrictScalars K; rw [separableClosure_absoluteRamificationField_eq K]
    exact hEsep y.2⟩, y.2⟩
  left_inv _ := rfl; right_inv _ := rfl
  map_mul' _ _ := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private noncomputable def fixingSubgroupKrMulEquiv :
    (toSepField (K := K) Kr).fixingSubgroup ≃* (Ksep_r ≃ₐ[Kr] Ksep_r) :=
  let hmem : ∀ x : K̃, x ∈ Ksep_r ↔ x ∈ Ksep := fun x ↦ by
    change x ∈ (Ksep_r).restrictScalars K ↔ x ∈ Ksep
    rw [separableClosure_absoluteRamificationField_eq K]
  let eSep : Ksep ≃ₐ[K] Ksep_r :=
    { toFun := fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩, invFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  { toFun := fun σ ↦
      { (eSep.symm.trans σ.1).trans eSep with
        commutes' := fun r ↦ Subtype.ext <| congrArg (Subtype.val : Ksep → K̃)
          (σ.2 ⟨⟨r.1, absoluteRamificationField_le_separableClosure K r.2⟩, r.2⟩) }
    invFun := fun τ ↦
      ⟨(eSep.trans (τ.restrictScalars K)).trans eSep.symm,
       fun ⟨x, hx⟩ ↦ Subtype.ext <| congrArg (Subtype.val : Ksep_r → K̃) (τ.commutes ⟨x.1, hx⟩)⟩
    left_inv := fun _ ↦ Subtype.ext <| AlgEquiv.ext fun _ ↦ rfl
    right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }

private theorem continuous_fixingSubgroupKrMulEquiv_symm :
    Continuous (fixingSubgroupKrMulEquiv (K := K)).symm := by
  classical
  have hmem : ∀ x : K̃, x ∈ Ksep_r ↔ x ∈ Ksep := fun x ↦ by
    change x ∈ (Ksep_r).restrictScalars K ↔ x ∈ Ksep
    rw [separableClosure_absoluteRamificationField_eq K]
  apply continuous_of_continuousAt_one (fixingSubgroupKrMulEquiv (K := K)).symm.toMonoidHom
  rw [ContinuousAt, map_one, nhds_induced]; intro S hS
  obtain ⟨T, hT, hTS⟩ := Filter.mem_comap.mp hS
  rw [OneMemClass.coe_one, InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hT
  obtain ⟨F, hFT⟩ := hT; have : FiniteDimensional K F.1 := F.finiteDimensional
  let b := Module.finBasis K F.1
  let s : Finset Ksep_r :=
    Finset.univ.image fun i ↦ ⟨(b i : Ksep).1, (hmem _).mpr (b i : Ksep).2⟩
  let E : IntermediateField Kr Ksep_r := IntermediateField.adjoin Kr (s : Set Ksep_r)
  have hfinE : FiniteDimensional Kr E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := Kr) x).isIntegral
  rw [Filter.mem_map]
  refine Filter.mem_of_superset
    (((InfiniteGalois.isOpen_iff_finite E).mpr hfinE).mem_nhds E.fixingSubgroup.one_mem)
    fun τ hτ ↦ hTS (hFT fun ⟨x, hxF⟩ ↦ ?_)
  have hfix_b : ∀ i, ((fixingSubgroupKrMulEquiv (K := K)).symm τ).1 (b i : Ksep) =
      (b i : Ksep) := fun i ↦ Subtype.ext <| congrArg (Subtype.val : Ksep_r → K̃)
    (hτ ⟨⟨(b i : Ksep).1, (hmem _).mpr (b i : Ksep).2⟩, IntermediateField.subset_adjoin Kr
      (s : Set Ksep_r) (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
  have hx_eq : x = ∑ i, b.repr ⟨x, hxF⟩ i • (b i : Ksep) := by
    have h := congrArg F.1.val (b.sum_repr ⟨x, hxF⟩).symm
    rw [map_sum] at h; simpa only [AlgHom.map_smul_of_tower, IntermediateField.coe_val] using h
  change ((fixingSubgroupKrMulEquiv (K := K)).symm τ).1 x = x; rw [hx_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Algebra.smul_def, map_mul, AlgEquiv.commutes, hfix_b i, ← Algebra.smul_def]

private noncomputable def fixingSubgroupKrEquiv :
    (toSepField (K := K) Kr).fixingSubgroup ≃ₜ* (Ksep_r ≃ₐ[Kr] Ksep_r) where
  toMulEquiv := fixingSubgroupKrMulEquiv
  continuous_toFun :=
    (continuous_fixingSubgroupKrMulEquiv_symm.homeoOfEquivCompactToT2
      (f := (fixingSubgroupKrMulEquiv (K := K)).symm.toEquiv)).symm.continuous
  continuous_invFun := continuous_fixingSubgroupKrMulEquiv_symm

private theorem minimalPurelyWild_galois_hyp {L : IntermediateField K K̃}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ Ksep) :
    let H : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
      ⟨(toSepField L).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
    let N : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
      ⟨(toSepField (K := K) Kr).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
    IsCoatom H ∧ N.toSubgroup.Normal ∧ IsProPGroup p N ∧ ¬ N ≤ H ∧
      (N ⊓ H).toSubgroup = (toSepField (L ⊔ Kr)).fixingSubgroup := by
  have hKr_sep := absoluteRamificationField_le_separableClosure K
  let Ls := toSepField L; let Krs := toSepField (K := K) Kr
  let H : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
    ⟨Ls.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed Ls⟩
  let N : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
    ⟨Krs.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed Krs⟩
  have hLs_atom : IsAtom Ls := by
    refine ⟨fun hbot ↦ hL.2.1 (le_antisymm (fun x hx ↦ ?_) bot_le), fun E hE ↦ ?_⟩
    · obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
        (hbot ▸ (show (⟨x, hsep hx⟩ : Ksep) ∈ Ls from hx))
      exact IntermediateField.mem_bot.mpr ⟨a, congrArg Subtype.val ha⟩
    · have hEL : E.map (Ksep).val < L := lt_of_le_of_ne (by rintro _ ⟨x, hx, rfl⟩; exact hE.le hx)
        fun heq ↦ hE.ne <| le_antisymm hE.le fun x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := heq.symm ▸ (show x.1 ∈ L from hx); exact Subtype.ext hyx ▸ hy
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      have hxbot : x.1 ∈ (⊥ : IntermediateField K K̃) := hL.2.2 _ hEL ▸ ⟨x, hx, rfl⟩
      obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hxbot
      exact IntermediateField.mem_bot.mpr ⟨a, Subtype.ext ha⟩
  have hH_coatom : IsCoatom H := by
    let e := InfiniteGalois.IntermediateFieldEquivClosedSubgroup (k := K) (K := Ksep)
    refine ⟨fun htop ↦ hLs_atom.1 ?_, fun K' hK' ↦ ?_⟩
    · have h1 : e Ls = OrderDual.toDual (⊤ : ClosedSubgroup (Ksep ≃ₐ[K] Ksep)) :=
        congrArg OrderDual.toDual htop
      rw [show Ls = e.symm (OrderDual.toDual (⊤ : ClosedSubgroup (Ksep ≃ₐ[K] Ksep))) from by
        rw [← h1, e.symm_apply_apply]]; exact map_bot e.symm
    · have hlt' : OrderDual.toDual K' < e Ls := OrderDual.toDual_lt_toDual.mpr hK'
      have hlt : e.symm (OrderDual.toDual K') < Ls := by
        simpa [e.symm_apply_apply] using e.symm.strictMono hlt'
      have : OrderDual.toDual K' = e ⊥ := by rw [← hLs_atom.2 _ hlt, e.apply_symm_apply]
      exact OrderDual.toDual.injective (this.trans (map_bot e))
  have hN_norm : N.toSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois Krs).mpr <| by
    have : IsGalois K Kr := isGalois_absoluteRamificationField K
    exact IsGalois.of_algEquiv (toSepFieldEquiv hKr_sep).symm
  have hN_proP : IsProPGroup p N := by
    have hpro :=
      ValuativeExtension.isProPGroup_gal_separableClosure_over_absoluteRamificationField K
    rw [show ringExpChar 𝓀[K] = p by
      rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left hp.out.one_le]] at hpro
    exact hpro.of_continuousMulEquiv (fixingSubgroupKrEquiv (K := K)).symm
  have hNH : ¬ N ≤ H := fun hle ↦ by
    have hLKr : L ≤ Kr := fun x hx ↦
      ((InfiniteGalois.IntermediateFieldEquivClosedSubgroup
        (k := K) (K := Ksep)).map_rel_iff.mp hle) (show (⟨x, hsep hx⟩ : Ksep) ∈ Ls from hx)
    exact hL.2.1 (by rw [← inf_eq_left.mpr hLKr,
      isPurelyWild_iff_inf_absoluteRamificationField_eq_bot.mp hL.1])
  have hsup : toSepField (L ⊔ Kr) = Ls ⊔ Krs := by
    refine le_antisymm (fun x hx ↦ ?_) (sup_le (fun _ hx ↦ (le_sup_left : L ≤ L ⊔ Kr) hx)
      (fun _ hx ↦ (le_sup_right : Kr ≤ L ⊔ Kr) hx))
    have hle : L ⊔ Kr ≤ (Ls ⊔ Krs).map (Ksep).val := sup_le
      (fun y hy ↦ ⟨⟨y, hsep hy⟩, (le_sup_left : Ls ≤ _) hy, rfl⟩)
      (fun y hy ↦ ⟨⟨y, hKr_sep hy⟩, (le_sup_right : Krs ≤ _) hy, rfl⟩)
    obtain ⟨y, hy, hyx⟩ := hle hx; exact Subtype.ext hyx ▸ hy
  have hD_eq : (N ⊓ H).toSubgroup = (toSepField (L ⊔ Kr)).fixingSubgroup := by
    rw [hsup]; ext σ
    change (σ ∈ Krs.fixingSubgroup ∧ σ ∈ Ls.fixingSubgroup) ↔ σ ∈ (Ls ⊔ Krs).fixingSubgroup
    exact ⟨fun ⟨h1, h2⟩ ↦ Subgroup.zpowers_le.mp <|
        (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp <| sup_le
          ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
            (Subgroup.zpowers_le.mpr h2))
          ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mpr
            (Subgroup.zpowers_le.mpr h1)),
      fun h ↦ ⟨IntermediateField.fixingSubgroup_le (le_sup_right : Krs ≤ Ls ⊔ Krs) h,
        IntermediateField.fixingSubgroup_le (le_sup_left : Ls ≤ Ls ⊔ Krs) h⟩⟩
  exact ⟨hH_coatom, hN_norm, hN_proP, hNH, hD_eq⟩

private theorem minimalPurelyWild_toSepFieldR {L : IntermediateField K K̃}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ Ksep) :
    let Lr_r := toSepFieldR (L ⊔ Kr) le_sup_right
    IsGalois K ↥(L ⊔ Kr) ∧ FiniteDimensional Kr Lr_r ∧ IsGalois Kr Lr_r ∧
      IsMulCommutative (Lr_r ≃ₐ[Kr] Lr_r) ∧ ∀ σ : Lr_r ≃ₐ[Kr] Lr_r, σ ^ p = 1 := by
  let H : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
    ⟨(toSepField L).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  let N : ClosedSubgroup (Ksep ≃ₐ[K] Ksep) :=
    ⟨(toSepField (K := K) Kr).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  obtain ⟨hH, hN_norm, hN_proP, hNH, hD_eq⟩ := minimalPurelyWild_galois_hyp (p := p) hL hsep
  have hD_norm : (N ⊓ H).toSubgroup.Normal :=
    normal_inf_of_isCoatom_of_isProPGroup hH hN_proP hNH
  have : IsGalois K (toSepField (L ⊔ Kr)) :=
    (InfiniteGalois.normal_iff_isGalois _).mp (hD_eq ▸ hD_norm)
  have hLr_gal : IsGalois K ↥(L ⊔ Kr) := IsGalois.of_algEquiv
    (toSepFieldEquiv (sup_le hsep (absoluteRamificationField_le_separableClosure K)))
  obtain ⟨hDopen, _, hDcomm, hDpow⟩ :=
    structure_quotient_inf_of_isCoatom_of_isProPGroup hH hN_proP hNH
  have hmem : ∀ x : K̃, x ∈ Ksep_r ↔ x ∈ Ksep := fun x ↦ by
    change x ∈ (Ksep_r).restrictScalars K ↔ x ∈ Ksep
    rw [separableClosure_absoluteRamificationField_eq K]
  let eN := fixingSubgroupKrEquiv (K := K)
  have hmap_D : ((N ⊓ H).toSubgroup.subgroupOf N.toSubgroup).map eN.toMonoidHom =
      (toSepFieldR (L ⊔ Kr) le_sup_right).fixingSubgroup := by
    ext τ
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff]
    refine ⟨by
      rintro ⟨σ, hσ, rfl⟩ x hx
      have hσ' : σ.1 ∈ (toSepField (L ⊔ Kr)).fixingSubgroup := hD_eq ▸ hσ
      exact Subtype.ext <| congrArg (Subtype.val : Ksep → K̃)
        (hσ' ⟨⟨x.1, (hmem x.1).mp x.2⟩, hx⟩),
      fun hτ ↦ ⟨eN.symm τ, hD_eq.symm ▸ fun ⟨x, hx⟩ ↦ Subtype.ext <|
        congrArg (Subtype.val : Ksep_r → K̃) (hτ ⟨x.1, (hmem x.1).mpr x.2⟩ hx),
        eN.apply_symm_apply τ⟩⟩
  exact ⟨hLr_gal, transfer_galois_structure hDopen hDcomm hDpow eN
    (toSepFieldR (L ⊔ Kr) le_sup_right) hmap_D⟩

/-- **Kuhlmann, §13.6, Theorem 13.24 (Part 1)**: for a minimal separable purely wild extension
`L / K` of a henselian valued field of residue characteristic `p > 0`, setting `L^r = L ⊔ K^r`:
`L^r / K` is Galois, `L^r / K^r` is finite Galois, and `Gal(L^r / K^r)` is a finite elementary
abelian `p`-group. -/
theorem minimalPurelyWild_ramification_structure {L : IntermediateField K K̃}
    (hL : IsMinimalPurelyWild K L) (hsep : L ≤ Ksep) :
    IsGalois K ↥(L ⊔ Kr) ∧
      FiniteDimensional Kr (IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr)) ∧
      IsGalois Kr (IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr)) ∧
      IsMulCommutative
        (IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr) ≃ₐ[Kr]
          IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr)) ∧
      ∀ σ : IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr) ≃ₐ[Kr]
        IntermediateField.extendScalars (le_sup_right : Kr ≤ L ⊔ Kr), σ ^ p = 1 := by
  obtain ⟨hLr_gal, hfin, hgal, hcomm, hpow⟩ := minimalPurelyWild_toSepFieldR (p := p) hL hsep
  let e := toSepFieldREquiv (le_sup_right : Kr ≤ L ⊔ Kr)
    (sup_le hsep (absoluteRamificationField_le_separableClosure K))
  let eAut := AlgEquiv.autCongr e
  refine ⟨hLr_gal, e.toLinearEquiv.finiteDimensional, IsGalois.of_algEquiv e,
    ⟨⟨fun a b ↦ ?_⟩⟩, fun σ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eAut.surjective a; obtain ⟨y, rfl⟩ := eAut.surjective b
    rw [← map_mul, ← map_mul, hcomm.is_comm.comm]
  · obtain ⟨x, rfl⟩ := eAut.surjective σ; rw [← map_pow, hpow x, map_one]

end Theorem1324
end ValuativeRel
