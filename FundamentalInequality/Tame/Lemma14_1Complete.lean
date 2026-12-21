/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.Lemma14_1
public import FundamentalInequality.Tame.Lemma14_1Converse
public import FundamentalInequality.Tame.Lemma14_1Equiv
public import FundamentalInequality.Tame.Lemma14_1Full
public import FundamentalInequality.Tame.DefectlessInfiniteTrans

/-!
# Kuhlmann, Lemma 14.1 (full equivalence)

A valued field `(K, v)` of characteristic `p > 0` is inseparably defectless if and only if
`(K^{1/p} | K, v)` is defectless, and if and only if `(K | K^p, v)` is defectless.

This file completes the inductive Frobenius-layer transport and infinite-tower
transitivity for Lemma 14.1.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

private theorem residue_eq_zero_iff_valuation_lt_one
    {A : Type*} [Field A] [ValuativeRel A] (x : 𝒪[A]) :
    IsLocalRing.residue 𝒪[A] x = 0 ↔ valuation A (x : A) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation A)).isUnit_iff_valuation_eq_one]
  exact ⟨fun h ↦ lt_of_le_of_ne x.2 h, fun h ↦ h.ne⟩

private theorem linearIndependent_residueOfValOne_transfer
    {ι : Type*} [Finite ι] {E1 N1 E N : Type*}
    [Field E1] [Field N1] [Field E] [Field N] [Algebra E1 N1] [Algebra E N]
    [ValuativeRel E1] [ValuativeRel N1] [ValuativeRel E] [ValuativeRel N]
    [ValuativeExtension E1 N1] [ValuativeExtension E N]
    (fE : E1 →+* E) (fN : N1 →+* N)
    (hcomm : ∀ x : E1, fN (algebraMap E1 N1 x) = algebraMap E N (fE x))
    (hfE_le : ∀ x : E1, valuation E1 x ≤ 1 → valuation E (fE x) ≤ 1)
    (hfE_lt : ∀ x : E1, valuation E (fE x) < 1 → valuation E1 x < 1)
    (hfN_lt : ∀ x : N1, valuation N1 x < 1 → valuation N (fN x) < 1)
    {u1 : ι → N1} (hu1 : ∀ j, valuation N1 (u1 j) = 1)
    {u : ι → N} (hu : ∀ j, valuation N (u j) = 1) (hu_eq : ∀ j, fN (u1 j) = u j)
    (hli : LinearIndependent 𝓀[E] (fun j ↦ residueOfValOne (hu j))) :
    LinearIndependent 𝓀[E1] (fun j ↦ residueOfValOne (hu1 j)) := by
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg j0
  choose r hr using fun j ↦ IsLocalRing.residue_surjective (R := 𝒪[E1]) (g j)
  have hres1 : IsLocalRing.residue 𝒪[N1]
      (∑ j, algebraMap 𝒪[E1] 𝒪[N1] (r j) * (⟨u1 j, (hu1 j).le⟩ : 𝒪[N1])) = 0 := by
    rw [map_sum, ← hg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Algebra.smul_def, ← hr j, IsLocalRing.ResidueField.algebraMap_residue]; rfl
  have hcoe1 : ((∑ j, algebraMap 𝒪[E1] 𝒪[N1] (r j) *
      (⟨u1 j, (hu1 j).le⟩ : 𝒪[N1]) : 𝒪[N1]) : N1) =
      ∑ j, algebraMap E1 N1 (r j : E1) * u1 j := by
    rw [← Subring.coe_subtype, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Valuation.HasExtension.val_algebraMap]
  have hval1 : valuation N1 (∑ j, algebraMap E1 N1 (r j : E1) * u1 j) < 1 := by
    rw [← hcoe1]; exact (residue_eq_zero_iff_valuation_lt_one _).mp hres1
  let rE : ι → 𝒪[E] := fun j ↦ ⟨fE (r j : E1), hfE_le (r j : E1) (r j).2⟩
  have hvalN : valuation N (∑ j, algebraMap E N (rE j : E) * u j) < 1 := by
    simpa [map_sum, map_mul, hcomm, hu_eq, rE] using hfN_lt _ hval1
  have hcoeN : ((∑ j, algebraMap 𝒪[E] 𝒪[N] (rE j) *
      (⟨u j, (hu j).le⟩ : 𝒪[N]) : 𝒪[N]) : N) =
      ∑ j, algebraMap E N (rE j : E) * u j := by
    rw [← Subring.coe_subtype, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Valuation.HasExtension.val_algebraMap]
  have hresN : IsLocalRing.residue 𝒪[N]
      (∑ j, algebraMap 𝒪[E] 𝒪[N] (rE j) * (⟨u j, (hu j).le⟩ : 𝒪[N])) = 0 :=
    (residue_eq_zero_iff_valuation_lt_one _).mpr (by rw [hcoeN]; exact hvalN)
  have hlinN : ∑ j, (IsLocalRing.residue 𝒪[E] (rE j)) • residueOfValOne (hu j) = 0 := by
    rw [← hresN, map_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [map_mul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue]; rfl
  have hltE : valuation E (rE j0 : E) < 1 :=
    (residue_eq_zero_iff_valuation_lt_one _).mp
      ((Fintype.linearIndependent_iff.mp hli) _ hlinN j0)
  rw [← hr j0]
  exact (residue_eq_zero_iff_valuation_lt_one _).mpr (hfE_lt _ hltE)

private theorem linearIndependent_residueOfValOne_of_lift
    {ι E N : Type*} [Field E] [Field N] [Algebra E N]
    [ValuativeRel E] [ValuativeRel N] [ValuativeExtension E N]
    {b : ι → 𝓀[N]} (hb : LinearIndependent 𝓀[E] b)
    {u_sub : ι → 𝒪[N]} (hu_sub : ∀ j, IsLocalRing.residue 𝒪[N] (u_sub j) = b j)
    (hu : ∀ j, valuation N (u_sub j : N) = 1) :
    LinearIndependent 𝓀[E] (fun j ↦ residueOfValOne (hu j)) := by
  have h_eq : (fun j ↦ residueOfValOne (hu j)) = b := by
    funext j
    simp only [residueOfValOne]
    rw [show (⟨(u_sub j : N), _⟩ : 𝒪[N]) = u_sub j by ext; rfl, hu_sub j]
  rwa [h_eq]

omit [ValuativeRel K] in
private theorem isPurelyInseparable_of_le_intermediate
    {B L : IntermediateField K K̃} (hBL : B ≤ L)
    (hpi : IsPurelyInseparable K L) :
    IsPurelyInseparable K B := by
  have : IsPurelyInseparable K L := hpi
  have : ExpChar B (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K B).injective (ringExpChar K)
  rw [isPurelyInseparable_iff_pow_mem K (ringExpChar K)]
  intro x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) (⟨x.1, hBL x.2⟩ : L)
  exact ⟨n, y, Subtype.ext (congrArg (fun z : L ↦ (z : K̃)) hy)⟩

omit [ValuativeRel K] in
private theorem isPurelyInseparable_extendScalars_of_le
    {A B L : IntermediateField K K̃} (hAB : A ≤ B) (hBL : B ≤ L)
    (hpi : IsPurelyInseparable K L) :
    IsPurelyInseparable A (IntermediateField.extendScalars hAB) := by
  have : IsPurelyInseparable K L := hpi
  have : ExpChar A (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap K A).injective (ringExpChar K)
  have : ExpChar (IntermediateField.extendScalars hAB) (ringExpChar K) :=
    expChar_of_injective_algebraMap (algebraMap A _).injective (ringExpChar K)
  rw [isPurelyInseparable_iff_pow_mem A (ringExpChar K)]
  intro x
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) (⟨x.1, hBL x.2⟩ : L)
  exact ⟨n, ⟨algebraMap K K̃ y, A.algebraMap_mem y⟩,
    Subtype.ext (congrArg (fun z : L ↦ (z : K̃)) hy)⟩

private theorem ramificationIdx_le_of_finite_approx
    {E E1 F : IntermediateField K K̃} [FiniteDimensional K F] (hE1E : E1 ≤ E) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel E
    letI := intermediateValuativeRel E1
    let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    let N1 := IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
    letI := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
    letI := extendScalarsValuativeRel (le_sup_left : E1 ≤ E1 ⊔ F)
    haveI := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
    haveI := valuativeExtension_extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
    ∀ (z : Fin (ramificationIdx E N) → N),
      (∀ i, z i ≠ 0) →
      (∀ i j, i ≠ j → ∀ c : E, c ≠ 0 →
        valuation N (z i) ≠ valuation N (algebraMap E N c) * valuation N (z j)) →
      (∀ i, (z i : K̃) ∈ (E1 ⊔ F : IntermediateField K K̃)) →
      ramificationIdx E N ≤ ramificationIdx E1 N1 := by
  let := algebraicClosureValuativeRel K; let := intermediateValuativeRel E
  let := intermediateValuativeRel E1; let := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
  let := extendScalarsValuativeRel (le_sup_left : E1 ≤ E1 ⊔ F); intro N N1 z hz0 hz_dist hz_mem
  have := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
  have := valuativeExtension_extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
  have : ValuativeExtension N K̃ := ValuativeExtension.of_comap _ _
  have : ValuativeExtension N1 K̃ := ValuativeExtension.of_comap _ _
  have : FiniteDimensional E1 N1 := finiteDimensional_extendScalars_sup_left E1 F
  let z1 : Fin (ramificationIdx E N) → N1 := fun i ↦ ⟨(z i : K̃), hz_mem i⟩
  have hz1_nz : ∀ i, z1 i ≠ 0 := fun i h0 ↦
    hz0 i (Subtype.ext (congrArg (fun x : N1 ↦ (x : K̃)) h0))
  let φ : Fin (ramificationIdx E N) → valueGroupQuotient E1 N1 := fun i ↦
    QuotientGroup.mk (Units.mk0 (valuation N1 (z1 i)) ((valuation N1).ne_zero_iff.mpr (hz1_nz i)))
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    by_contra hne
    obtain ⟨c1, hc1⟩ :=
      (valueGroupQuotient_eq_iff (F := E1) (E := N1) (hz1_nz i) (hz1_nz j)).mp hij
    have hc1_nz : c1 ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, map_zero, zero_mul] at hc1
      exact ((valuation N1).ne_zero_iff.mpr (hz1_nz i)) hc1
    let c : E := ⟨(c1 : K̃), hE1E c1.2⟩
    have hc_nz : c ≠ 0 := fun h0 ↦ hc1_nz (Subtype.ext (congrArg (fun x : E ↦ (x : K̃)) h0))
    have hK_eq :
        valuation K̃ (z i : K̃) = valuation K̃ (c : K̃) * valuation K̃ (z j : K̃) := by
      have h1 := congrArg (mapValueGroupWithZero N1 K̃) hc1
      rw [map_mul, mapValueGroupWithZero_valuation (A := N1) (B := K̃),
        mapValueGroupWithZero_valuation (A := N1) (B := K̃),
        mapValueGroupWithZero_valuation (A := E1) (B := N1),
        mapValueGroupWithZero_valuation (A := N1) (B := K̃)] at h1
      exact h1
    have hN_eq : valuation N (z i) = valuation N (algebraMap E N c) * valuation N (z j) := by
      apply (mapValueGroupWithZero_strictMono (A := N) (B := K̃)).injective
      rw [map_mul, mapValueGroupWithZero_valuation (A := N) (B := K̃),
        mapValueGroupWithZero_valuation (A := N) (B := K̃),
        mapValueGroupWithZero_valuation (A := N) (B := K̃)]
      exact hK_eq
    exact hz_dist i j hne c hc_nz hN_eq
  have : Finite (valueGroupQuotient E1 N1) := finite_valueGroup_quotient (K := E1) (L := N1)
  have : Fintype (valueGroupQuotient E1 N1) := Fintype.ofFinite _
  have hcard := Fintype.card_le_of_injective φ hφ_inj; rw [Fintype.card_fin] at hcard
  rwa [show Fintype.card (valueGroupQuotient E1 N1) = ramificationIdx E1 N1 by
    rw [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]] at hcard

private theorem inertiaDeg_le_of_finite_approx
    {E E1 F : IntermediateField K K̃} [FiniteDimensional K F] (hE1E : E1 ≤ E) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel E
    letI := intermediateValuativeRel E1
    let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
    let N1 := IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
    letI := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
    letI := extendScalarsValuativeRel (le_sup_left : E1 ≤ E1 ⊔ F)
    haveI := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
    haveI := valuativeExtension_extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
    ∀ (u : Fin (Module.finrank 𝓀[E] 𝓀[N]) → N) (hu : ∀ j, valuation N (u j) = 1),
      LinearIndependent 𝓀[E] (fun j ↦ residueOfValOne (hu j)) →
      (∀ j, (u j : K̃) ∈ (E1 ⊔ F : IntermediateField K K̃)) →
      inertiaDeg E N ≤ inertiaDeg E1 N1 := by
  let := algebraicClosureValuativeRel K; let := intermediateValuativeRel E
  let := intermediateValuativeRel E1; let := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
  let := extendScalarsValuativeRel (le_sup_left : E1 ≤ E1 ⊔ F); intro N N1 u hu hli_E hu_mem
  have := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
  have := valuativeExtension_extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
  have : ValuativeExtension N K̃ := ValuativeExtension.of_comap _ _
  have : ValuativeExtension N1 K̃ := ValuativeExtension.of_comap _ _
  have : ValuativeExtension E1 K̃ := ValuativeExtension.of_comap _ _
  have : ValuativeExtension E K̃ := ValuativeExtension.of_comap _ _
  have : FiniteDimensional E1 N1 := finiteDimensional_extendScalars_sup_left E1 F
  let u1 : Fin (Module.finrank 𝓀[E] 𝓀[N]) → N1 := fun j ↦ ⟨(u j : K̃), hu_mem j⟩
  have hu1 : ∀ j, valuation N1 (u1 j) = 1 := by
    intro j
    apply (mapValueGroupWithZero_strictMono (A := N1) (B := K̃)).injective
    rw [map_one, mapValueGroupWithZero_valuation (A := N1) (B := K̃)]
    have hN := mapValueGroupWithZero_valuation (A := N) (B := K̃) (u j)
    rw [hu j, map_one] at hN; exact hN.symm
  let fE : E1 →+* E :=
    { toFun := fun x ↦ ⟨x.1, hE1E x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let fN : N1 →+* N :=
    { toFun := fun x ↦ ⟨x.1, (sup_le_sup_right hE1E F) x.2⟩, map_one' := rfl,
      map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hli_res : LinearIndependent 𝓀[E1] (fun j ↦ residueOfValOne (hu1 j)) :=
    linearIndependent_residueOfValOne_transfer fE fN (fun _ ↦ rfl)
      (fun _ hx ↦ (mapValueGroupWithZero_strictMono (A := E) (B := K̃)).le_iff_le.mp <| by
        rw [map_one, mapValueGroupWithZero_valuation (A := E) (B := K̃)]
        have h := (mapValueGroupWithZero_strictMono (A := E1) (B := K̃)).monotone hx
        rwa [map_one, mapValueGroupWithZero_valuation (A := E1) (B := K̃)] at h)
      (fun _ hx ↦ (mapValueGroupWithZero_strictMono (A := E1) (B := K̃)).lt_iff_lt.mp <| by
        rw [map_one, mapValueGroupWithZero_valuation (A := E1) (B := K̃)]
        have h := (mapValueGroupWithZero_strictMono (A := E) (B := K̃)) hx
        rwa [map_one, mapValueGroupWithZero_valuation (A := E) (B := K̃)] at h)
      (fun _ hx ↦ (mapValueGroupWithZero_strictMono (A := N) (B := K̃)).lt_iff_lt.mp <| by
        rw [map_one, mapValueGroupWithZero_valuation (A := N) (B := K̃)]
        have h := (mapValueGroupWithZero_strictMono (A := N1) (B := K̃)) hx
        rwa [map_one, mapValueGroupWithZero_valuation (A := N1) (B := K̃)] at h)
      hu1 hu (fun _ ↦ Subtype.ext rfl) hli_E
  have : Module.Finite 𝓀[E1] 𝓀[N1] := finite_residueField_extension (K := E1) (L := N1)
  simpa [inertiaDeg] using hli_res.fintype_card_le_finrank

/-- Infinite-tower transitivity of defectlessness for purely inseparable
intermediate fields (Kuhlmann, Lemma 14.1). -/
theorem isDefectlessInFiniteSubextensions_of_tower
    {E L : IntermediateField K K̃} (hEL : E ≤ L)
    (hpi : IsPurelyInseparable K L)
    (hE : IsDefectlessInFiniteSubextensions E)
    (hOver : IsDefectlessOverFinite E L hEL) :
    IsDefectlessInFiniteSubextensions L := by
  classical
  intro F hF_fin hFL
  let := algebraicClosureValuativeRel K; have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel E
  let N := IntermediateField.extendScalars (le_sup_left : E ≤ E ⊔ F)
  let := extendScalarsValuativeRel (le_sup_left : E ≤ E ⊔ F)
  have := valuativeExtension_extendScalars (le_sup_left : E ≤ E ⊔ F)
  have : FiniteDimensional E N := finiteDimensional_extendScalars_sup_left E F
  obtain ⟨E0, hE0_fin, hE0E, hdeg0⟩ := exists_finite_le_finrank_sup_eq E F
  have : FiniteDimensional K E0 := hE0_fin
  obtain ⟨z, hz0, hz_dist⟩ := exists_valueGroup_representatives E F
  have : Module.Finite 𝓀[E] 𝓀[N] := finite_residueField_extension (K := E) (L := N)
  let bres := Module.finBasis 𝓀[E] 𝓀[N]
  obtain ⟨u_sub, hu_sub⟩ := exists_residue_lift (L := N) bres
  let u : Fin (Module.finrank 𝓀[E] 𝓀[N]) → N := fun j ↦ (u_sub j : N)
  have hu : ∀ j, valuation N (u j) = 1 := fun j ↦
    val_eq_one_of_residue_ne_zero (by rw [hu_sub]; exact bres.linearIndependent.ne_zero j)
  let se : Finset (E ⊔ F : _) := Finset.univ.image fun i ↦ ⟨(z i : K̃), (z i).2⟩
  let sf : Finset (E ⊔ F : _) := Finset.univ.image fun j ↦ ⟨(u j : K̃), (u j).2⟩
  obtain ⟨E1, hE1_fin, hE0E1, hE1E, hs⟩ :=
    exists_finite_approx_containing E F E0 hE0E (se ∪ sf)
  have : FiniteDimensional K E1 := hE1_fin
  let := intermediateValuativeRel E1
  let N1 := IntermediateField.extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
  let := extendScalarsValuativeRel (le_sup_left : E1 ≤ E1 ⊔ F)
  have := valuativeExtension_extendScalars (le_sup_left : E1 ≤ E1 ⊔ F)
  have : FiniteDimensional E1 N1 := finiteDimensional_extendScalars_sup_left E1 F
  have : FiniteDimensional E0 (IntermediateField.extendScalars (le_sup_left : E0 ≤ E0 ⊔ F)) :=
    finiteDimensional_extendScalars_sup_left E0 F
  have hdeg1 : Module.finrank E1 N1 = Module.finrank E N :=
    finrank_extendScalars_sup_eq_of_le hE0E1 hE1E hdeg0
  have he_le : ramificationIdx E N ≤ ramificationIdx E1 N1 :=
    ramificationIdx_le_of_finite_approx hE1E z hz0 hz_dist fun i ↦
      hs ⟨(z i : K̃), (z i).2⟩
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hli_E : LinearIndependent 𝓀[E] (fun j ↦ residueOfValOne (hu j)) :=
    linearIndependent_residueOfValOne_of_lift bres.linearIndependent hu_sub hu
  have hf_le : inertiaDeg E N ≤ inertiaDeg E1 N1 :=
    inertiaDeg_le_of_finite_approx hE1E u hu hli_E fun j ↦
      hs ⟨(u j : K̃), (u j).2⟩
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have : IsPurelyInseparable E N :=
    isPurelyInseparable_extendScalars_of_le le_sup_left (sup_le hEL hFL) hpi
  have : IsPurelyInseparable E1 N1 :=
    isPurelyInseparable_extendScalars_of_le le_sup_left (sup_le (hE1E.trans hEL) hFL) hpi
  have : IsPurelyInseparable K E1 := isPurelyInseparable_of_le_intermediate (hE1E.trans hEL) hpi
  have hdefN : IsDefectlessIn E N := hOver (E ⊔ F) le_sup_left (sup_le hEL hFL) ‹_›
  have hefN : ramificationIdx E N * inertiaDeg E N = Module.finrank E N :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := E) (L := N)).mp hdefN
  have hdefN1 : IsDefectlessIn E1 N1 := by
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := E1) (L := N1)]
    refine le_antisymm (ramificationIdx_mul_inertiaDeg_le_finrank (K := E1) (L := N1)) ?_
    rw [hdeg1, ← hefN]
    exact Nat.mul_le_mul he_le hf_le
  have hdefE1 : IsDefectlessIn K E1 := hE E1 hE1E
  have : FiniteDimensional K N1 := FiniteDimensional.trans K E1 N1
  let w0 : extensions K E1 := ⟨intermediateValuativeRel E1, valuativeExtension_intermediate E1⟩
  have hdef_KN1 : IsDefectlessIn K N1 :=
    IsDefectlessIn.trans K E1 N1 hdefE1 fun w ↦ by
      have hw : w = w0 := Subsingleton.elim w w0; subst hw; exact hdefN1
  let eN1 : N1 ≃ₐ[K] (E1 ⊔ F : IntermediateField K K̃) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K (E1 ⊔ F : IntermediateField K K̃) :=
    eN1.toLinearEquiv.finiteDimensional
  have hdef_sup : IsDefectlessIn K (E1 ⊔ F : IntermediateField K K̃) :=
    (isDefectlessIn_congr eN1).mp hdef_KN1
  let M_F := IntermediateField.extendScalars (le_sup_right : F ≤ E1 ⊔ F)
  let eMF : M_F ≃ₐ[K] (E1 ⊔ F : IntermediateField K K̃) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K M_F := eMF.symm.toLinearEquiv.finiteDimensional
  exact IsDefectlessIn.of_tower K F M_F ((isDefectlessIn_congr eMF).mpr hdef_sup)

/-- By induction on `n`, every finite layer between `K^{1/p^n}` and `K^{1/p^{n+1}}` is defectless
when `(K^{1/p} | K, v)` is defectless (Kuhlmann, Lemma 14.1). -/
theorem isDefectlessOverFinite_pthRootIterate
    (h : IsDefectlessInPthRootField (K := K) (p := p)) (n : ℕ) :
    IsDefectlessOverFinite (pthRootIterate (K := K) (p := p) n)
      (pthRootIterate (K := K) (p := p) (n + 1))
      (pthRootIterate_le_succ (K := K) (p := p) n) := by
  induction n with
  | zero =>
    let := algebraicClosureValuativeRel K
    have := algebraicClosureValuativeExtension K
    let := intermediateValuativeRel (pthRootIterate (K := K) (p := p) 0)
    intro M h0M hM1 hfin
    let := extendScalarsValuativeRel h0M; have := valuativeExtension_extendScalars h0M
    let := intermediateValuativeRel M; have := valuativeExtension_intermediate M
    let M0 := IntermediateField.extendScalars h0M
    have : FiniteDimensional (pthRootIterate (K := K) (p := p) 0) M0 := hfin
    have : FiniteDimensional K (pthRootIterate (K := K) (p := p) 0) :=
      (IntermediateField.equivOfEq
        (pthRootIterate_zero (K := K) (p := p))).symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional K M0 :=
      FiniteDimensional.trans K (pthRootIterate (K := K) (p := p) 0) M0
    let eM0 : M0 ≃ₐ[K] M :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K M := eM0.toLinearEquiv.finiteDimensional
    have : IsPurelyInseparable K M := isPurelyInseparable_of_le_pthRootIterate M hM1
    have : IsPurelyInseparable (pthRootIterate (K := K) (p := p) 0) M0 :=
      isPurelyInseparable_extendScalars_pthRootIterate h0M hM1
    let eA : K ≃+* pthRootIterate (K := K) (p := p) 0 :=
      (IntermediateField.botEquiv K K̃).symm.toRingEquiv.trans
        (IntermediateField.equivOfEq
          (pthRootIterate_zero (K := K) (p := p)).symm).toRingEquiv
    let eB : M ≃+* M0 := extendScalarsRingEquiv h0M
    have hvA : ∀ x y : K, eA x ≤ᵥ eA y ↔ x ≤ᵥ y := fun x y ↦ by
      rw [ValuativeRel.comap_vle_iff]; exact ValuativeExtension.vle_iff_vle x y
    have hvB : ∀ x y : M, eB x ≤ᵥ eB y ↔ x ≤ᵥ y := extendScalarsRingEquiv_vle h0M
    have he : ramificationIdx K M = ramificationIdx (pthRootIterate (K := K) (p := p) 0) M0 :=
      ramificationIdx_eq_of_ringEquiv eA eB hvA hvB (fun _ ↦ Subtype.ext rfl)
    have hf : inertiaDeg K M = inertiaDeg (pthRootIterate (K := K) (p := p) 0) M0 :=
      Algebra.finrank_eq_of_equiv_equiv
        (AbsoluteIntersection.residueFieldEquivOfRingEquiv eA hvA)
        (AbsoluteIntersection.residueFieldEquivOfRingEquiv eB hvB)
        (AbsoluteIntersection.residueFieldEquivOfRingEquiv_comp eA eB hvA hvB
          (fun _ ↦ Subtype.ext rfl))
    have hdeg : Module.finrank K M = Module.finrank (pthRootIterate (K := K) (p := p) 0) M0 :=
      Algebra.finrank_eq_of_equiv_equiv eA eB (RingHom.ext fun _ ↦ Subtype.ext rfl)
    have hdefM : IsDefectlessIn K M := h.isDefectlessIn_of_le_pthRootIterate_one M hM1
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := pthRootIterate (K := K) (p := p) 0) (L := M0), ← he, ← hf, ← hdeg]
    exact (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := K) (L := M)).mp hdefM
  | succ n ih =>
    let := algebraicClosureValuativeRel K
    let F := pthRootIterate (K := K) (p := p) (n + 1)
    let := intermediateValuativeRel F
    intro M hFM hM2 hfin
    let M0 := IntermediateField.extendScalars hFM
    let := extendScalarsValuativeRel hFM
    have := valuativeExtension_extendScalars hFM
    have : FiniteDimensional F M0 := hfin
    have : IsPurelyInseparable F M0 := isPurelyInseparable_extendScalars_pthRootIterate hFM hM2
    let Fφ := frobeniusImageSubfield (p := p) F
    let Mφ := frobeniusImageOver (p := p) hFM
    let := subfieldValuativeRel Fφ
    let := frobeniusImageOverValuativeRel (p := p) hFM
    have := valuativeExtension_frobeniusImageOver hFM
    have : IsPurelyInseparable Fφ Mφ := by
      have : CharP K̃ p := charP_algebraicClosure (K := K) (p := p)
      have : ExpChar Mφ p := expChar_of_injective_algebraMap (algebraMap Fφ Mφ).injective p
      rw [isPurelyInseparable_iff_pow_mem Fφ p]
      intro y
      have hy : (y : K̃) ∈ frobeniusImageSubfield (p := p) M := by
        have hy' : (y : K̃) ∈ Mφ := y.2
        change (y : K̃) ∈ Subfield.extendScalars _ at hy'
        rw [Subfield.mem_extendScalars] at hy'
        exact hy'
      obtain ⟨_, hxM, hxy⟩ := (mem_frobeniusImageSubfield (p := p)).mp hy
      have hy1 : (y : K̃) ∈ pthRootIterate (K := K) (p := p) (n + 1) := by
        rw [← hxy]; exact pow_mem_pthRootIterate_of_mem_succ (hM2 hxM)
      have hyp : (y : K̃) ^ p ∈ Fφ :=
        (SetLike.ext_iff.mp
          (frobeniusImageSubfield_pthRootIterate (K := K) (p := p) n) _).mpr
          (pow_mem_pthRootIterate_of_mem_succ hy1)
      exact ⟨1, ⟨(y : K̃) ^ p, hyp⟩, Subtype.ext (by simp; rfl)⟩
    rw [isDefectlessIn_iff_frobeniusImageOver (p := p) hFM]
    let Fn := pthRootIterate (K := K) (p := p) n
    let Limg := frobeniusLayerImage (p := p) n hFM
    let := intermediateValuativeRel Fn
    let := frobeniusLayerImageValuativeRel (p := p) hFM
    have := valuativeExtension_frobeniusLayerImage (p := p) hFM
    have : FiniteDimensional Fn Limg := finiteDimensional_frobeniusLayerImage hFM
    have : IsPurelyInseparable Fn Limg := isPurelyInseparable_frobeniusLayerImage hFM hM2
    have : FiniteDimensional Fφ Mφ := (finrank_frobeniusImageOver hFM).1
    let M' : IntermediateField K K̃ :=
      { Limg.toSubfield with algebraMap_mem' := fun c ↦ Limg.algebraMap_mem (algebraMap K Fn c) }
    have hFnM' : Fn ≤ M' := fun x hx ↦ Limg.algebraMap_mem ⟨x, hx⟩
    have hM'1 : M' ≤ pthRootIterate (K := K) (p := p) (n + 1) :=
      fun _ hy ↦ frobeniusLayerImage_le_pthRootIterate hFM hM2 hy
    let eLayer : IntermediateField.extendScalars hFnM' ≃ₐ[Fn] Limg :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional Fn (IntermediateField.extendScalars hFnM') :=
      eLayer.symm.toLinearEquiv.finiteDimensional
    have hdef_img : IsDefectlessIn Fn Limg :=
      (isDefectlessIn_congr eLayer).mp (ih M' hFnM' hM'1 ‹_›)
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := Fφ) (L := Mφ),
      ← ramificationIdx_frobeniusLayerImage_eq (p := p) hFM,
      ← inertiaDeg_frobeniusLayerImage_eq (p := p) hFM,
      ← finrank_frobeniusLayerImage_eq (p := p) hFM]
    exact (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
      (K := Fn) (L := Limg)).mp hdef_img

/-- Every finite subextension of `K^{1/p^n} / K` is defectless when
`(K^{1/p} | K, v)` is defectless (Kuhlmann, Lemma 14.1). -/
theorem isDefectlessInFiniteSubextensions_pthRootIterate
    (h : IsDefectlessInPthRootField (K := K) (p := p)) (n : ℕ) :
    IsDefectlessInFiniteSubextensions (pthRootIterate (K := K) (p := p) n) := by
  induction n with
  | zero =>
    intro F _ hF0
    rw [pthRootIterate_zero] at hF0
    exact isDefectlessIn_of_intermediateField_finrank_eq_one F
      (IntermediateField.finrank_eq_one_iff.mpr (le_antisymm hF0 bot_le))
  | succ n ih =>
    exact isDefectlessInFiniteSubextensions_of_tower
      (pthRootIterate_le_succ (K := K) (p := p) n)
      (isPurelyInseparable_pthRootIterate (K := K) (p := p) (n + 1))
      ih (isDefectlessOverFinite_pthRootIterate h n)

/-- Converse of Kuhlmann, Lemma 14.1: defectlessness of `(K^{1/p} | K, v)`
implies that `(K, v)` is inseparably defectless. -/
theorem IsDefectlessInPthRootField.isInseparablyDefectless
    (h : IsDefectlessInPthRootField (K := K) (p := p)) :
    IsInseparablyDefectless K := by
  intro L _ hpi
  have : IsPurelyInseparable K L := hpi
  obtain ⟨n, hn⟩ := exists_le_pthRootIterate_of_purelyInseparable (K := K) (p := p) L
  exact isDefectlessInFiniteSubextensions_pthRootIterate h n L hn

/-- **Kuhlmann, Lemma 14.1** (first equivalence): `(K, v)` is inseparably
defectless iff `(K^{1/p} | K, v)` is defectless. -/
theorem isInseparablyDefectless_iff_isDefectlessInPthRootField :
    IsInseparablyDefectless K ↔ IsDefectlessInPthRootField (K := K) (p := p) :=
  ⟨fun h ↦ h.isDefectlessInPthRootField, fun h ↦ h.isInseparablyDefectless⟩

/-- **Kuhlmann, Lemma 14.1** (second equivalence): `(K, v)` is inseparably
defectless iff `(K | K^p, v)` is defectless. -/
theorem isInseparablyDefectless_iff_isDefectlessOverPthPowers :
    IsInseparablyDefectless K ↔ IsDefectlessOverPthPowers (K := K) (p := p) :=
  isInseparablyDefectless_iff_isDefectlessInPthRootField.trans
    isDefectlessInPthRootField_iff_overPthPowers

end ValuativeRel
