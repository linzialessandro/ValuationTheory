/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.InertiaField

/-!
# Degree and ramification index inside the inertia field (Kuhlmann, Theorem 7.13)

This file completes the formalization of **Kuhlmann, Theorem 7.13** by proving that for any
normal algebraic extension of valued fields `(L/K, v)` (of arbitrary degree, rank, and
characteristic) and any finite subextension `K₁ / K₀` between the decomposition field `Z`
and the inertia field `T` (`Z ≤ K₀ ≤ K₁ ≤ T`):

* `ValuativeExtension.finrank_eq_inertiaDeg_of_le_inertiaField` :
  `Module.finrank K₀ K₁ = ValuativeExtension.inertiaDeg K₀ K₁`.
* `ValuativeExtension.ramificationIdx_eq_one_of_le_inertiaField` :
  `ValuativeExtension.ramificationIdx K₀ K₁ = 1`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.4, Theorem 7.13.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section InertiaDegree

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel L]

private theorem inertiaDeg_eq_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y)
    (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y) :
    inertiaDeg A B = inertiaDeg A' B' := by
  let eOA : 𝒪[A] ≃+* 𝒪[A'] :=
    { toFun := fun x ↦ ⟨eA x.1, by
        change ValuativeRel.valuation A' (eA x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A'), ← (ValuativeRel.valuation A').vle_iff_le,
          ← map_one eA, hvA, (ValuativeRel.valuation A).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eA.symm x.1, by
        change ValuativeRel.valuation A (eA.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← hvA, map_one, eA.apply_symm_apply, (ValuativeRel.valuation A').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eA.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eA.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eA _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eA _ _) }
  let eOB : 𝒪[B] ≃+* 𝒪[B'] :=
    { toFun := fun x ↦ ⟨eB x.1, by
        change ValuativeRel.valuation B' (eB x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B'), ← (ValuativeRel.valuation B').vle_iff_le,
          ← map_one eB, hvB, (ValuativeRel.valuation B).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eB.symm x.1, by
        change ValuativeRel.valuation B (eB.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B), ← (ValuativeRel.valuation B).vle_iff_le,
          ← hvB, map_one, eB.apply_symm_apply, (ValuativeRel.valuation B').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eB.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eB.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eB _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eB _ _) }
  have : IsLocalHom eOA.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eOA.symm.toRingHom⟩
  have : IsLocalHom eOB.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eOB.symm.toRingHom⟩
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv eOA) (IsLocalRing.ResidueField.mapEquiv eOB) ?_
  ext ζ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  change algebraMap 𝓀[A'] 𝓀[B']
      (IsLocalRing.ResidueField.map eOA.toRingHom (IsLocalRing.residue 𝒪[A] a)) =
    IsLocalRing.ResidueField.map eOB.toRingHom
      (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] a))
  rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue]
  congr 1
  exact Subtype.ext (hcomm a.1).symm

private theorem exists_finite_normal_sup_le_inertiaField
    {K₀ K₁ : IntermediateField K L}
    (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀K₁ : K₀ ≤ K₁) (hK₁T : K₁ ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀K₁)] :
    ∃ (E : IntermediateField K L) (hK₀E : K₀ ≤ E),
      K₁ ≤ E ∧ E ≤ ValuativeRel.inertiaField K (L := L) ∧
      FiniteDimensional K₀ (IntermediateField.extendScalars hK₀E) ∧
      Normal K₀ (IntermediateField.extendScalars hK₀E) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let TK₀ : IntermediateField K₀ L := IntermediateField.extendScalars (hK₀K₁.trans hK₁T)
  let K₁₀ : IntermediateField K₀ L := IntermediateField.extendScalars hK₀K₁
  let E₀ : IntermediateField K₀ L := IntermediateField.normalClosure K₀ K₁₀ L
  have hfinE₀ : FiniteDimensional K₀ E₀ := normalClosure.is_finiteDimensional K₀ K₁₀ L
  have hnormE₀ : Normal K₀ E₀ := normalClosure.normal K₀ K₁₀ L
  have hE₀_le_T : E₀ ≤ TK₀ := by
    change (⨆ f : K₁₀ →ₐ[K₀] L, f.fieldRange) ≤ TK₀
    refine iSup_le fun f ↦ ?_
    rintro y ⟨a, rfl⟩
    let σ : L ≃ₐ[K₀] L :=
      AlgEquiv.ofBijective (f.liftNormal L) (Normal.toIsAlgebraic.algHom_bijective _)
    have hσa : f a = σ a.1 := (AlgHom.liftNormal_commutes f L a).symm
    let σ' : K₀.fixingSubgroup := K₀.fixingSubgroupEquiv.symm σ
    have hσ'_d : σ'.1 ∈ B.decompositionSubgroup K := by
      rw [← ValuationSubring.fixingSubgroup_decompositionField B]
      exact IntermediateField.fixingSubgroup_antitone hZK₀ σ'.2
    have hB : σ'.1 • B = B := MulAction.mem_stabilizer_iff.mp hσ'_d
    have hT_map : T.map σ'.1.toAlgHom = T := by
      change (B.inertiaField K).map σ'.1.toAlgHom = B.inertiaField K
      rw [← ValuationSubring.inertiaField_smul σ'.1 B, hB]
    have hmem : σ'.1 a.1 ∈ T.map σ'.1.toAlgHom :=
      (IntermediateField.mem_map _).mpr ⟨a.1, hK₁T a.2, rfl⟩
    rw [hT_map] at hmem
    change f a ∈ T
    rw [hσa, ← congrFun (K₀.coe_fixingSubgroupEquiv_symm_apply σ) a.1]
    exact hmem
  let E : IntermediateField K L := E₀.restrictScalars K
  have hK₀E : K₀ ≤ E := fun x hx ↦ E₀.algebraMap_mem ⟨x, hx⟩
  have hK₁E : K₁ ≤ E := fun x hx ↦ IntermediateField.le_normalClosure K₁₀ hx
  have hE_eq : IntermediateField.extendScalars hK₀E = E₀ :=
    IntermediateField.ext fun _ ↦ Iff.rfl
  refine ⟨E, hK₀E, hK₁E, hE₀_le_T, ?_, ?_⟩
  · exact (IntermediateField.equivOfEq hE_eq).symm.toLinearEquiv.finiteDimensional
  · exact Normal.of_algEquiv (IntermediateField.equivOfEq hE_eq).symm

/-- **Kuhlmann, Theorem 7.13** (`[K₁ : K₀] = [𝓀[K₁] : 𝓀[K₀]]`): for every finite
subextension `K₁ / K₀` with `Z ≤ K₀ ≤ K₁ ≤ T`, the field degree equals
the inertia degree. -/
theorem finrank_eq_inertiaDeg_of_le_inertiaField
    {K₀ K₁ : IntermediateField K L}
    (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀K₁ : K₀ ≤ K₁) (hK₁T : K₁ ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀K₁)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀K₁) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀K₁) :=
      valuativeExtension_extendScalars hK₀K₁
    Module.finrank K₀ (IntermediateField.extendScalars hK₀K₁) =
      inertiaDeg K₀ (IntermediateField.extendScalars hK₀K₁) := by
  obtain ⟨E, hK₀E, hK₁E, hET, hfinE₀, hnormE₀⟩ :=
    exists_finite_normal_sup_le_inertiaField hZK₀ hK₀K₁ hK₁T
  let K₁₀ : IntermediateField K₀ L := IntermediateField.extendScalars hK₀K₁
  let E₀ : IntermediateField K₀ L := IntermediateField.extendScalars hK₀E
  let E₁ : IntermediateField K₁ L := IntermediateField.extendScalars hK₁E
  let : Algebra K₁₀ E₀ :=
    { smul := fun a b ↦ ⟨a.1 * b.1, E.mul_mem (hK₁E a.2) b.2⟩
      algebraMap :=
        { toFun := fun a ↦ ⟨a.1, hK₁E a.2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun _ _ ↦ rfl }
  have : IsScalarTower K₀ K₁₀ E₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₁₀ E₀ := FiniteDimensional.right K₀ K₁₀ E₀
  have : Normal K₁₀ E₀ := Normal.tower_top_of_normal K₀ K₁₀ E₀
  let eK₁ : K₁₀ ≃+* K₁ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eE₁ : E₀ ≃+* E₁ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hfin1 : Module.finrank K₁₀ E₀ = Module.finrank K₁ E₁ :=
    Algebra.finrank_eq_of_equiv_equiv eK₁ eE₁ rfl
  have hfinE₁ : FiniteDimensional K₁ E₁ :=
    Module.finite_of_finrank_pos (hfin1 ▸ Module.finrank_pos)
  have hnormE₁ : Normal K₁ E₁ := by
    refine ⟨fun x ↦ ?_⟩
    have hx_split := (inferInstance : Normal K₁₀ E₀).splits (eE₁.symm x)
    have hcomm : (algebraMap K₁ E₁).comp eK₁.toRingHom =
        eE₁.toRingHom.comp (algebraMap K₁₀ E₀) := RingHom.ext fun _ ↦ rfl
    have hmin : (minpoly K₁₀ (eE₁.symm x)).map eK₁.toRingHom = minpoly K₁ x := by
      apply minpoly.eq_of_irreducible_of_monic
      · have hirr := minpoly.irreducible
          (Algebra.IsAlgebraic.isAlgebraic (R := K₁₀) (eE₁.symm x)).isIntegral
        exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eK₁).toMulEquiv).mpr hirr
      · rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]
        have hx_eq : x = eE₁.toRingHom (eE₁.symm x) := (eE₁.apply_symm_apply x).symm
        nth_rw 1 [hx_eq]
        rw [← Polynomial.hom_eval₂]
        change eE₁ (Polynomial.aeval (eE₁.symm x) (minpoly K₁₀ (eE₁.symm x))) = 0
        rw [minpoly.aeval, map_zero]
      · exact (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic _).isIntegral).map _
    rw [← hmin, Polynomial.map_map, hcomm, ← Polynomial.map_map]
    exact hx_split.map eE₁.toRingHom
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap K₁₀ L)
  let := ValuativeRel.comap (algebraMap K₁ L)
  let := ValuativeRel.comap (algebraMap E₀ L)
  let := ValuativeRel.comap (algebraMap E₁ L)
  have : ValuativeExtension K₀ K₁₀ := valuativeExtension_extendScalars hK₀K₁
  have : ValuativeExtension K₀ E₀ := valuativeExtension_extendScalars hK₀E
  have : ValuativeExtension K₁ E₁ := valuativeExtension_extendScalars hK₁E
  have : ValuativeExtension K₁₀ E₀ := ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  have hdeg0 : Module.finrank K₀ E₀ = inertiaDeg K₀ E₀ :=
    finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField hZK₀ hK₀E hET
  have hdeg1 : Module.finrank K₁ E₁ = inertiaDeg K₁ E₁ :=
    finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField (hZK₀.trans hK₀K₁) hK₁E hET
  have hf1 : inertiaDeg K₁₀ E₀ = inertiaDeg K₁ E₁ :=
    inertiaDeg_eq_of_ringEquiv eK₁ eE₁ (fun _ ↦ rfl)
      (fun _ _ ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        rfl)
      (fun _ _ ↦ by
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        rfl)
  have hmul_deg :
      Module.finrank K₀ K₁₀ * Module.finrank K₁₀ E₀ = Module.finrank K₀ E₀ :=
    Module.finrank_mul_finrank K₀ K₁₀ E₀
  have hmul_f : inertiaDeg K₀ K₁₀ * inertiaDeg K₁₀ E₀ = inertiaDeg K₀ E₀ :=
    inertiaDeg_mul_inertiaDeg (K := K₀) (F := K₁₀) (L := E₀)
  have hpos : 0 < inertiaDeg K₁₀ E₀ := inertiaDeg_pos (K := K₁₀) (L := E₀)
  rw [hfin1, hdeg1, ← hf1] at hmul_deg
  rw [hdeg0, ← hmul_f] at hmul_deg
  exact Nat.eq_of_mul_eq_mul_right hpos hmul_deg

/-- **Kuhlmann, Theorem 7.13** (`e(K₁ / K₀) = 1`): for every finite subextension `K₁ / K₀`
with `Z ≤ K₀ ≤ K₁ ≤ T`, the ramification index is `1`. -/
theorem ramificationIdx_eq_one_of_le_inertiaField
    {K₀ K₁ : IntermediateField K L}
    (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀K₁ : K₀ ≤ K₁) (hK₁T : K₁ ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀K₁)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀K₁) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀K₁) :=
      valuativeExtension_extendScalars hK₀K₁
    ramificationIdx K₀ (IntermediateField.extendScalars hK₀K₁) = 1 := by
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀K₁) L)
  have : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀K₁) :=
    valuativeExtension_extendScalars hK₀K₁
  have hdeg := finrank_eq_inertiaDeg_of_le_inertiaField hZK₀ hK₀K₁ hK₁T
  have hfund := ramificationIdx_mul_inertiaDeg_le_finrank
    (K := K₀) (L := IntermediateField.extendScalars hK₀K₁)
  have he_ge := one_le_ramificationIdx (K := K₀) (L := IntermediateField.extendScalars hK₀K₁)
  have hf_pos := inertiaDeg_pos (K := K₀) (L := IntermediateField.extendScalars hK₀K₁)
  nlinarith

end InertiaDegree

end ValuativeExtension
