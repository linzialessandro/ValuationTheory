/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.DecompositionField

/-!
# Further properties of the decomposition field

This file continues `ValuationTheory.Henselian.DecompositionField` with the remaining parts
of Kuhlmann's Lemma 7.9 and Lemma 7.10, in both valuation-subring and `ValuativeRel` form:

* **Lemma 7.9(e)**: when the decomposition field `Z` is finite over `K`, the number of extensions
  of the valuation from `K` to `L` equals `[Z : K]`.
* **Lemma 7.9(f)** (strengthened): any `K`-algebra homomorphism `φ : Z →ₐ[K] L` pulling `ι • B`
  back to `B|_Z` coincides with `ι` on `Z`.
* **Lemma 7.10**: for a normal intermediate field `E` of `L/K`, restriction maps the decomposition
  subgroup of `L/K` onto that of `E/K`, and `Z ⊓ E` is the decomposition field of `E/K`.

## Main results

* `ValuationSubring.natCard_lyingOver_eq_finrank_decompositionField`,
  `ValuativeRel.natCard_extensions_eq_finrank_decompositionField` (Kuhlmann, Lemma 7.9(e)).
* `ValuationSubring.algHom_eq_of_comap_eq_smul`,
  `ValuativeRel.algHom_eq_of_comap_eq_smul` (Kuhlmann, Lemma 7.9(f)).
* `ValuationSubring.map_restrictNormalHom_decompositionSubgroup`,
  `ValuationSubring.decompositionField_inf_eq_lift`,
  `ValuativeRel.decompositionField_inf_eq_lift` (Kuhlmann, Lemma 7.10).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.3, Lemmas 7.9(e)–(f) and 7.10.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Lemma 7.9(e)**: if the decomposition field `Z` is finite over `K`, then the number
of valuation subrings of `L` lying over `A` equals `[Z : K]`. -/
theorem natCard_lyingOver_eq_finrank_decompositionField {A : ValuationSubring K}
    {B : ValuationSubring L} (hB : B ∈ A.lyingOver L)
    [FiniteDimensional K (B.decompositionField K)] :
    Nat.card (A.lyingOver L) = Module.finrank K (B.decompositionField K) := by
  let Z := B.decompositionField K
  let b : A.lyingOver L := ⟨B, hB⟩
  have hcard_orb : Nat.card (A.lyingOver L) = (B.decompositionSubgroup K).index := by
    have horb : MulAction.orbit (L ≃ₐ[K] L) b = Set.univ :=
      Set.eq_univ_of_forall fun c ↦ MulAction.exists_smul_eq (L ≃ₐ[K] L) b c
    calc Nat.card (A.lyingOver L)
        = Nat.card (Set.univ : Set (A.lyingOver L)) := (Nat.card_congr (Equiv.Set.univ _)).symm
      _ = Nat.card (MulAction.orbit (L ≃ₐ[K] L) b) := by rw [horb]
      _ = Nat.card ((L ≃ₐ[K] L) ⧸ MulAction.stabilizer (L ≃ₐ[K] L) b) :=
          Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (L ≃ₐ[K] L) b)
      _ = (B.decompositionSubgroup K).index := by rw [stabilizer_lyingOver b, Subgroup.index]
  rw [hcard_orb, ← fixingSubgroup_decompositionField B]
  let N : IntermediateField K L := IntermediateField.normalClosure K Z L
  have : FiniteDimensional K N := normalClosure.is_finiteDimensional K Z L
  have : Normal K N := normalClosure.normal K Z L
  have : Algebra.IsSeparable K N := inferInstance
  have : IsGalois K N := ⟨⟩
  let ZN : IntermediateField K N := Z.comap N.val
  have hZN_equiv : Z ≃ₐ[K] ZN :=
    { toFun := fun x ↦ ⟨⟨x.1, IntermediateField.le_normalClosure Z x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hcomap_fix : Subgroup.comap (AlgEquiv.restrictNormalHom N) ZN.fixingSubgroup =
      Z.fixingSubgroup := by
    ext σ
    rw [Subgroup.mem_comap, IntermediateField.mem_fixingSubgroup_iff,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have h1 := AlgEquiv.restrictNormal_commutes σ N ⟨x, IntermediateField.le_normalClosure Z hx⟩
      change ((AlgEquiv.restrictNormalHom N σ) ⟨x, _⟩ : L) = σ x at h1
      rw [← h1, h ⟨x, IntermediateField.le_normalClosure Z hx⟩ hx]
    · intro h y hy
      apply Subtype.ext
      have h1 := AlgEquiv.restrictNormal_commutes σ N y
      change ((AlgEquiv.restrictNormalHom N σ) y : L) = σ y.1 at h1
      exact h1.trans (h y.1 hy)
  rw [← hcomap_fix, Subgroup.index_comap_of_surjective _ (AlgEquiv.restrictNormalHom_surjective L)]
  have hZN_card : ZN.fixingSubgroup.index = Module.finrank K ZN := by
    have hmul := Subgroup.card_mul_index ZN.fixingSubgroup
    have hgalN : Nat.card (N ≃ₐ[K] N) = Module.finrank K N := IsGalois.card_aut_eq_finrank K N
    have hgalZN : Nat.card ZN.fixingSubgroup = Module.finrank ZN N := by
      rw [Nat.card_congr ZN.fixingSubgroupEquiv.toEquiv, IsGalois.card_aut_eq_finrank ZN N]
    rw [hgalZN, hgalN, ← Module.finrank_mul_finrank K ZN N, mul_comm (Module.finrank K ZN)] at hmul
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos hmul
  rw [hZN_card, hZN_equiv.toLinearEquiv.finrank_eq]

/-- **Kuhlmann, Lemma 7.9(f)** (strengthened): for any `ι : L ≃ₐ[K] L` and any `K`-algebra
homomorphism `φ : B.decompositionField K →ₐ[K] L` pulling `ι • B` back to `B` on the
decomposition field, `φ` agrees with `ι` on `B.decompositionField K`. -/
theorem algHom_eq_of_comap_eq_smul (B : ValuationSubring L) (ι : L ≃ₐ[K] L)
    (φ : B.decompositionField K →ₐ[K] L)
    (hφ : (ι • B).comap (φ : B.decompositionField K →+* L) =
      B.comap (algebraMap (B.decompositionField K) L)) :
    ∀ x : B.decompositionField K, φ x = ι x := by
  let Z := B.decompositionField K
  let σ : L ≃ₐ[K] L :=
    AlgEquiv.ofBijective (φ.liftNormal L) (Normal.toIsAlgebraic.algHom_bijective (φ.liftNormal L))
  have hσ_eq : ∀ x : Z, σ x.1 = φ x := fun x ↦ by
    simpa [σ] using AlgHom.liftNormal_commutes φ L x
  have hcomap : ((σ⁻¹ * ι) • B).comap (algebraMap Z L) = B.comap (algebraMap Z L) := by
    ext x
    rw [mem_comap, mul_smul, mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def,
      ← hφ, mem_comap]
    change σ x.1 ∈ ι • B ↔ φ x ∈ ι • B
    rw [hσ_eq x]
  have hmem : σ⁻¹ * ι ∈ Z.fixingSubgroup := by
    rw [fixingSubgroup_decompositionField]
    exact (comap_smul_decompositionField_eq_iff B (σ⁻¹ * ι)).mp hcomap
  intro x
  have hfix : (σ⁻¹ * ι) x.1 = x.1 := (Z.mem_fixingSubgroup_iff _).mp hmem x.1 x.2
  rw [← hσ_eq x]
  simpa [AlgEquiv.mul_apply, AlgEquiv.aut_inv] using congrArg σ hfix.symm

/-- **Kuhlmann, Lemma 7.10** (group form): for a normal intermediate field `E` of `L/K`, the
restriction homomorphism `Gal(L/K) → Gal(E/K)` maps `B.decompositionSubgroup K` onto
`(B.comap (algebraMap E L)).decompositionSubgroup K`. -/
theorem map_restrictNormalHom_decompositionSubgroup (B : ValuationSubring L)
    (E : IntermediateField K L) [Normal K E] :
    Subgroup.map (AlgEquiv.restrictNormalHom E) (B.decompositionSubgroup K) =
      (B.comap (algebraMap E L)).decompositionSubgroup K := by
  ext ρ
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [decompositionSubgroup, MulAction.mem_stabilizer_iff] at hσ ⊢
    rw [← comap_smul_restrictNormalHom E σ B, hσ]
  · intro hρ
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := L) ρ
    have hmem : σ • B ∈ (B.comap (algebraMap E L)).lyingOver L := by
      rw [mem_lyingOver, comap_smul_restrictNormalHom E σ B, hσ]
      exact MulAction.mem_stabilizer_iff.mp hρ
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_mem_lyingOver (K := E) hmem rfl
    let τ' : L ≃ₐ[K] L := (E.fixingSubgroupEquiv.symm τ).1
    have hcoe : ∀ x : L, τ' x = τ x := congrFun (E.coe_fixingSubgroupEquiv_symm_apply τ)
    have hτ'_smul : τ' • (σ • B) = B := by
      have hτ'_eq : τ' • (σ • B) = τ • (σ • B) := by
        ext x
        simp only [mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def, AlgEquiv.aut_inv]
        have hinv : τ'.symm x = τ.symm x := by
          rw [AlgEquiv.symm_apply_eq, hcoe, AlgEquiv.apply_symm_apply]
        rw [hinv]
      exact hτ'_eq.trans hτ
    refine ⟨τ' * σ, ?_, ?_⟩
    · rw [decompositionSubgroup, MulAction.mem_stabilizer_iff, mul_smul]
      exact hτ'_smul
    · rw [map_mul, hσ]
      have hτ'_one : AlgEquiv.restrictNormalHom E τ' = 1 := by
        ext y
        have h1 := AlgEquiv.restrictNormal_commutes τ' E y
        change ((AlgEquiv.restrictNormalHom E τ') y : L) = τ' y.1 at h1
        exact h1.trans ((E.mem_fixingSubgroup_iff _).mp (E.fixingSubgroupEquiv.symm τ).2 y.1 y.2)
      rw [hτ'_one, one_mul]

/-- **Kuhlmann, Lemma 7.10** (field form): for a normal intermediate field `E` of `L/K`, the
intersection of the decomposition field of `B` in `L` with `E` is the decomposition field of
`B.comap (algebraMap E L)` in `E`. -/
theorem decompositionField_inf_eq_lift (B : ValuationSubring L) (E : IntermediateField K L)
    [Normal K E] :
    B.decompositionField K ⊓ E =
      IntermediateField.lift ((B.comap (algebraMap E L)).decompositionField K) := by
  have hinf : IntermediateField.fixedField (B.decompositionSubgroup K) ⊓ E =
      IntermediateField.lift
        (IntermediateField.fixedField ((B.comap (algebraMap E L)).decompositionSubgroup K)) := by
    rw [← map_restrictNormalHom_decompositionSubgroup B E]
    exact InfiniteGalois.restrict_fixedField (B.decompositionSubgroup K) E
  ext x
  constructor
  · intro hx
    have hxfix : x ∈ IntermediateField.fixedField (B.decompositionSubgroup K) ⊓ E := ⟨hx.1.1, hx.2⟩
    rw [hinf] at hxfix
    exact (IntermediateField.mem_lift (⟨x, hx.2⟩ : E)).mpr
      ⟨(IntermediateField.mem_lift (⟨x, hx.2⟩ : E)).mp hxfix,
        (map_mem_separableClosure_iff E.val).mp hx.1.2⟩
  · intro hx
    have hxE : x ∈ E := IntermediateField.lift_le _ hx
    have hxmem := (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mp hx
    have hxfix : x ∈ IntermediateField.fixedField (B.decompositionSubgroup K) ⊓ E := by
      rw [hinf]; exact (IntermediateField.mem_lift (⟨x, hxE⟩ : E)).mpr hxmem.1
    exact ⟨⟨hxfix.1, (map_mem_separableClosure_iff E.val).mpr hxmem.2⟩, hxE⟩

end ValuationSubring

namespace ValuativeRel

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- **Kuhlmann, Lemma 7.9(e)** (`ValuativeRel` form): when the decomposition field `Z` is finite
over `K`, the number of extensions of the valuative relation from `K` to `L` equals `[Z : K]`. -/
theorem natCard_extensions_eq_finrank_decompositionField [ValuativeRel K] [ValuativeRel L]
    [ValuativeExtension K L] [FiniteDimensional K (decompositionField K (L := L))] :
    Nat.card (extensions K L) = Module.finrank K (decompositionField K (L := L)) := by
  rw [Nat.card_congr (extensionsEquivLyingOver K L)]
  have hmem : (valuation L).valuationSubring ∈ (valuation K).valuationSubring.lyingOver L :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K L).mp inferInstance
  exact ValuationSubring.natCard_lyingOver_eq_finrank_decompositionField hmem

/-- **Kuhlmann, Lemma 7.9(f)** (`ValuativeRel` form): any `K`-algebra homomorphism from the
decomposition field `Z` into `L` that pulls `ι • w` back to `w|_Z` agrees with `ι` on `Z`. -/
theorem algHom_eq_of_comap_eq_smul [w : ValuativeRel L] (ι : L ≃ₐ[K] L)
    (φ : decompositionField K (L := L) →ₐ[K] L)
    (hφ : @ValuativeRel.comap _ L _ _ (ι • w) (φ : decompositionField K (L := L) →+* L) =
      @ValuativeRel.comap _ L _ _ w (algebraMap (decompositionField K (L := L)) L)) :
    ∀ x : decompositionField K (L := L), φ x = ι x := by
  refine ValuationSubring.algHom_eq_of_comap_eq_smul (valuation L).valuationSubring ι φ ?_
  have hL : (letI := ι • w; (valuation L).valuationSubring) =
      ι • (valuation L).valuationSubring := by
    simpa [valuationSubringEquiv_apply] using valuationSubringEquiv_smul ι w
  have hlhs : (letI := @ValuativeRel.comap _ L _ _ (ι • w) φ.toRingHom;
      (valuation (decompositionField K (L := L))).valuationSubring) =
      (ι • (valuation L).valuationSubring).comap φ.toRingHom := by
    rw [← hL]
    exact @valuationSubring_comap _ L _ _ (ι • w) φ.toRingHom
  have hrhs : (letI := @ValuativeRel.comap _ L _ _ w (algebraMap (decompositionField K (L := L)) L);
      (valuation (decompositionField K (L := L))).valuationSubring) =
      (valuation L).valuationSubring.comap (algebraMap (decompositionField K (L := L)) L) :=
    @valuationSubring_comap _ L _ _ w (algebraMap (decompositionField K (L := L)) L)
  exact hlhs.symm.trans ((congrArg (valuationSubringEquiv _) hφ).trans hrhs)

/-- **Kuhlmann, Lemma 7.10** (`ValuativeRel` form): for a normal intermediate field `E` of `L/K`,
intersecting the decomposition field of `L/K` with `E` yields the decomposition field of `E/K`
for the restricted valuative relation. -/
theorem decompositionField_inf_eq_lift [ValuativeRel L] (E : IntermediateField K L) [Normal K E] :
    decompositionField K (L := L) ⊓ E =
      IntermediateField.lift
        (letI := ValuativeRel.comap (algebraMap E L); decompositionField K (L := E)) := by
  let := ValuativeRel.comap (algebraMap E L)
  change (valuation L).valuationSubring.decompositionField K ⊓ E =
    IntermediateField.lift ((valuation E).valuationSubring.decompositionField K)
  rw [valuationSubring_comap]
  exact ValuationSubring.decompositionField_inf_eq_lift (valuation L).valuationSubring E

end ValuativeRel
