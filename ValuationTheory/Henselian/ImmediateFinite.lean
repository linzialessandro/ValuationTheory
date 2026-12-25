/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory
public import ValuationTheory.Henselian.Approximation
public import ValuationTheory.Henselian.DecompositionFieldProps
public import Mathlib.RingTheory.Trace.Basic

/-!
# Immediacy of the decomposition field in the finite normal case

This file proves the finite-dimensional case of Kuhlmann's Lemma 7.12 using James Ax's argument
(Kuhlmann, Remark 7.43): for a finite normal valuative field extension `L/K`, the decomposition
field `Z = ValuativeRel.decompositionField K (L := L)` is an immediate extension of `K`.

* Residue field surjectivity uses simultaneous residue approximation (Kuhlmann, Lemma 6.60) and
  the field trace `Algebra.trace K Z`.
* Value group surjectivity uses simultaneous residue approximation to separate conjugates by
  powers `c^m * b`, followed by Kuhlmann's Lemma 5.6(d).

The arbitrary-degree case and Theorem 7.42 (immediacy of the henselization) are in
`ValuationTheory.Henselian.Immediate`.

## Main results

* `ValuativeRel.isImmediate_decompositionField_of_finiteDimensional` : for a finite normal
  valuative extension `L/K`, the decomposition field is an immediate extension of `K`
  (Kuhlmann, Lemma 7.12, finite case).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.3 (Lemma 7.12) and Remark 7.43.
-/

@[expose] public section

open Polynomial
open scoped Pointwise ValuativeRel

namespace ValuativeRel

section Helpers

private theorem algebraMap_trace_eq_sum_algHom {K Z L : Type*} [Field K] [Field Z] [Field L]
    [Algebra K Z] [Algebra K L] [Algebra Z L] [IsScalarTower K Z L]
    [FiniteDimensional K Z] [Algebra.IsSeparable K Z] [Normal K L] (c : Z) :
    algebraMap K L (Algebra.trace K Z c) = ∑ emb : Z →ₐ[K] L, emb c := by
  classical
  let Kbar := AlgebraicClosure L
  let i : L →ₐ[K] Kbar := IsScalarTower.toAlgHom K L Kbar
  have hi_inj : Function.Injective i := i.injective
  apply hi_inj
  rw [map_sum]
  have htrace : i (algebraMap K L (Algebra.trace K Z c)) =
      ∑ σ : Z →ₐ[K] Kbar, σ c := by
    change algebraMap L Kbar (algebraMap K L (Algebra.trace K Z c)) = _
    rw [← IsScalarTower.algebraMap_apply K L Kbar]
    exact _root_.trace_eq_sum_embeddings Kbar (x := c)
  rw [htrace]
  have hbij : Function.Bijective (fun emb : Z →ₐ[K] L ↦ i.comp emb) := by
    refine ⟨fun e₁ e₂ h ↦ AlgHom.ext fun x ↦ hi_inj (AlgHom.congr_fun h x), fun σ ↦ ?_⟩
    let τ : L →ₐ[K] Kbar := (σ.liftNormal Kbar).comp i
    have hτ_range : ∀ x : L, ∃ y : L, i y = τ x := fun x ↦ by
      have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
      let pL : L[X] := (minpoly K x).map (algebraMap K L)
      have hpL_monic : pL.Monic := (minpoly.monic hx).map _
      have hpL_splits : pL.Splits := (inferInstance : Normal K L).splits x
      have hpL_prod : pL = (pL.roots.map fun r ↦ X - C r).prod :=
        hpL_splits.eq_prod_roots_of_monic hpL_monic
      have heval0 : (pL.map (algebraMap L Kbar)).eval (τ x) = 0 := by
        rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L Kbar,
          ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      rw [hpL_prod, Polynomial.map_multiset_prod, Multiset.map_map,
        Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.prod_eq_zero_iff] at heval0
      obtain ⟨y, -, hy0⟩ := Multiset.mem_map.mp heval0
      refine ⟨y, ?_⟩
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy0
      exact hy0.symm
    let emb : Z →ₐ[K] L :=
      { toFun := fun z ↦ (hτ_range (algebraMap Z L z)).choose
        map_one' := hi_inj <| by
          rw [(hτ_range (algebraMap Z L 1)).choose_spec, map_one, map_one, map_one]
        map_mul' := fun x y ↦ hi_inj <| by
          calc i (hτ_range (algebraMap Z L (x * y))).choose
              = τ (algebraMap Z L (x * y)) := (hτ_range _).choose_spec
            _ = τ (algebraMap Z L x) * τ (algebraMap Z L y) := by rw [map_mul, map_mul]
            _ = i (hτ_range (algebraMap Z L x)).choose *
                  i (hτ_range (algebraMap Z L y)).choose :=
                congrArg₂ (· * ·) (hτ_range (algebraMap Z L x)).choose_spec.symm
                  (hτ_range (algebraMap Z L y)).choose_spec.symm
            _ = i ((hτ_range (algebraMap Z L x)).choose *
                  (hτ_range (algebraMap Z L y)).choose) := (map_mul i _ _).symm
        map_zero' := hi_inj <| by
          rw [(hτ_range (algebraMap Z L 0)).choose_spec, map_zero, map_zero, map_zero]
        map_add' := fun x y ↦ hi_inj <| by
          calc i (hτ_range (algebraMap Z L (x + y))).choose
              = τ (algebraMap Z L (x + y)) := (hτ_range _).choose_spec
            _ = τ (algebraMap Z L x) + τ (algebraMap Z L y) := by rw [map_add, map_add]
            _ = i (hτ_range (algebraMap Z L x)).choose +
                  i (hτ_range (algebraMap Z L y)).choose :=
                congrArg₂ (· + ·) (hτ_range (algebraMap Z L x)).choose_spec.symm
                  (hτ_range (algebraMap Z L y)).choose_spec.symm
            _ = i ((hτ_range (algebraMap Z L x)).choose +
                  (hτ_range (algebraMap Z L y)).choose) := (map_add i _ _).symm
        commutes' := fun k ↦ hi_inj <| by
          rw [(hτ_range (algebraMap Z L (algebraMap K Z k))).choose_spec,
            ← IsScalarTower.algebraMap_apply K Z L, τ.commutes, i.commutes] }
    refine ⟨emb, AlgHom.ext fun z ↦ ?_⟩
    have hz : i (emb z) = τ (algebraMap Z L z) := (hτ_range (algebraMap Z L z)).choose_spec
    have hτz : τ (algebraMap Z L z) = σ z := by
      change (σ.liftNormal Kbar) (algebraMap L Kbar (algebraMap Z L z)) = σ z
      rw [← IsScalarTower.algebraMap_apply Z L Kbar]
      simp
    exact hz.trans hτz
  exact (Fintype.sum_equiv (Equiv.ofBijective _ hbij) _ _ fun _ ↦ rfl).symm

private theorem comap_emb_ne_of_ne_val {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (B : ValuationSubring L) {emb : B.decompositionField K →ₐ[K] L}
    (h : emb ≠ (B.decompositionField K).val) :
    B.comap emb.toRingHom ≠ B.comap (algebraMap (B.decompositionField K) L) := by
  let Z := B.decompositionField K
  let σ : L ≃ₐ[K] L :=
    AlgEquiv.ofBijective (emb.liftNormal L) (Normal.toIsAlgebraic.algHom_bijective _)
  have hσ_eq : ∀ z : Z, σ z.1 = emb z := fun z ↦ by
    simpa [σ] using AlgHom.liftNormal_commutes emb L z
  have hnotfix : σ⁻¹ ∉ Z.fixingSubgroup := by
    intro hmem
    apply h
    ext z
    have h1 := (Z.mem_fixingSubgroup_iff _).mp hmem z.1 z.2
    have h2 : σ z.1 = z.1 := by simpa [AlgEquiv.aut_inv] using (congrArg σ h1).symm
    exact (hσ_eq z).symm.trans h2
  have hne := ValuationSubring.comap_smul_decompositionField_ne_of_notMem B hnotfix
  have hcomap_eq : (σ⁻¹ • B).comap (algebraMap Z L) = B.comap emb.toRingHom := by
    ext z
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
    change σ z.1 ∈ B ↔ emb z ∈ B
    rw [hσ_eq z]
  rwa [← hcomap_eq]

private theorem finite_lyingOver_of_finiteDimensional {K Z L : Type*} [Field K] [Field Z] [Field L]
    [Algebra K Z] [Algebra K L] [Algebra Z L] [IsScalarTower K Z L]
    [FiniteDimensional K L] [Normal K L] (A : ValuationSubring K) :
    Finite (A.lyingOver Z) := by
  obtain ⟨⟨B₀, hB₀⟩⟩ := (inferInstance : Nonempty (A.lyingOver L))
  have hsurjL : Function.Surjective (fun σ : L ≃ₐ[K] L ↦ σ • (⟨B₀, hB₀⟩ : A.lyingOver L)) :=
    fun B ↦ MulAction.exists_smul_eq (L ≃ₐ[K] L) ⟨B₀, hB₀⟩ B
  have : Finite (A.lyingOver L) := Finite.of_surjective _ hsurjL
  refine Finite.of_surjective
    (fun B : A.lyingOver L ↦ (⟨B.1.comap (algebraMap Z L), by
      rw [ValuationSubring.mem_lyingOver, ValuationSubring.comap_comap,
        ← IsScalarTower.algebraMap_eq K Z L]
      exact B.2⟩ : A.lyingOver Z)) fun C ↦ ?_
  obtain ⟨B, hB⟩ := ValuationSubring.exists_comap_eq (algebraMap Z L) C.1
  refine ⟨⟨B, by
    rw [ValuationSubring.mem_lyingOver, IsScalarTower.algebraMap_eq K Z L,
      ← ValuationSubring.comap_comap, hB]
    exact C.2⟩, Subtype.ext hB⟩

end Helpers

/-- **Kuhlmann, Lemma 7.12** (finite normal case): for a finite normal valuative extension `L/K`,
the decomposition field `Z` is an immediate extension of `K`. -/
theorem isImmediate_decompositionField_of_finiteDimensional {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (decompositionField K (L := L)) L)
    haveI : ValuativeExtension K (decompositionField K (L := L)) :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K _ L,
          ← IsScalarTower.algebraMap_apply K _ L, ValuativeExtension.vle_iff_vle]⟩
    ValuativeExtension.IsImmediate K (decompositionField K (L := L)) := by
  classical
  let Z := decompositionField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  have hKZ : ValuativeExtension K Z :=
    ⟨fun _ _ ↦ by
      rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K Z L,
        ← IsScalarTower.algebraMap_apply K Z L, ValuativeExtension.vle_iff_vle]⟩
  have hZL : ValuativeExtension Z L := ValuativeExtension.of_comap Z L
  let A : ValuationSubring K := (valuation K).valuationSubring
  let BL : ValuationSubring L := (valuation L).valuationSubring
  let BZ : ValuationSubring Z := (valuation Z).valuationSubring
  have hBZ_comap : BZ = BL.comap (algebraMap Z L) := valuationSubring_comap (algebraMap Z L)
  have hBL_mem : BL ∈ A.lyingOver L :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K L).mp inferInstance
  have hBZ_mem : BZ ∈ A.lyingOver Z :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K Z).mp hKZ
  let bZ : A.lyingOver Z := ⟨BZ, hBZ_mem⟩
  have : Finite (A.lyingOver Z) := finite_lyingOver_of_finiteDimensional (L := L) A
  let eIntZ : BZ ≃+* 𝒪[Z] :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eResZ : IsLocalRing.ResidueField BZ ≃+* 𝓀[Z] := IsLocalRing.ResidueField.mapEquiv eIntZ
  have : IsLocalHom eIntZ.toRingHom :=
    ⟨fun _ hx ↦ by simpa using hx.map eIntZ.symm.toRingHom⟩
  have heResZ_apply (x : BZ) :
      eResZ (IsLocalRing.residue BZ x) = IsLocalRing.residue 𝒪[Z] (eIntZ x) :=
    IsLocalRing.ResidueField.map_residue eIntZ.toRingHom x
  have hmem_nonunits_emb {c : Z}
      (hc : ∀ B' : A.lyingOver Z, B' ≠ bZ → c ∈ B'.1.nonunits)
      {emb : Z →ₐ[K] L} (hemb : emb ≠ Z.val) : emb c ∈ BL.nonunits := by
    have hmem : BL.comap emb.toRingHom ∈ A.lyingOver Z := by
      rw [ValuationSubring.mem_lyingOver, ValuationSubring.comap_comap]
      have hcomp : emb.toRingHom.comp (algebraMap K Z) = algebraMap K L := emb.comp_algebraMap
      rw [hcomp]
      exact hBL_mem
    have hne : (⟨BL.comap emb.toRingHom, hmem⟩ : A.lyingOver Z) ≠ bZ := by
      intro heq
      exact comap_emb_ne_of_ne_val BL hemb (hBZ_comap ▸ congrArg Subtype.val heq)
    have hc_non := hc ⟨BL.comap emb.toRingHom, hmem⟩ hne
    rw [ValuationSubring.mem_nonunits_iff_or] at hc_non ⊢
    rcases hc_non with rfl | hinv
    · exact Or.inl (map_zero emb)
    · exact Or.inr (by simpa [ValuationSubring.mem_comap, map_inv₀] using hinv)
  constructor
  · -- Part 1: Surjectivity of `mapValueGroupWithZero K Z`
    intro α
    rcases eq_or_ne α 0 with rfl | hα0
    · exact ⟨0, map_zero _⟩
    obtain ⟨b, rfl⟩ := valuation_surjective (K := Z) α
    have hb0 : b ≠ 0 := fun h ↦ hα0 (by simp [h])
    obtain ⟨c, hc⟩ := ValuationSubring.exists_residue_eq_of_lyingOver (A := A) (E := Z)
      id Function.injective_id fun B' ↦ if B' = bZ then 1 else 0
    have hc_unit : c.1 ∈ BZ ∧ c.1 ∉ BZ.nonunits := by
      have h1 := hc bZ
      simp only [id_eq, ↓reduceIte] at h1
      have hmem : c.1 ∈ BZ := ValuationSubring.mem_of_isIntegral
        (ValuationSubring.mem_lyingOver.mp hBZ_mem).ge c.2
      refine ⟨hmem, fun hnon ↦ ?_⟩
      have h0 : IsLocalRing.residue BZ ⟨c.1, hmem⟩ = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr (ValuationSubring.coe_mem_nonunits_iff.mp hnon)
      exact one_ne_zero (h1.symm.trans h0)
    have hc_valZ : valuation Z c.1 = 1 := by
      have hle : valuation Z c.1 ≤ 1 := hc_unit.1
      have hnon := hc_unit.2
      rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hnon
      have hinv : valuation Z c.1⁻¹ ≤ 1 := hnon.2
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hnon.1))] at hinv
      exact le_antisymm hle hinv
    have hc0 : c.1 ≠ 0 := fun h ↦ by simp [h] at hc_valZ
    have hc_other (B' : A.lyingOver Z) (hB' : B' ≠ bZ) : c.1 ∈ B'.1.nonunits := by
      have h0 := hc B'
      simp only [id_eq, hB', ↓reduceIte] at h0
      exact ValuationSubring.coe_mem_nonunits_iff.mpr ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    have hemb_val_lt {emb : Z →ₐ[K] L} (hemb : emb ≠ Z.val) : valuation L (emb c.1) < 1 := by
      have hnon := hmem_nonunits_emb hc_other hemb
      rw [ValuationSubring.mem_nonunits_iff_or] at hnon
      rcases hnon with h0 | hinv
      · rw [h0, map_zero]; exact zero_lt_one
      · have h1 : ¬ (1 : L) ≤ᵥ emb c.1 := by
          intro hge
          have hne0 : emb c.1 ≠ 0 := fun h0 ↦ zero_vlt_one (h0 ▸ hge)
          have hinv_le : (emb c.1)⁻¹ ≤ᵥ 1 := by
            have := ValuativeRel.mul_vle_mul_left hge (emb c.1)⁻¹
            rwa [one_mul, mul_inv_cancel₀ hne0] at this
          exact hinv ((valuation L).vle_iff_le.mp (by simpa [map_one] using hinv_le))
        rw [(valuation L).vle_iff_le, map_one] at h1
        exact not_le.mp h1
    have hbad_fin (emb : Z →ₐ[K] L) (hemb : emb ≠ Z.val) :
        {m : ℕ | valuation L (emb c.1) ^ m * valuation L (emb b) =
          valuation L (algebraMap Z L b)}.Finite := by
      refine Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦ ?_
      have hlt1 : valuation L (emb c.1) < 1 := hemb_val_lt hemb
      have hcpos : 0 < valuation L (emb c.1) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simpa using hc0))
      have hbpos : 0 < valuation L (emb b) :=
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simpa using hb0))
      have hpow_eq : valuation L (emb c.1) ^ m₁ = valuation L (emb c.1) ^ m₂ :=
        mul_right_cancel₀ hbpos.ne' (hm₁.trans hm₂.symm)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ hcpos hlt1 hlt).ne' hpow_eq
      · exact (pow_lt_pow_right_of_lt_one₀ hcpos hlt1 hgt).ne hpow_eq
    have hunion_fin :
        (⋃ emb ∈ (Finset.univ : Finset (Z →ₐ[K] L)).erase Z.val,
          {m : ℕ | valuation L (emb c.1) ^ m * valuation L (emb b) =
            valuation L (algebraMap Z L b)}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun emb hemb ↦
        hbad_fin emb (Finset.mem_erase.mp hemb).1
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset hunion_fin.toFinset
    let a : Z := c.1 ^ m * b
    have ha_valZ : valuation Z a = valuation Z b := by
      rw [map_mul, map_pow, hc_valZ, one_pow, one_mul]
    have ha0 : a ≠ 0 := mul_ne_zero (pow_ne_zero m hc0) hb0
    let p : K[X] := minpoly K a
    have hp_monic : p.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable K a
    have hmin_eq : minpoly K (algebraMap Z L a) = p :=
      minpoly.algHom_eq Z.val Z.val.injective a
    have hpL_splits : (p.map (algebraMap K L)).Splits := by
      rw [← hmin_eq]
      exact (inferInstance : Normal K L).splits (algebraMap Z L a)
    have hpL_nodup : (p.map (algebraMap K L)).roots.Nodup := Polynomial.nodup_roots hp_sep.map
    have haL_mem : algebraMap Z L a ∈ (p.map (algebraMap K L)).roots := by
      rw [Polynomial.mem_roots (hp_monic.map _).ne_zero, Polynomial.IsRoot.def,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, ← hmin_eq]
      exact minpoly.aeval K (algebraMap Z L a)
    have haL_val : valuation L (algebraMap Z L a) = valuation L (algebraMap Z L b) := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L) a,
        ← ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L) b, ha_valZ]
    have huniq : ∀ r ∈ (p.map (algebraMap K L)).roots, r ≠ algebraMap Z L a →
        valuation L r ≠ valuation L (algebraMap Z L a) := by
      intro r hr hrne
      have hr_aeval : Polynomial.aeval r (minpoly K (algebraMap Z L a)) = 0 := by
        rw [hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots (hp_monic.map _).ne_zero).mp hr
      obtain ⟨σ, hσr⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (algebraMap Z L a)) hr_aeval
      let emb : Z →ₐ[K] L := σ.toAlgHom.comp Z.val
      have hemb_ne : emb ≠ Z.val := fun heq ↦ hrne (hσr.symm.trans (AlgHom.congr_fun heq a))
      have hnot_bad : m ∉ {m : ℕ | valuation L (emb c.1) ^ m * valuation L (emb b) =
          valuation L (algebraMap Z L b)} := fun hbad ↦ hm <| by
        rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
        exact ⟨emb, Finset.mem_erase.mpr ⟨hemb_ne, Finset.mem_univ _⟩, hbad⟩
      rw [← hσr, haL_val]
      simpa [emb, a, map_mul, map_pow] using hnot_bad
    obtain ⟨k, hk⟩ :=
      exists_valuation_algebraMap_eq_of_unique_val_root hp_monic hpL_splits hpL_nodup
        haL_mem (by simpa using ha0) huniq
    refine ⟨valuation K k, ?_⟩
    apply (ValuativeExtension.mapValueGroupWithZero_strictMono (A := Z) (B := L)).injective
    rw [ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Z) k,
      ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L) (algebraMap K Z k),
      ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L) b,
      ← IsScalarTower.algebraMap_apply K Z L, hk, haL_val]
  · -- Part 2: Surjectivity of `algebraMap 𝓀[K] 𝓀[Z]`
    intro ζ
    obtain ⟨c, hc⟩ := ValuationSubring.exists_residue_eq_of_lyingOver (A := A) (E := Z)
      id Function.injective_id fun B' ↦ if h : B' = bZ then h ▸ eResZ.symm ζ else 0
    have hc_other (B' : A.lyingOver Z) (hB' : B' ≠ bZ) : c.1 ∈ B'.1.nonunits := by
      have h0 := hc B'
      simp only [id_eq, hB', ↓reduceDIte] at h0
      exact ValuationSubring.coe_mem_nonunits_iff.mpr ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    have hc_memZ : c.1 ∈ BZ := ValuationSubring.mem_of_isIntegral
      (ValuationSubring.mem_lyingOver.mp hBZ_mem).ge c.2
    let t : K := Algebra.trace K Z c.1
    have hdiff_non : algebraMap K Z t - c.1 ∈ BZ.nonunits := by
      have hsum : algebraMap K L t - algebraMap Z L c.1 =
          ∑ emb ∈ (Finset.univ : Finset (Z →ₐ[K] L)).erase Z.val, emb c.1 := by
        have ht := algebraMap_trace_eq_sum_algHom (K := K) (L := L) c.1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Z.val)] at ht
        exact sub_eq_of_eq_add' ht
      have hsum_non : algebraMap K L t - algebraMap Z L c.1 ∈ BL.nonunits := by
        rw [hsum]
        exact BL.nonunits.sum_mem fun emb hemb ↦
          hmem_nonunits_emb hc_other (Finset.mem_erase.mp hemb).1
      rw [ValuationSubring.mem_nonunits_iff_or] at hsum_non ⊢
      have hcoe : algebraMap Z L (algebraMap K Z t - c.1) =
          algebraMap K L t - algebraMap Z L c.1 := by
        rw [map_sub, ← IsScalarTower.algebraMap_apply K Z L]
      rcases hsum_non with h0 | hinv
      · exact Or.inl ((algebraMap Z L).injective (hcoe.trans (h0.trans (map_zero _).symm)))
      · refine Or.inr fun hmem ↦ hinv ?_
        have h1 : (algebraMap Z L (algebraMap K Z t - c.1))⁻¹ ∈ BL := by
          rw [← map_inv₀]
          exact (SetLike.ext_iff.mp hBZ_comap _).mp hmem
        rwa [hcoe] at h1
    have ht_memZ : algebraMap K Z t ∈ BZ := by
      have : algebraMap K Z t = c.1 + (algebraMap K Z t - c.1) := by ring
      rw [this]
      exact BZ.add_mem _ _ hc_memZ (BZ.nonunits_subset hdiff_non)
    have ht_memK : t ∈ 𝒪[K] := by
      change t ∈ A
      rw [← ValuationSubring.mem_lyingOver.mp hBZ_mem]
      exact ht_memZ
    refine ⟨IsLocalRing.residue 𝒪[K] ⟨t, ht_memK⟩, ?_⟩
    have halg_res : algebraMap 𝓀[K] 𝓀[Z] (IsLocalRing.residue 𝒪[K] ⟨t, ht_memK⟩) =
        IsLocalRing.residue 𝒪[Z] ⟨algebraMap K Z t, ht_memZ⟩ := by
      change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[Z])
        (IsLocalRing.residue 𝒪[K] ⟨t, ht_memK⟩) = _
      rw [IsLocalRing.ResidueField.map_residue]
      rfl
    rw [halg_res]
    have hres_eq : IsLocalRing.residue BZ ⟨algebraMap K Z t, ht_memZ⟩ =
        IsLocalRing.residue BZ ⟨c.1, hc_memZ⟩ := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        ← ValuationSubring.coe_mem_nonunits_iff]
      exact hdiff_non
    have hc_res : IsLocalRing.residue BZ ⟨c.1, hc_memZ⟩ = eResZ.symm ζ := by
      simpa [bZ] using hc bZ
    calc IsLocalRing.residue 𝒪[Z] ⟨algebraMap K Z t, ht_memZ⟩
        = eResZ (IsLocalRing.residue BZ ⟨algebraMap K Z t, ht_memZ⟩) :=
          (heResZ_apply ⟨algebraMap K Z t, ht_memZ⟩).symm
      _ = eResZ (eResZ.symm ζ) := by rw [hres_eq, hc_res]
      _ = ζ := eResZ.apply_symm_apply ζ

end ValuativeRel
