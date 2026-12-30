/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem13_24

/-!
# Helpers for Kuhlmann Theorem 13.24 (Part 2b): immediate subfields

Auxiliary lemmas for `ValuationTheory.Tame.Theorem13_24Immediate`.
-/

@[expose] public section

open scoped Polynomial ValuativeRel
open Polynomial IntermediateField

universe u

namespace ValuativeRel

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma exists_finset_adjoin_le {k K : Type u} [Field k] [Field K] [Algebra k K]
    (φ : AlgebraicClosure k →+* AlgebraicClosure K) {S : Set (AlgebraicClosure k)}
    {K₀ : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K K₀]
    (hK₀ : K₀ ≤ IntermediateField.adjoin K (φ '' S)) :
    ∃ s : Finset (AlgebraicClosure k), (s : Set (AlgebraicClosure k)) ⊆ S ∧
      K₀ ≤ IntermediateField.adjoin K (φ '' (s : Set (AlgebraicClosure k))) := by
  classical
  let M : IntermediateField K (AlgebraicClosure K) :=
    { carrier := {x | ∃ s : Finset (AlgebraicClosure k), (s : Set (AlgebraicClosure k)) ⊆ S ∧
        x ∈ IntermediateField.adjoin K (φ '' (s : Set (AlgebraicClosure k)))}
      algebraMap_mem' := fun a ↦ ⟨∅, by simp, (IntermediateField.adjoin K _).algebraMap_mem a⟩
      add_mem' := fun ⟨s₁, hs₁, hx₁⟩ ⟨s₂, hs₂, hx₂⟩ ↦ ⟨s₁ ∪ s₂, by simpa using ⟨hs₁, hs₂⟩,
        (IntermediateField.adjoin K _).add_mem
          (IntermediateField.adjoin_le_iff.mpr
            ((Set.image_mono (by simp)).trans (IntermediateField.subset_adjoin K _)) hx₁)
          (IntermediateField.adjoin_le_iff.mpr
            ((Set.image_mono (by simp)).trans (IntermediateField.subset_adjoin K _)) hx₂)⟩
      mul_mem' := fun ⟨s₁, hs₁, hx₁⟩ ⟨s₂, hs₂, hx₂⟩ ↦ ⟨s₁ ∪ s₂, by simpa using ⟨hs₁, hs₂⟩,
        (IntermediateField.adjoin K _).mul_mem
          (IntermediateField.adjoin_le_iff.mpr
            ((Set.image_mono (by simp)).trans (IntermediateField.subset_adjoin K _)) hx₁)
          (IntermediateField.adjoin_le_iff.mpr
            ((Set.image_mono (by simp)).trans (IntermediateField.subset_adjoin K _)) hx₂)⟩
      inv_mem' := fun _ ⟨s, hs, hx⟩ ↦ ⟨s, hs, (IntermediateField.adjoin K _).inv_mem hx⟩ }
  have hleM : IntermediateField.adjoin K (φ '' S) ≤ M :=
    IntermediateField.adjoin_le_iff.mpr fun _ ⟨a, ha, hax⟩ ↦
      ⟨{a}, by rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact ha,
        IntermediateField.subset_adjoin K _
          ⟨a, Finset.mem_coe.mpr (Finset.mem_singleton_self a), hax⟩⟩
  let B := Module.finBasis K K₀
  choose s hs_sub hs_mem using fun i ↦ hleM (hK₀ (B i).2)
  refine ⟨Finset.univ.biUnion s, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx; exact hs_sub i hxi
  · have h := congrArg K₀.val (B.sum_repr ⟨x, hx⟩).symm
    rw [map_sum] at h
    simp only [map_smul] at h
    rw [show x = ∑ i, algebraMap K _ (B.repr ⟨x, hx⟩ i) * (B i : AlgebraicClosure K) by
      simpa only [Algebra.smul_def, IntermediateField.coe_val] using h]
    exact sum_mem fun i _ ↦ (IntermediateField.adjoin K _).mul_mem
      ((IntermediateField.adjoin K _).algebraMap_mem _) (IntermediateField.adjoin_le_iff.mpr
        ((Set.image_mono fun a ha ↦ Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)).trans
          (IntermediateField.subset_adjoin K _)) (hs_mem i))

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma exists_eq_apply_of_normal {k K : Type u} [Field k] [Field K] [Algebra k K]
    (φ : AlgebraicClosure k →+* AlgebraicClosure K)
    (hφ : φ.comp (algebraMap k (AlgebraicClosure k)) =
      (algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))
    {k₀ : IntermediateField k (AlgebraicClosure k)} [Normal k k₀]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a : k₀) :
    ∃ r : k₀, φ r.1 = σ (φ a.1) := by
  obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp (Normal.splits ‹Normal k k₀› a)
  have hmin_eq : minpoly k a = minpoly k a.1 :=
    (minpoly.algHom_eq k₀.val Subtype.val_injective a).symm
  have ha_root : Polynomial.eval₂ (φ.comp (algebraMap k (AlgebraicClosure k))) (φ a.1)
      (minpoly k a) = 0 := by
    rw [hmin_eq, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hσ_comp : σ.toRingHom.comp (φ.comp (algebraMap k (AlgebraicClosure k))) =
      φ.comp (algebraMap k (AlgebraicClosure k)) := by
    rw [hφ, ← RingHom.comp_assoc]; congr 1; exact σ.toAlgHom.comp_algebraMap
  have hσ_root : Polynomial.eval₂ (φ.comp (algebraMap k (AlgebraicClosure k))) (σ (φ a.1))
      (minpoly k a) = 0 := by
    have h1 := congrArg σ ha_root; rw [map_zero] at h1; rw [← hσ_comp]
    change Polynomial.eval₂ (σ.toRingHom.comp (φ.comp (algebraMap k (AlgebraicClosure k))))
      (σ.toRingHom (φ a.1)) (minpoly k a) = 0
    rw [← Polynomial.hom_eval₂]; exact h1
  have hcomp : φ.comp (algebraMap k (AlgebraicClosure k)) =
      (φ.comp k₀.val.toRingHom).comp (algebraMap k k₀) := rfl
  rw [hcomp, Polynomial.eval₂_eq_eval_map, ← Polynomial.map_map, hs, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map] at hσ_root
  have hlc : φ (((minpoly k a).map (algebraMap k k₀)).leadingCoeff : AlgebraicClosure k) ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap k k₀).injective,
      (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := k) a).isIntegral).leadingCoeff]
    simp
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp
    (Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hσ_root).resolve_left hlc))
  exact ⟨r, (sub_eq_zero.mp (by simpa [Function.comp] using hr)).symm⟩

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma adjoin_image_le_span {k K : Type u} [Field k] [Field K] [Algebra k K]
    (φ : AlgebraicClosure k →+* AlgebraicClosure K)
    (k₀ : IntermediateField k (AlgebraicClosure k)) :
    (IntermediateField.adjoin K (φ '' (k₀ : Set (AlgebraicClosure k))) : Set (AlgebraicClosure K)) ⊆
      Submodule.span K (φ '' (k₀ : Set (AlgebraicClosure k))) := by
  let M := Submodule.span K (φ '' (k₀ : Set (AlgebraicClosure k)))
  have h1 : (1 : AlgebraicClosure K) ∈ M := Submodule.subset_span ⟨1, k₀.one_mem, map_one φ⟩
  have hmul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := fun x hx y hy ↦ by
    induction hy using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨b, hb, rfl⟩ := hb
      induction hx using Submodule.span_induction with
      | mem _ ha =>
        obtain ⟨a, ha, rfl⟩ := ha
        rw [← map_mul]; exact Submodule.subset_span ⟨a * b, k₀.mul_mem ha hb, rfl⟩
      | zero => rw [zero_mul]; exact M.zero_mem
      | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact M.add_mem ih₁ ih₂
      | smul c _ _ ih => rw [smul_mul_assoc]; exact M.smul_mem c ih
    | zero => rw [mul_zero]; exact M.zero_mem
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact M.add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact M.smul_mem c ih
  let A : Subalgebra K (AlgebraicClosure K) :=
    { M with
      one_mem' := h1
      mul_mem' := fun hx hy ↦ hmul _ hx _ hy
      algebraMap_mem' := fun c ↦ by rw [Algebra.algebraMap_eq_smul_one]; exact M.smul_mem c h1 }
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx ↦ by
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact A.zero_mem
    · have hint : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
      have hc0 : (minpoly K x).coeff 0 ≠ 0 := fun h0 ↦ by
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
        rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with hX | hqU
        · exact Polynomial.not_isUnit_X hX
        · obtain ⟨u, hu_unit, hu⟩ := Polynomial.isUnit_iff.mp hqU
          have h1 := minpoly.aeval K x
          rw [hq, ← hu, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h1
          exact hx0 ((mul_eq_zero.mp h1).resolve_right fun h2 ↦
            hu_unit.ne_zero ((algebraMap K (AlgebraicClosure K)).injective
              (h2.trans (map_zero _).symm)))
      let qx : AlgebraicClosure K := ∑ i ∈ Finset.range (minpoly K x).natDegree,
        algebraMap K (AlgebraicClosure K) ((minpoly K x).coeff (i + 1)) * x ^ i
      have hmul1 :
          x * (qx * algebraMap K (AlgebraicClosure K) (-((minpoly K x).coeff 0)⁻¹)) = 1 := by
        have h0 : ∑ i ∈ Finset.range ((minpoly K x).natDegree + 1),
            algebraMap K (AlgebraicClosure K) ((minpoly K x).coeff i) * x ^ i = 0 := by
          rw [← Polynomial.eval₂_eq_sum_range, ← Polynomial.aeval_def, minpoly.aeval]
        rw [Finset.sum_range_succ', pow_zero, mul_one] at h0
        have hxq : x * qx = -algebraMap K (AlgebraicClosure K) ((minpoly K x).coeff 0) :=
          eq_neg_of_add_eq_zero_left <| by
            rw [← h0]; congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_left_comm]
        rw [← mul_assoc, hxq, map_neg, map_inv₀, neg_mul_neg,
          mul_inv_cancel₀ fun h ↦ hc0 ((algebraMap K (AlgebraicClosure K)).injective
            (h.trans (map_zero _).symm))]
      rw [inv_eq_of_mul_eq_one_right hmul1]
      exact A.mul_mem (sum_mem fun i _ ↦ A.mul_mem (A.algebraMap_mem _) (A.pow_mem hx i))
        (A.algebraMap_mem _)
  let F : IntermediateField K (AlgebraicClosure K) := { A with inv_mem' := hinv }
  exact show IntermediateField.adjoin K _ ≤ F from
    IntermediateField.adjoin_le_iff.mpr fun _ h ↦ Submodule.subset_span h

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma condition12_9_of_le {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} {L K₀ K₀' : IntermediateField K (AlgebraicClosure K)}
    [FiniteDimensional K K₀] [FiniteDimensional K K₀'] [IsGalois K K₀']
    (h0 : FieldTheory.Condition12_9 p L K₀) (hK₀_le : K₀ ≤ K₀')
    (hK₀'_Kr : K₀' ≤ absoluteRamificationField K)
    (hL_sep : L ≤ separableClosure K (AlgebraicClosure K))
    (hL_inf : L ⊓ absoluteRamificationField K = ⊥) : FieldTheory.Condition12_9 p L K₀' := by
  classical
  have : IsGalois K ↥(L ⊔ K₀) := h0.isGalois_sup
  have : FiniteDimensional K ↥(L ⊔ K₀) := (FieldTheory.cond12_9_subgroup_props h0).1
  have hsup_eq : L ⊔ K₀' = (L ⊔ K₀) ⊔ K₀' := by rw [sup_assoc, sup_eq_right.mpr hK₀_le]
  have hgal_sup : IsGalois K ↥(L ⊔ K₀') := by
    have : Algebra.IsSeparable K ↥(L ⊔ K₀') := ⟨fun x ↦ by
      have hx := mem_separableClosure_iff.mp
        ((sup_le hL_sep (hK₀'_Kr.trans (absoluteRamificationField_le_separableClosure K))) x.2)
      rwa [IsSeparable, ← minpoly.algHom_eq (L ⊔ K₀').val Subtype.val_injective]⟩
    have : Normal K ↥(L ⊔ K₀') := IntermediateField.normal_iff_forall_map_le'.mpr fun σ ↦ by
      let F : IntermediateField K (AlgebraicClosure K) :=
        { carrier := {x | σ x ∈ L ⊔ K₀'}
          algebraMap_mem' := fun c ↦ by
            change σ _ ∈ L ⊔ K₀'; rw [σ.commutes]; exact (L ⊔ K₀').algebraMap_mem c
          add_mem' := fun ha hb ↦ by
            change σ _ ∈ L ⊔ K₀'; rw [map_add]; exact (L ⊔ K₀').add_mem ha hb
          mul_mem' := fun ha hb ↦ by
            change σ _ ∈ L ⊔ K₀'; rw [map_mul]; exact (L ⊔ K₀').mul_mem ha hb
          inv_mem' := fun _ ha ↦ by
            change σ _ ∈ L ⊔ K₀'; rw [map_inv₀]; exact (L ⊔ K₀').inv_mem ha }
      have hle : L ⊔ K₀' ≤ F := by
        rw [hsup_eq]; refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · exact (sup_le_sup_left hK₀_le L)
            (IntermediateField.normal_iff_forall_map_le'.mp inferInstance σ ⟨x, hx, rfl⟩)
        · exact (le_sup_right : K₀' ≤ L ⊔ K₀')
            (IntermediateField.normal_iff_forall_map_le'.mp inferInstance σ ⟨x, hx, rfl⟩)
      rintro _ ⟨x, hx, rfl⟩; exact hle hx
    exact ⟨⟩
  have hfin_sup_K : FiniteDimensional K ↥(L ⊔ K₀') := by
    let B₁ := Module.finBasis K ↥(L ⊔ K₀); let B₂ := Module.finBasis K K₀'
    let s : Finset (AlgebraicClosure K) :=
      (Finset.univ.image fun i ↦ (B₁ i).1) ∪ (Finset.univ.image fun j ↦ (B₂ j).1)
    have hEq : L ⊔ K₀' = IntermediateField.adjoin K (s : Set (AlgebraicClosure K)) := by
      refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_)
      · rw [hsup_eq]; refine sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · have h := congrArg (L ⊔ K₀).val (B₁.sum_repr ⟨x, hx⟩).symm
          rw [map_sum] at h; simp only [map_smul] at h
          rw [show x = ∑ i, algebraMap K _ (B₁.repr ⟨x, hx⟩ i) * (B₁ i).1 by
            simpa only [Algebra.smul_def, IntermediateField.coe_val] using h]
          exact sum_mem fun i _ ↦ (IntermediateField.adjoin K _).mul_mem
            ((IntermediateField.adjoin K _).algebraMap_mem _)
            (IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
              (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))))
        · have h := congrArg K₀'.val (B₂.sum_repr ⟨x, hx⟩).symm
          rw [map_sum] at h; simp only [map_smul] at h
          rw [show x = ∑ j, algebraMap K _ (B₂.repr ⟨x, hx⟩ j) * (B₂ j).1 by
            simpa only [Algebra.smul_def, IntermediateField.coe_val] using h]
          exact sum_mem fun j _ ↦ (IntermediateField.adjoin K _).mul_mem
            ((IntermediateField.adjoin K _).algebraMap_mem _)
            (IntermediateField.subset_adjoin K _ (Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
          exact (sup_le_sup_left hK₀_le L) (B₁ i).2
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
          exact (le_sup_right : K₀' ≤ L ⊔ K₀') (B₂ j).2
    rw [hEq]; exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let E' := IntermediateField.extendScalars (le_sup_right : K₀' ≤ L ⊔ K₀')
  let eE' : ↥(L ⊔ K₀') ≃ₐ[K] E' :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K E' := eE'.toLinearEquiv.finiteDimensional
  have : IsGalois K E' := IsGalois.of_algEquiv eE'
  let E₀ := IntermediateField.extendScalars (le_sup_right : K₀ ≤ L ⊔ K₀)
  have hle : L ⊔ K₀ ≤ L ⊔ K₀' := sup_le_sup_left hK₀_le L
  let L₀_in := IntermediateField.restrict hle
  let eL₀ : ↥(L ⊔ K₀) ≃ₐ[K] ↥L₀_in :=
    { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, (IntermediateField.mem_restrict _ _).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1.1, (IntermediateField.mem_restrict _ _).mp x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : IsGalois K L₀_in := IsGalois.of_algEquiv eL₀
  let toK : (E' ≃ₐ[K₀'] E') → (↥(L ⊔ K₀') ≃ₐ[K] ↥(L ⊔ K₀')) := fun σ ↦
    { σ.toRingEquiv with commutes' := fun c ↦ σ.commutes (algebraMap K K₀' c) }
  let resFun (σ : E' ≃ₐ[K₀'] E') : ↥(L ⊔ K₀) ≃ₐ[K] ↥(L ⊔ K₀) :=
    eL₀.trans (((toK σ).restrictNormal ↥L₀_in).trans eL₀.symm)
  have hresFun_val : ∀ (σ : E' ≃ₐ[K₀'] E') (z : ↥(L ⊔ K₀)),
      (resFun σ z).1 = (σ ⟨z.1, hle z.2⟩).1 := fun σ z ↦
    congrArg (Subtype.val : ↥(L ⊔ K₀') → AlgebraicClosure K)
      (AlgEquiv.restrictNormal_commutes (toK σ) L₀_in (eL₀ z))
  let resE : (E' ≃ₐ[K₀'] E') →* (E₀ ≃ₐ[K₀] E₀) :=
    { toFun := fun σ ↦
        { (resFun σ).toRingEquiv with
          commutes' := fun k ↦ Subtype.ext <|
            (hresFun_val σ (algebraMap K₀ E₀ k)).trans
              (congrArg (Subtype.val : E' → AlgebraicClosure K) (σ.commutes ⟨k.1, hK₀_le k.2⟩)) }
      map_one' := AlgEquiv.ext fun x ↦ Subtype.ext <| hresFun_val 1 x
      map_mul' := fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ Subtype.ext <|
        (hresFun_val (σ₁ * σ₂) x).trans <|
          (congrArg (fun z : E' ↦ (σ₁ z).1) (show (σ₂ ⟨x.1, hle x.2⟩ : E') =
            ⟨(resFun σ₂ x).1, hle (resFun σ₂ x).2⟩ from
              Subtype.ext (hresFun_val σ₂ x).symm)).trans
            (hresFun_val σ₁ (resFun σ₂ x)).symm }
  have hresE_inj : Function.Injective resE := fun σ₁ σ₂ h12 ↦ by
    suffices h1 : ∀ σ : E' ≃ₐ[K₀'] E', resE σ = 1 → σ = 1 from
      inv_mul_eq_one.mp (h1 (σ₁⁻¹ * σ₂) (by rw [map_mul, map_inv, h12, inv_mul_cancel]))
    intro σ hσ
    let F : IntermediateField K (AlgebraicClosure K) :=
      { carrier := {x | ∃ hx : x ∈ L ⊔ K₀', (σ ⟨x, hx⟩).1 = x}
        algebraMap_mem' := fun a ↦ ⟨(L ⊔ K₀').algebraMap_mem a,
          congrArg Subtype.val (σ.commutes (algebraMap K K₀' a))⟩
        add_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨(L ⊔ K₀').add_mem hx hy, by
          change (σ (⟨_, hx⟩ + ⟨_, hy⟩)).1 = _; rw [map_add]; exact congrArg₂ (· + ·) hfx hfy⟩
        mul_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ ↦ ⟨(L ⊔ K₀').mul_mem hx hy, by
          change (σ (⟨_, hx⟩ * ⟨_, hy⟩)).1 = _; rw [map_mul]; exact congrArg₂ (· * ·) hfx hfy⟩
        inv_mem' := fun _ ⟨hx, hfx⟩ ↦ ⟨(L ⊔ K₀').inv_mem hx, by
          change (σ ⟨_, hx⟩⁻¹).1 = _; rw [map_inv₀]; exact congrArg Inv.inv hfx⟩ }
    have hL_sup' : L ≤ L ⊔ K₀' := le_sup_left
    have hL_sup₀ : L ≤ L ⊔ K₀ := le_sup_left
    have hK₀'_sup : K₀' ≤ L ⊔ K₀' := le_sup_right
    have hLF : L ⊔ K₀' ≤ F := sup_le
      (fun x hx ↦ ⟨hL_sup' hx,
        (hresFun_val σ ⟨x, hL_sup₀ hx⟩).symm.trans
          (congrArg (fun τ : E₀ ≃ₐ[K₀] E₀ ↦ (τ ⟨x, hL_sup₀ hx⟩).1) hσ)⟩)
      (fun x hx ↦ ⟨hK₀'_sup hx, congrArg Subtype.val (σ.commutes ⟨x, hx⟩)⟩)
    exact AlgEquiv.ext fun x ↦ Subtype.ext (hLF x.2).2
  exact
    { isGalois_K' := inferInstance
      inf_eq_bot := le_bot_iff.mp ((inf_le_inf_left L hK₀'_Kr).trans hL_inf.le)
      isGalois_sup := hgal_sup
      finiteDimensional_sup := Module.Finite.of_restrictScalars_finite K K₀' E'
      isGalois_sup_K' := IsGalois.tower_top_of_isGalois K K₀' E'
      comm_gal := ⟨⟨fun a b ↦ hresE_inj (by rw [map_mul, map_mul, h0.comm_gal.is_comm.comm])⟩⟩
      pow_gal := fun σ ↦ hresE_inj (by rw [map_pow, map_one, h0.pow_gal]) }

private lemma ramificationIdx_and_inertiaDeg_eq_one_of_isImmediate
    {k K₀ F K : Type u} [Field k] [Field K₀] [Field F] [Field K]
    [Algebra k K₀] [Algebra K₀ F] [Algebra k F] [Algebra F K] [Algebra k K]
    [IsScalarTower k K₀ F] [IsScalarTower k F K]
    [ValuativeRel k] [ValuativeRel K₀] [ValuativeRel F] [ValuativeRel K]
    [ValuativeExtension k K₀] [ValuativeExtension K₀ F] [ValuativeExtension k F]
    [ValuativeExtension F K] [ValuativeExtension k K]
    (himm : ValuativeExtension.IsImmediate k K) :
    ValuativeExtension.ramificationIdx K₀ F = 1 ∧ ValuativeExtension.inertiaDeg K₀ F = 1 := by
  have he : Function.Surjective (ValuativeExtension.mapValueGroupWithZero K₀ F) := fun γ ↦ by
    obtain ⟨δ, hδ⟩ := himm.1 (ValuativeExtension.mapValueGroupWithZero F K γ)
    have hδ' : ValuativeExtension.mapValueGroupWithZero k F δ = γ :=
      (ValuativeExtension.mapValueGroupWithZero_strictMono (A := F) (B := K)).injective <|
        (congrArg (fun f : _ →*₀ _ ↦ f δ)
          (ValuativeExtension.mapValueGroupWithZero_comp (K := k) (F := F) (L := K))).trans hδ
    exact ⟨ValuativeExtension.mapValueGroupWithZero k K₀ δ,
      (congrArg (fun f : _ →*₀ _ ↦ f δ)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := k) (F := K₀) (L := F))).trans hδ'⟩
  have hf : Function.Surjective (algebraMap 𝓀[K₀] 𝓀[F]) := fun α ↦ by
    obtain ⟨β, hβ⟩ := himm.2 (algebraMap 𝓀[F] 𝓀[K] α)
    have hβ' : algebraMap 𝓀[k] 𝓀[F] β = α := (algebraMap 𝓀[F] 𝓀[K]).injective <| by
      rw [← IsScalarTower.algebraMap_apply 𝓀[k] 𝓀[F] 𝓀[K], hβ]
    exact ⟨algebraMap 𝓀[k] 𝓀[K₀] β, by
      rw [← IsScalarTower.algebraMap_apply 𝓀[k] 𝓀[K₀] 𝓀[F], hβ']⟩
  refine ⟨ValuativeExtension.ramificationIdx_eq_one_iff.mpr he, ?_⟩
  rw [ValuativeExtension.inertiaDeg]
  exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[K₀] 𝓀[F])
    ⟨(algebraMap 𝓀[K₀] 𝓀[F]).injective, hf⟩).symm.finrank_eq.trans (Module.finrank_self 𝓀[K₀])

/-- Helper for Kuhlmann Theorem 13.24. -/
lemma mem_bot_of_φ_mem_K {k K : Type u} [Field k] [Field K] [Algebra k K]
    [ValuativeRel k] [ValuativeRel K] [ValuativeExtension k K]
    [IsHenselian k] [IsHenselian K] (himm : ValuativeExtension.IsImmediate k K)
    (φ : AlgebraicClosure k →+* AlgebraicClosure K)
    (hφ : φ.comp (algebraMap k (AlgebraicClosure k)) =
      (algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))
    {x : AlgebraicClosure k} (hx : x ∈ absoluteRamificationField k)
    {y : K} (hxy : φ x = algebraMap K (AlgebraicClosure K) y) :
    x ∈ (⊥ : IntermediateField k (AlgebraicClosure k)) := by
  let F : IntermediateField k (AlgebraicClosure k) := IntermediateField.adjoin k {x}
  have hF_le : F ≤ absoluteRamificationField k :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have hF_fin : FiniteDimensional k F := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  let M : IntermediateField k (AlgebraicClosure k) :=
    { carrier := {z | ∃ w : K, φ z = algebraMap K (AlgebraicClosure K) w}
      algebraMap_mem' := fun a ↦ ⟨algebraMap k K a, RingHom.congr_fun hφ a⟩
      add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂, by rw [map_add, map_add, h₁, h₂]⟩
      mul_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ * w₂, by rw [map_mul, map_mul, h₁, h₂]⟩
      inv_mem' := fun _ ⟨w, hw⟩ ↦ ⟨w⁻¹, by rw [map_inv₀, map_inv₀, hw]⟩ }
  have hFM : F ≤ M := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ⟨y, hxy⟩)
  let F' := IntermediateField.extendScalars
    (bot_le : (⊥ : IntermediateField k (AlgebraicClosure k)) ≤ F)
  choose ψFun hψFun using fun z : F' ↦ hFM z.2
  have hinjK := (algebraMap K (AlgebraicClosure K)).injective
  let ψ : F' →+* K :=
    { toFun := ψFun, map_one' := hinjK (by rw [← hψFun, map_one]; exact map_one φ)
      map_mul' := fun a b ↦ hinjK (by rw [map_mul, ← hψFun, ← hψFun, ← hψFun]; exact map_mul φ _ _)
      map_zero' := hinjK (by rw [← hψFun, map_zero]; exact map_zero φ)
      map_add' := fun a b ↦ hinjK (by
        rw [map_add, ← hψFun, ← hψFun, ← hψFun]; exact map_add φ _ _) }
  let := absoluteValuativeRel k; have := absoluteValuativeExtension k
  let := ValuativeRel.comap
    (algebraMap (⊥ : IntermediateField k (AlgebraicClosure k)) (AlgebraicClosure k))
  let := ValuativeRel.comap (algebraMap F' (AlgebraicClosure k))
  have : ValuativeExtension k (⊥ : IntermediateField k (AlgebraicClosure k)) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have : ValuativeExtension (⊥ : IntermediateField k (AlgebraicClosure k)) F' :=
    ValuativeExtension.valuativeExtension_extendScalars bot_le
  have : ValuativeExtension k F' := ValuativeExtension.valuativeExtension_of_intermediateField _
  have hcomap : @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (absoluteValuativeRel K) φ =
      absoluteValuativeRel k := by
    let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let w : extensions k (AlgebraicClosure k) := ⟨ValuativeRel.comap φ, by
      let := ValuativeRel.comap φ
      exact ⟨fun a b ↦ by
        rw [ValuativeRel.comap_vle_iff]
        have ha : φ (algebraMap k _ a) = algebraMap K _ (algebraMap k K a) :=
          RingHom.congr_fun hφ a
        have hb : φ (algebraMap k _ b) = algebraMap K _ (algebraMap k K b) :=
          RingHom.congr_fun hφ b
        rw [ha, hb, ValuativeExtension.vle_iff_vle (A := K) (B := AlgebraicClosure K),
          ValuativeExtension.vle_iff_vle (A := k) (B := K)]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian k w).symm
  have ⟨he1, hf1⟩ :
      ValuativeExtension.ramificationIdx (⊥ : IntermediateField k (AlgebraicClosure k)) F' = 1 ∧
      ValuativeExtension.inertiaDeg (⊥ : IntermediateField k (AlgebraicClosure k)) F' = 1 := by
    let : Algebra F' K := ψ.toAlgebra
    have : IsScalarTower k F' K := IsScalarTower.of_algebraMap_eq fun a ↦ hinjK <| by
      change algebraMap K (AlgebraicClosure K) (algebraMap k K a) =
        algebraMap K (AlgebraicClosure K) (ψFun (algebraMap k F' a))
      rw [← hψFun]; exact (RingHom.congr_fun hφ a).symm
    have : ValuativeExtension F' K := ⟨fun a b ↦ by
      let := absoluteValuativeRel K; have := absoluteValuativeExtension K
      rw [← ValuativeExtension.vle_iff_vle (A := K) (B := AlgebraicClosure K)]
      change (absoluteValuativeRel K).vle (algebraMap K _ (ψFun a))
        (algebraMap K _ (ψFun b)) ↔ a ≤ᵥ b
      rw [← hψFun a, ← hψFun b, ValuativeRel.comap_vle_iff]
      change (absoluteValuativeRel K).vle (φ a.1) (φ b.1) ↔ (absoluteValuativeRel k).vle a.1 b.1
      rw [← hcomap]
      let := ValuativeRel.comap φ
      rw [ValuativeRel.comap_vle_iff]⟩
    exact ramificationIdx_and_inertiaDeg_eq_one_of_isImmediate
      (k := k) (K₀ := (⊥ : IntermediateField k (AlgebraicClosure k))) (F := F') (K := K) himm
  let eF : F ≃ₐ[k] F' :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : FiniteDimensional k F' := eF.toLinearEquiv.finiteDimensional
  have : FiniteDimensional (⊥ : IntermediateField k (AlgebraicClosure k)) F' :=
    Module.Finite.of_restrictScalars_finite k (⊥ : IntermediateField k (AlgebraicClosure k)) F'
  have hdeg :=
    ValuativeExtension.finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
      (K := k) (K₀ := (⊥ : IntermediateField k (AlgebraicClosure k))) (K₁ := F) bot_le hF_le
  rw [he1, hf1, mul_one] at hdeg
  have hxF' : x ∈ extendScalars (bot_le : (⊥ : IntermediateField k (AlgebraicClosure k)) ≤ F) :=
    IntermediateField.mem_adjoin_simple_self k x
  rw [IntermediateField.finrank_eq_one_iff.mp hdeg] at hxF'
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hxF'; exact hc ▸ c.2


end ValuativeRel
