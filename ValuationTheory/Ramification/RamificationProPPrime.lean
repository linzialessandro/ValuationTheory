/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationRestrict
public import ValuationTheory.Henselian.DecompositionFieldProps
public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Defect.Defectless

/-!
# Consequences of ramification field restriction (Kuhlmann, Corollaries 7.21–7.22)

Let `(L/K, v)` be a normal algebraic extension of valued fields (arbitrary degree, rank, and
characteristic, separable or inseparable), with decomposition field `Z`, inertia field `T`,
ramification field `V`, and `p = ringExpChar 𝓀[K]`.

This file proves:

* **Kuhlmann, Corollary 7.21**
  (`ValuativeExtension.isProPPrimeGroup_gal_inertiaField_over_decompositionField`,
  `ValuativeExtension.isProPPrimeGroup_gal_ramificationField_over_decompositionField`):
  if `𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]` is a pro-`p'`-group, then `Gal(T/Z)` and `Gal(V/Z)` are pro-`p'`-groups.
* **Kuhlmann, Corollary 7.22**
  (`finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_ramificationField_eq_top`,
  `finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField`,
  `isDefectlessIn_of_le_ramificationField`,
  `natCard_extensions_eq_one_of_decompositionField_le`):
  for any finite normal extension `K ≤ K₀ ≤ K₁ ≤ V`, `[K₁ : K₀] = e · f · g` (so `K₁/K₀` is
  defectless), and `g = 1` whenever `Z ≤ K₀`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Corollaries 7.21 and 7.22.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Corollary721Helpers

/-- The intersection of two normal intermediate fields is normal. -/
private theorem normal_inf {F L : Type*} [Field F] [Field L] [Algebra F L] [Normal F L]
    (M₁ M₂ : IntermediateField F L) [Normal F M₁] [Normal F M₂] :
    Normal F (M₁ ⊓ M₂ : IntermediateField F L) := by
  classical
  rw [normal_iff]
  intro x
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  refine ⟨hint, ?_⟩
  have h1 : ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).Splits ↔
      ((minpoly F x).map (algebraMap F L)).Splits ∧
        ∀ r : L, Polynomial.aeval r (minpoly F x) = 0 → r ∈ M₁ ⊓ M₂ := by
    have hsplitL : ((minpoly F x).map (algebraMap F L)).Splits := by
      have hmx : minpoly F x = minpoly F (x : L) :=
        (minpoly.algHom_eq (M₁ ⊓ M₂ : IntermediateField F L).val
          (M₁ ⊓ M₂ : IntermediateField F L).val.injective x).symm
      rw [hmx]
      exact Normal.splits ‹Normal F L› (x : L)
    constructor
    · intro hs
      refine ⟨hsplitL, fun r hr ↦ ?_⟩
      have hroots : r ∈ ((minpoly F x).map (algebraMap F L)).roots :=
        (Polynomial.mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint))).mpr
          (by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hr)
      have hmap : (minpoly F x).map (algebraMap F L) =
          ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).map
            (M₁ ⊓ M₂ : IntermediateField F L).val.toRingHom := by
        rw [Polynomial.map_map]; rfl
      rw [hmap, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree
        (M₁ ⊓ M₂ : IntermediateField F L).val.injective
        (Polynomial.Splits.natDegree_eq_card_roots hs).symm] at hroots
      obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hroots
      exact hy ▸ y.2
    · rintro ⟨_, hmem⟩
      rw [Polynomial.splits_iff_card_roots]
      have hcardL := Polynomial.Splits.natDegree_eq_card_roots hsplitL
      have hle : ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).roots.card ≤
          ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).natDegree :=
        Polynomial.card_roots' _
      have hdeg_eq :
          ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).natDegree =
          ((minpoly F x).map (algebraMap F L)).natDegree := by
        simp [Polynomial.natDegree_map]
      apply le_antisymm hle
      rw [hdeg_eq, hcardL]
      let ι := (M₁ ⊓ M₂ : IntermediateField F L).val
      have hmap : (minpoly F x).map (algebraMap F L) =
          ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).map
            ι.toRingHom := by
        rw [Polynomial.map_map]; rfl
      have hsub : ((minpoly F x).map (algebraMap F L)).roots ≤
          (((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).roots).map ι := by
        rw [Multiset.le_iff_count]
        intro r
        by_cases hr : r ∈ ((minpoly F x).map (algebraMap F L)).roots
        · have hroot0 : Polynomial.aeval r (minpoly F x) = 0 := by
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
            exact (Polynomial.mem_roots (Polynomial.map_monic_ne_zero (minpoly.monic hint))).mp hr
          let r' : (M₁ ⊓ M₂ : IntermediateField F L) := ⟨r, hmem r hroot0⟩
          have hcnt : Multiset.count r
              ((((minpoly F x).map
                  (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).roots).map ι) =
              Multiset.count r'
                ((minpoly F x).map (algebraMap F (M₁ ⊓ M₂ : IntermediateField F L))).roots := by
            exact Multiset.count_map_eq_count' ι _ ι.injective r'
          rw [hcnt, Polynomial.count_roots, Polynomial.count_roots, hmap]
          exact (Polynomial.eq_rootMultiplicity_map ι.injective r').ge
        · rw [Multiset.count_eq_zero.mpr hr]
          exact Nat.zero_le _
      exact (Multiset.card_le_card hsub).trans_eq (Multiset.card_map _ _)
  rw [h1]
  have hmx : minpoly F x = minpoly F (x : L) :=
    (minpoly.algHom_eq (M₁ ⊓ M₂ : IntermediateField F L).val
      (M₁ ⊓ M₂ : IntermediateField F L).val.injective x).symm
  refine ⟨by rw [hmx]; exact Normal.splits ‹Normal F L› (x : L), fun r hr ↦ ?_⟩
  rw [hmx] at hr
  have hmem_of_norm : ∀ (M : IntermediateField F L) [Normal F M], (x : L) ∈ M → r ∈ M := by
    intro M hM hxM
    have hsplitM : ((minpoly F (⟨x.1, hxM⟩ : M)).map (algebraMap F M)).Splits :=
      Normal.splits hM ⟨x.1, hxM⟩
    have hmM : minpoly F (⟨x.1, hxM⟩ : M) = minpoly F (x : L) :=
      (minpoly.algHom_eq M.val M.val.injective ⟨x.1, hxM⟩).symm
    have hroots : r ∈ ((minpoly F (x : L)).map (algebraMap F L)).roots :=
      (Polynomial.mem_roots (Polynomial.map_monic_ne_zero
        (minpoly.monic (Algebra.IsIntegral.isIntegral (x : L))))).mpr
        (by rw [Polynomial.IsRoot.def, Polynomial.eval_map]; exact hr)
    have hmap : (minpoly F (x : L)).map (algebraMap F L) =
        ((minpoly F (⟨x.1, hxM⟩ : M)).map (algebraMap F M)).map M.val.toRingHom := by
      rw [hmM, Polynomial.map_map]; rfl
    rw [hmap, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree M.val.injective
      (Polynomial.Splits.natDegree_eq_card_roots hsplitM).symm] at hroots
    obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hroots
    exact hy ▸ y.2
  exact ⟨hmem_of_norm M₁ x.2.1, hmem_of_norm M₂ x.2.2⟩

/-- In a Galois tower `F → E → L`, if `Gal(E/F)` and `Gal(L/E)` are pro-`p'`-groups, then so is
`Gal(L/F)`. -/
private theorem isProPPrimeGroup_gal_of_tower
    {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
    [IsGalois F E] [IsGalois F L] [IsGalois E L] {p : ℕ}
    (hFE : ValuativeRel.IsProPPrimeGroup p (E ≃ₐ[F] E))
    (hEL : ValuativeRel.IsProPPrimeGroup p (L ≃ₐ[E] L)) :
    ValuativeRel.IsProPPrimeGroup p (L ≃ₐ[F] L) := by
  rw [ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois]
  intro M hM_fin hM_gal
  rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank F M]
  let E_in_L : IntermediateField F L := (IsScalarTower.toAlgHom F E L).fieldRange
  let eE : E ≃ₐ[F] E_in_L := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F E L)
  have hgal_Ein : IsGalois F E_in_L :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable F (eE.symm x)
            simpa [IsSeparable, minpoly.algHom_eq eE.toAlgHom eE.injective] using h }
      to_normal := Normal.of_algEquiv eE }
  let M₀ : IntermediateField F L := M ⊓ E_in_L
  let M_M₀ := IntermediateField.extendScalars (inf_le_left : M₀ ≤ M)
  let eMM₀ : M_M₀ ≃ₐ[F] M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hfin_MM₀_F : FiniteDimensional F M_M₀ := eMM₀.symm.toLinearEquiv.finiteDimensional
  have hgal_MM₀_F : IsGalois F M_M₀ :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable F (eMM₀ x)
            simpa [IsSeparable, minpoly.algHom_eq eMM₀.toAlgHom eMM₀.injective] using h }
      to_normal := Normal.of_algEquiv eMM₀.symm }
  have hfin_M₀ : FiniteDimensional F M₀ := FiniteDimensional.left F M₀ M_M₀
  have hfin_MM₀ : FiniteDimensional M₀ M_M₀ := FiniteDimensional.right F M₀ M_M₀
  have hgal_M₀ : IsGalois F M₀ :=
    { to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable F M₀ M_M₀
      to_normal := normal_inf M E_in_L }
  -- (1) [M₀ : F] is coprime to p via embedding M₀ → E
  let M₀E : IntermediateField F E :=
    { carrier := {x : E | algebraMap E L x ∈ M₀}
      mul_mem' := fun hx hy ↦ by
        change algebraMap E L (_ * _) ∈ M₀; rw [map_mul]; exact M₀.mul_mem hx hy
      one_mem' := by change algebraMap E L 1 ∈ M₀; rw [map_one]; exact M₀.one_mem
      add_mem' := fun hx hy ↦ by
        change algebraMap E L (_ + _) ∈ M₀; rw [map_add]; exact M₀.add_mem hx hy
      zero_mem' := by change algebraMap E L 0 ∈ M₀; rw [map_zero]; exact M₀.zero_mem
      inv_mem' := fun _ hx ↦ by
        change algebraMap E L _⁻¹ ∈ M₀; rw [map_inv₀]; exact M₀.inv_mem hx
      algebraMap_mem' := fun c ↦ by
        change algebraMap E L (algebraMap F E c) ∈ M₀
        rw [← IsScalarTower.algebraMap_apply F E L]; exact M₀.algebraMap_mem c }
  have eM₀ : M₀E ≃ₐ[F] M₀ :=
    { toFun := fun x ↦ ⟨algebraMap E L x.1, x.2⟩
      invFun := fun y ↦ ⟨eE.symm ⟨y.1, y.2.2⟩, by
        change algebraMap E L (eE.symm ⟨y.1, y.2.2⟩) ∈ M₀
        have h : algebraMap E L (eE.symm ⟨y.1, y.2.2⟩) = y.1 :=
          congrArg Subtype.val (eE.apply_symm_apply ⟨y.1, y.2.2⟩)
        rw [h]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext <| (algebraMap E L).injective <|
        congrArg Subtype.val (eE.apply_symm_apply ⟨algebraMap E L x.1, x.2.2⟩)
      right_inv := fun y ↦ Subtype.ext <| by
        have h1 : (eE (eE.symm ⟨y.1, y.2.2⟩) : L) = algebraMap E L (eE.symm ⟨y.1, y.2.2⟩) := rfl
        exact h1.symm.trans (congrArg Subtype.val (eE.apply_symm_apply ⟨y.1, y.2.2⟩))
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply F E L c).symm }
  have hfin_M₀E : FiniteDimensional F M₀E := eM₀.symm.toLinearEquiv.finiteDimensional
  have hgal_M₀E : IsGalois F M₀E :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable F (eM₀ x)
            simpa [IsSeparable, minpoly.algHom_eq eM₀.toAlgHom eM₀.injective] using h }
      to_normal := Normal.of_algEquiv eM₀.symm }
  have hcop1 : Nat.Coprime (Module.finrank F M₀) p := by
    rw [← eM₀.toLinearEquiv.finrank_eq, ← IsGalois.card_aut_eq_finrank F M₀E]
    have hpro :=
      (ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois.mp hFE) M₀E hfin_M₀E hgal_M₀E
    exact ValuativeRel.isPPrimeGroup_iff_coprime_card.mp hpro
  -- (2) [M_M₀ : M₀] is coprime to p via continuous surjection Gal(L/E) →* Gal(M_M₀/M₀)
  have hgal_MM₀ : IsGalois M₀ M_M₀ := IsGalois.tower_top_of_isGalois F M₀ M_M₀
  let φ : (L ≃ₐ[E] L) →* (M_M₀ ≃ₐ[M₀] M_M₀) :=
    { toFun := fun σ ↦
        let σM' : M_M₀ ≃ₐ[F] M_M₀ :=
          (eMM₀.trans (AlgEquiv.restrictNormalHom M (σ.restrictScalars F))).trans eMM₀.symm
        { toRingEquiv := σM'.toRingEquiv
          commutes' := fun x ↦ Subtype.ext <| by
            have hrc := AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) M ⟨x.1, x.2.1⟩
            obtain ⟨e, he⟩ := x.2.2
            have hfix : σ x.1 = x.1 := by rw [← he]; exact σ.commutes e
            exact hrc.trans hfix }
      map_one' := by
        ext x
        exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F (1 : L ≃ₐ[E] L)) M
          ⟨x.1, x.2⟩
      map_mul' := fun σ τ ↦ by
        ext x
        change ((AlgEquiv.restrictNormalHom M ((σ * τ).restrictScalars F)) ⟨x.1, x.2⟩ : L) =
          ((AlgEquiv.restrictNormalHom M (σ.restrictScalars F))
            ((AlgEquiv.restrictNormalHom M (τ.restrictScalars F)) ⟨x.1, x.2⟩) : L)
        have h1 : (σ * τ).restrictScalars F = σ.restrictScalars F * τ.restrictScalars F :=
          AlgEquiv.ext fun _ ↦ rfl
        rw [h1, map_mul]
        rfl }
  have hφ_cont : Continuous φ := by
    have : DiscreteTopology (M_M₀ ≃ₐ[M₀] M_M₀) := Finite.instDiscreteTopology
    have hker_open : IsOpen (φ.ker : Set (L ≃ₐ[E] L)) := by
      classical
      let b := Module.finBasis F M_M₀
      let ME : IntermediateField E L := IntermediateField.adjoin E (Set.range fun i ↦ (b i : L))
      have hME_fin : FiniteDimensional E ME :=
        IntermediateField.finiteDimensional_adjoin fun z _ ↦
          (Algebra.IsAlgebraic.isAlgebraic (R := E) z).isIntegral
      have hME_open : IsOpen (ME.fixingSubgroup : Set (L ≃ₐ[E] L)) :=
        (InfiniteGalois.isOpen_iff_finite ME).mpr hME_fin
      have hle : ME.fixingSubgroup ≤ φ.ker := by
        intro σ hσ
        rw [MonoidHom.mem_ker]
        ext x
        have hspan : x ∈ Submodule.span F (Set.range b) := by rw [b.span_eq]; trivial
        have hfix : ∀ y ∈ Submodule.span F (Set.range b), σ y.1 = y.1 := by
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · rintro _ ⟨i, rfl⟩
            exact (IntermediateField.mem_fixingSubgroup_iff ME σ).mp hσ _
              (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩)
          · exact map_zero σ
          · intro u v _ _ hu hv
            change σ (u.1 + v.1) = u.1 + v.1
            rw [map_add, hu, hv]
          · intro c u _ hu
            have hsmul : ((c • u : M_M₀) : L) = algebraMap F L c * u.1 := by
              rw [Algebra.smul_def]; rfl
            rw [hsmul, map_mul, IsScalarTower.algebraMap_apply F E L, σ.commutes, hu]
        exact (AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) M ⟨x.1, x.2⟩).trans
          (hfix x hspan)
      exact Subgroup.isOpen_mono hle hME_open
    rw [continuous_discrete_rng]
    intro g
    by_cases hg : ∃ σ, φ σ = g
    · obtain ⟨σ, rfl⟩ := hg
      have hset : φ ⁻¹' {φ σ} = (fun τ ↦ τ * σ⁻¹) ⁻¹' (φ.ker : Set _) := by
        ext τ
        simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
          map_mul, map_inv, mul_inv_eq_one]
      rw [hset]
      exact hker_open.preimage (continuous_mul_const σ⁻¹)
    · have hempty : φ ⁻¹' {g} = ∅ := Set.eq_empty_of_forall_notMem fun σ hσ ↦ hg ⟨σ, hσ⟩
      rw [hempty]
      exact isOpen_empty
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top]
    have hfix_bot : IntermediateField.fixedField φ.range = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxE : x.1 ∈ E_in_L := by
        have hfixL : ∀ σ : L ≃ₐ[E] L, σ x.1 = x.1 := fun σ ↦ by
          have h1 := (IntermediateField.mem_fixedField_iff φ.range x).mp hx (φ σ) ⟨σ, rfl⟩
          have hrc := AlgEquiv.restrictNormal_commutes (σ.restrictScalars F) M ⟨x.1, x.2⟩
          exact hrc.symm.trans (congrArg Subtype.val h1)
        obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp
          ((InfiniteGalois.mem_bot_iff_fixed x.1).mpr hfixL)
        exact ⟨e, he⟩
      exact IntermediateField.mem_bot.mpr ⟨⟨x.1, ⟨x.2, hxE⟩⟩, rfl⟩
    have h1 := IntermediateField.fixingSubgroup_fixedField (F := M₀) (E := M_M₀) φ.range
    rw [hfix_bot, IntermediateField.fixingSubgroup_bot] at h1
    exact h1.symm
  have hpro_MM₀ : ValuativeRel.IsProPPrimeGroup p (M_M₀ ≃ₐ[M₀] M_M₀) :=
    hEL.of_continuous_surjective φ hφ_cont hφ_surj
  have : DiscreteTopology (M_M₀ ≃ₐ[M₀] M_M₀) := Finite.instDiscreteTopology
  have hcop2 : Nat.Coprime (Module.finrank M₀ M_M₀) p := by
    rw [← IsGalois.card_aut_eq_finrank M₀ M_M₀]
    exact ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp hpro_MM₀
  rw [← eMM₀.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank F M₀ M_M₀]
  exact hcop1.mul_left hcop2

/-- If `k₀ → k₁ → k₂ → k₃` is a tower of fields with `k₀ → k₁` surjective, `k₂ / k₁` finite Galois,
and `k₃ ≃ₐ[k₀] k₃` a pro-`p'`-group, then `[k₂ : k₁]` is coprime to `p`. -/
private theorem coprime_finrank_of_surjective_base_proPPrime
    {k₀ k₁ k₂ k₃ : Type*} [Field k₀] [Field k₁] [Field k₂] [Field k₃]
    [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂] [IsScalarTower k₀ k₁ k₂]
    [Algebra k₂ k₃] [Algebra k₁ k₃] [Algebra k₀ k₃]
    [IsScalarTower k₁ k₂ k₃] [IsScalarTower k₀ k₂ k₃] [IsScalarTower k₀ k₁ k₃]
    [FiniteDimensional k₁ k₂] [IsGalois k₁ k₂] [Normal k₀ k₃] {p : ℕ}
    (hsurj : Function.Surjective (algebraMap k₀ k₁))
    (hpro : ValuativeRel.IsProPPrimeGroup p (k₃ ≃ₐ[k₀] k₃)) :
    Nat.Coprime (Module.finrank k₁ k₂) p := by
  let R : IntermediateField k₀ k₃ := (IsScalarTower.toAlgHom k₀ k₂ k₃).fieldRange
  let eR : k₂ ≃ₐ[k₀] R := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k₀ k₂ k₃)
  have hfin01 : Module.finrank k₀ k₁ = 1 := by
    have e01 : k₀ ≃ₗ[k₀] k₁ :=
      LinearEquiv.ofBijective (Algebra.linearMap k₀ k₁)
        ⟨(algebraMap k₀ k₁).injective, hsurj⟩
    rw [← e01.finrank_eq, Module.finrank_self]
  have hfin01_fd : FiniteDimensional k₀ k₁ := Module.finite_of_finrank_pos (by omega)
  have hfin02 : FiniteDimensional k₀ k₂ := FiniteDimensional.trans k₀ k₁ k₂
  have hR_deg : Module.finrank k₀ R = Module.finrank k₁ k₂ := by
    rw [← eR.toLinearEquiv.finrank_eq, ← Module.finrank_mul_finrank k₀ k₁ k₂, hfin01, one_mul]
  have hR_fin : FiniteDimensional k₀ R := eR.toLinearEquiv.finiteDimensional
  have hcard_R : Nat.card (R ≃ₐ[k₀] R) = Module.finrank k₀ R := by
    let eR_ring : k₂ ≃+* R := eR.toRingEquiv
    have eAut : (k₂ ≃ₐ[k₁] k₂) ≃ (R ≃ₐ[k₀] R) :=
      { toFun := fun f ↦
          { toRingEquiv := (eR_ring.symm.trans f.toRingEquiv).trans eR_ring
            commutes' := fun c ↦ Subtype.ext <| by
              have h1 : eR_ring.symm (algebraMap k₀ R c) =
                  algebraMap k₁ k₂ (algebraMap k₀ k₁ c) := by
                apply eR_ring.injective
                rw [eR_ring.apply_symm_apply]
                apply Subtype.ext
                change algebraMap k₀ k₃ c =
                  algebraMap k₂ k₃ (algebraMap k₁ k₂ (algebraMap k₀ k₁ c))
                rw [← IsScalarTower.algebraMap_apply k₁ k₂ k₃,
                  ← IsScalarTower.algebraMap_apply k₀ k₁ k₃]
              change algebraMap k₂ k₃ (f (eR_ring.symm (algebraMap k₀ R c))) = algebraMap k₀ k₃ c
              rw [h1, f.commutes, ← IsScalarTower.algebraMap_apply k₁ k₂ k₃,
                ← IsScalarTower.algebraMap_apply k₀ k₁ k₃] }
        invFun := fun g ↦
          { toRingEquiv := (eR_ring.trans g.toRingEquiv).trans eR_ring.symm
            commutes' := fun c ↦ by
              obtain ⟨a, rfl⟩ := hsurj c
              apply eR_ring.injective
              change eR_ring (eR_ring.symm (g (eR_ring (algebraMap k₁ k₂ (algebraMap k₀ k₁ a))))) =
                eR_ring (algebraMap k₁ k₂ (algebraMap k₀ k₁ a))
              rw [eR_ring.apply_symm_apply]
              have h1 : eR_ring (algebraMap k₁ k₂ (algebraMap k₀ k₁ a)) = algebraMap k₀ R a :=
                Subtype.ext <| by
                  change algebraMap k₂ k₃ (algebraMap k₁ k₂ (algebraMap k₀ k₁ a)) =
                    algebraMap k₀ k₃ a
                  rw [← IsScalarTower.algebraMap_apply k₁ k₂ k₃,
                    ← IsScalarTower.algebraMap_apply k₀ k₁ k₃]
              rw [h1, g.commutes] }
        left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp
        right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp }
    rw [← Nat.card_congr eAut, IsGalois.card_aut_eq_finrank k₁ k₂, hR_deg]
  have hR_gal : IsGalois k₀ R := IsGalois.of_card_aut_eq_finrank k₀ R hcard_R
  have hpro_R : ValuativeRel.IsProPPrimeGroup p (R ≃ₐ[k₀] R) :=
    hpro.of_continuous_surjective (AlgEquiv.restrictNormalHom R)
      (InfiniteGalois.restrictNormalHom_continuous R)
      (AlgEquiv.restrictNormalHom_surjective k₃)
  have : DiscreteTopology (R ≃ₐ[k₀] R) := Finite.instDiscreteTopology
  have hcop := ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp hpro_R
  rwa [IsGalois.card_aut_eq_finrank k₀ R, hR_deg] at hcop

/-- Transport `IsProPPrimeGroup p (E₁ ≃ₐ[F₁] E₁)` along compatible ring isomorphisms
`eF : F₁ ≃+* F₂` and `eE : E₁ ≃+* E₂`. -/
private theorem isProPPrimeGroup_gal_of_ringEquiv
    {F₁ E₁ F₂ E₂ : Type*} [Field F₁] [Field E₁] [Field F₂] [Field E₂]
    [Algebra F₁ E₁] [Algebra F₂ E₂] [IsGalois F₁ E₁] [IsGalois F₂ E₂] {p : ℕ}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (hcomm : ∀ c : F₁, eE (algebraMap F₁ E₁ c) = algebraMap F₂ E₂ (eF c))
    (h : ValuativeRel.IsProPPrimeGroup p (E₁ ≃ₐ[F₁] E₁)) :
    ValuativeRel.IsProPPrimeGroup p (E₂ ≃ₐ[F₂] E₂) := by
  rw [ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois] at h ⊢
  intro M hM_fin hM_gal
  rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank F₂ M]
  let M₁ : IntermediateField F₁ E₁ :=
    { carrier := {x : E₁ | eE x ∈ M}
      mul_mem' := fun hx hy ↦ by change eE (_ * _) ∈ M; rw [map_mul]; exact M.mul_mem hx hy
      one_mem' := by change eE 1 ∈ M; rw [map_one]; exact M.one_mem
      add_mem' := fun hx hy ↦ by change eE (_ + _) ∈ M; rw [map_add]; exact M.add_mem hx hy
      zero_mem' := by change eE 0 ∈ M; rw [map_zero]; exact M.zero_mem
      inv_mem' := fun _ hx ↦ by change eE _⁻¹ ∈ M; rw [map_inv₀]; exact M.inv_mem hx
      algebraMap_mem' := fun c ↦ by change eE _ ∈ M; rw [hcomm]; exact M.algebraMap_mem (eF c) }
  let eM : M₁ ≃+* M :=
    { toFun := fun x ↦ ⟨eE x.1, x.2⟩
      invFun := fun y ↦ ⟨eE.symm y.1, by
        change eE (eE.symm y.1) ∈ M; rw [eE.apply_symm_apply]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext (eE.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eE.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eE _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eE _ _) }
  let b := Module.finBasis F₂ M
  let b₁ : Fin (Module.finrank F₂ M) → M₁ := fun i ↦ eM.symm (b i)
  have hb₁_li : LinearIndependent F₁ b₁ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hM : ∑ j, eF (g j) • b j = 0 := by
      have h1 := congrArg eM hg
      rw [map_zero, map_sum] at h1
      refine (Eq.trans ?_ h1)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      apply Subtype.ext
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap F₂ E₂ (eF (g j)) * (b j).1 = eE (algebraMap F₁ E₁ (g j) * (eM.symm (b j)).1)
      rw [map_mul, hcomm]
      congr 1
      exact (congrArg Subtype.val (eM.apply_symm_apply (b j))).symm
    exact eF.injective (by
      rw [map_zero]
      exact (Fintype.linearIndependent_iff.mp b.linearIndependent) (fun j ↦ eF (g j)) hM i)
  have hb₁_span : ⊤ ≤ Submodule.span F₁ (Set.range b₁) := by
    intro x _
    have hx : eM x ∈ Submodule.span F₂ (Set.range b) := by rw [b.span_eq]; trivial
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
    refine (Finsupp.mem_span_range_iff_exists_finsupp).mpr
      ⟨c.mapRange eF.symm (map_zero eF.symm), ?_⟩
    apply eM.injective
    rw [Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    refine (Eq.trans ?_ hc)
    refine Finsupp.sum_congr fun i _ ↦ ?_
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def]
    change eE (algebraMap F₁ E₁ (eF.symm (c i)) * (eM.symm (b i)).1) =
      algebraMap F₂ E₂ (c i) * (b i).1
    rw [map_mul, hcomm, eF.apply_symm_apply]
    congr 1
    exact congrArg Subtype.val (eM.apply_symm_apply (b i))
  let basisM₁ : Module.Basis (Fin (Module.finrank F₂ M)) F₁ M₁ := Module.Basis.mk hb₁_li hb₁_span
  have hdeg : Module.finrank F₁ M₁ = Module.finrank F₂ M := by
    rw [Module.finrank_eq_card_basis basisM₁, Fintype.card_fin]
  have hfin_M₁ : FiniteDimensional F₁ M₁ := Module.finite_of_finrank_pos (hdeg ▸ Module.finrank_pos)
  have hgal_M₁ : IsGalois F₁ M₁ := by
    let eAut : (M ≃ₐ[F₂] M) ≃ (M₁ ≃ₐ[F₁] M₁) :=
      { toFun := fun σ ↦
          { toRingEquiv := (eM.trans σ.toRingEquiv).trans eM.symm
            commutes' := fun c ↦ by
              apply eM.injective
              change eM (eM.symm (σ (eM (algebraMap F₁ M₁ c)))) = eM (algebraMap F₁ M₁ c)
              rw [eM.apply_symm_apply]
              have h1 : eM (algebraMap F₁ M₁ c) = algebraMap F₂ M (eF c) := Subtype.ext (hcomm c)
              rw [h1, σ.commutes] }
        invFun := fun σ ↦
          { toRingEquiv := (eM.symm.trans σ.toRingEquiv).trans eM
            commutes' := fun c ↦ by
              apply eM.symm.injective
              change eM.symm (eM (σ (eM.symm (algebraMap F₂ M c)))) = eM.symm (algebraMap F₂ M c)
              rw [eM.symm_apply_apply]
              have h1 : eM.symm (algebraMap F₂ M c) = algebraMap F₁ M₁ (eF.symm c) := by
                apply eM.injective
                rw [eM.apply_symm_apply]
                exact Subtype.ext
                  ((hcomm (eF.symm c)).trans (by rw [eF.apply_symm_apply]; rfl)).symm
              rw [h1, σ.commutes] }
        left_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp
        right_inv := fun _ ↦ AlgEquiv.ext fun _ ↦ by simp }
    exact IsGalois.of_card_aut_eq_finrank F₁ M₁
      (by rw [← Nat.card_congr eAut, IsGalois.card_aut_eq_finrank F₂ M, hdeg])
  rw [← hdeg, ← IsGalois.card_aut_eq_finrank F₁ M₁]
  exact ValuativeRel.isPPrimeGroup_iff_coprime_card.mp (h M₁ hfin_M₁ hgal_M₁)

end Corollary721Helpers

section Corollary721

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Corollary 7.21** (part 1): if `Aut(𝓀[L]/𝓀[K])` (equivalently
`Gal((𝓀[L]/𝓀[K])^sep / 𝓀[K])`) is a pro-`p'`-group for `p = ringExpChar 𝓀[K]`, then `Gal(T/Z)` is a
pro-`p'`-group. -/
theorem isProPPrimeGroup_gal_inertiaField_over_decompositionField
    (hres : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K]) (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])) :
    ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
      (IntermediateField.extendScalars
          (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))
        ≃ₐ[ValuativeRel.decompositionField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let Z := ValuativeRel.decompositionField K (L := L)
  let TZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))
  have hgal : IsGalois Z TZ := ValuationSubring.isGalois_inertiaField_over_decompositionField B
  rw [ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois]
  intro M hM_fin hM_gal
  rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank Z M]
  let M' : IntermediateField K L := (IntermediateField.lift M).restrictScalars K
  have hZM' : Z ≤ M' := fun z hz ↦
    (IntermediateField.mem_lift (⟨z, ValuativeRel.decompositionField_le_inertiaField hz⟩ : TZ)).mpr
      (M.algebraMap_mem ⟨z, hz⟩)
  have hM'T : M' ≤ ValuativeRel.inertiaField K (L := L) := fun x hx ↦
    IntermediateField.lift_le M hx
  let EM := IntermediateField.extendScalars hZM'
  have eM : M ≃ₐ[Z] EM :=
    { toFun := fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hM'T x.2⟩, (IntermediateField.mem_lift _).mp x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : FiniteDimensional Z EM := eM.toLinearEquiv.finiteDimensional
  have : Normal Z EM := Normal.of_algEquiv eM
  rw [eM.toLinearEquiv.finrank_eq]
  let := ValuativeRel.comap (algebraMap Z L)
  let := ValuativeRel.comap (algebraMap EM L)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hZEM : ValuativeExtension Z EM := valuativeExtension_extendScalars hZM'
  have hEML : ValuativeExtension EM L := ValuativeExtension.of_comap EM L
  have hKEM : ValuativeExtension K EM := ValuativeExtension.comp (K := K) (F := Z) (L := EM)
  have hZL : ValuativeExtension Z L := ValuativeExtension.of_comap Z L
  have : IsScalarTower K EM L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Z EM L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hdeg : Module.finrank Z EM = inertiaDeg Z EM :=
    finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField (K := K) (L := L) le_rfl hZM' hM'T
  rw [hdeg]
  have hgal_res : IsGalois 𝓀[Z] 𝓀[EM] :=
    isGalois_residueField_of_finite_normal_le_inertiaField (K := K) (L := L) le_rfl hZM' hM'T
  have hfin_res : FiniteDimensional 𝓀[Z] 𝓀[EM] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := Z) (L := EM))
  exact coprime_finrank_of_surjective_base_proPPrime (k₀ := 𝓀[K]) (k₁ := 𝓀[Z]) (k₂ := 𝓀[EM])
    (k₃ := 𝓀[L]) (ValuativeRel.isImmediate_decompositionField (K := K) (L := L)).2 hres

/-- **Kuhlmann, Corollary 7.21** (part 2): if `Aut(𝓀[L]/𝓀[K])` is a pro-`p'`-group for
`p = ringExpChar 𝓀[K]`, then `Gal(V/Z)` is also a pro-`p'`-group. -/
theorem isProPPrimeGroup_gal_ramificationField_over_decompositionField
    (hres : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K]) (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])) :
    ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
      (IntermediateField.extendScalars
          (ValuativeRel.decompositionField_le_ramificationField (K := K) (L := L))
        ≃ₐ[ValuativeRel.decompositionField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.decompositionField_le_ramificationField (K := K) (L := L))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let Z := ValuativeRel.decompositionField K (L := L)
  let T := ValuativeRel.inertiaField K (L := L)
  let TZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))
  let VZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_ramificationField (K := K) (L := L))
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalVZ : IsGalois Z VZ :=
    ValuationSubring.isGalois_ramificationField_over_decompositionField B
  have hgalTZ : IsGalois Z TZ :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField B
  have hgalVT : IsGalois T VT :=
    ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let T_in_VZ : IntermediateField Z VZ :=
    { carrier := {x : VZ | x.1 ∈ T}
      mul_mem' := fun hx hy ↦ T.mul_mem hx hy
      one_mem' := T.one_mem
      add_mem' := fun hx hy ↦ T.add_mem hx hy
      zero_mem' := T.zero_mem
      inv_mem' := fun _ hx ↦ T.inv_mem hx
      algebraMap_mem' := fun z ↦ ValuativeRel.decompositionField_le_inertiaField z.2 }
  let eTZ : T_in_VZ ≃ₐ[Z] TZ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, ValuativeRel.inertiaField_le_ramificationField x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have hgal_Tin : IsGalois Z T_in_VZ :=
    { to_isSeparable :=
        { isSeparable' := fun x ↦ by
            have h := Algebra.IsSeparable.isSeparable Z (eTZ x)
            simpa [IsSeparable, minpoly.algHom_eq eTZ.toAlgHom eTZ.injective] using h }
      to_normal := Normal.of_algEquiv eTZ.symm }
  have hgal_TVZ : IsGalois T_in_VZ VZ := IsGalois.tower_top_of_isGalois Z T_in_VZ VZ
  have hp'TZ_orig :=
    isProPPrimeGroup_gal_inertiaField_over_decompositionField (K := K) (L := L) hres
  have hp'TZ : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K]) (T_in_VZ ≃ₐ[Z] T_in_VZ) :=
    isProPPrimeGroup_gal_of_ringEquiv (RingEquiv.refl Z) eTZ.symm.toRingEquiv
      (fun _ ↦ rfl) hp'TZ_orig
  have hp'VT_orig := isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  let eT : T ≃+* T_in_VZ :=
    { toFun := fun x ↦ ⟨⟨x.1, ValuativeRel.inertiaField_le_ramificationField x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let eV : VT ≃+* VZ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hp'VT : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K]) (VZ ≃ₐ[T_in_VZ] VZ) :=
    isProPPrimeGroup_gal_of_ringEquiv eT eV (fun _ ↦ rfl) hp'VT_orig
  exact isProPPrimeGroup_gal_of_tower (F := Z) (E := T_in_VZ) (L := VZ) hp'TZ hp'VT

end Corollary721

end ValuativeExtension
