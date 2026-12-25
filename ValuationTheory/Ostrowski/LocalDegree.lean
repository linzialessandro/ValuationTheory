/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Henselization
public import ValuationTheory.Ostrowski.DoubleCoset
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PurelyInseparable.Tower

/-!
# Extensions as double cosets (Kuhlmann, Lemmas 7.46(c) and 7.47)

This file completes Kuhlmann's Lemma 7.46(c) for separable `K'/K` and arbitrary (possibly
inseparable) finite `L/K`, and proves Lemma 7.47 (§7.9):

* `ValuativeRel.sum_finrank_compositum_eq_of_isSeparable_right` : **Kuhlmann, Lemma 7.46(c)**
  (equation (7.22) with `q_i = 1`): for finite `L` and separable `K'` inside
  `K̃ = AlgebraicClosure K`, `∑ q, [q.out '' L ⊔ K' : K'] = [L : K]`.
* `ValuativeRel.doubleCosetEquivExtensions` : **Kuhlmann, Lemma 7.47** — for a valuation extension
  `w` on `K̃` with henselization `K^h = henselization w`, the map `ι ↦ (w ∘ ι)|_L` yields a
  bijection `Gal(K̃/K^h) \ Gal(K̃/K) / Gal(K̃/L) ≃ extensions K L`.
* `ValuativeRel.finrank_henselization_sup_eq` : **Kuhlmann, Lemma 7.47** — `ι` identifies the local
  henselization extension `L ⊔ ι⁻¹ K^h / ι⁻¹ K^h` with `ι L ⊔ K^h / K^h`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.9 (“The fundamental inequality”),
  Lemma 7.46(c) and Lemma 7.47, equation (7.22).
-/

@[expose] public section

open scoped Pointwise ValuativeRel

universe u

namespace ValuativeRel

section Lemma746c

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- For separable `K'/K` and arbitrary finite `L/K`, adjoining `K'` preserves the inseparable
degree `[L : K_s]`, so `[ι L ⊔ K' : K'] = [ι K_s ⊔ K' : K'] * [L : K_s]`
(Kuhlmann, Lemma 7.46(c)). -/
private theorem finrank_compositum_eq_mul_of_isSeparable (K' L : IntermediateField K K̃)
    [FiniteDimensional K L] [Algebra.IsSeparable K K'] (ι : K̃ ≃ₐ[K] K̃) :
    let Ks := IntermediateField.lift (separableClosure K L)
    Module.finrank K'
        (IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι.toAlgHom ⊔ K')) =
      Module.finrank K'
          (IntermediateField.extendScalars (le_sup_right : K' ≤ Ks.map ι.toAlgHom ⊔ K')) *
        Module.finrank (separableClosure K L) L := by
  intro Ks
  have hKs_le : Ks ≤ L := IntermediateField.lift_le _
  let ιKs := Ks.map ι.toAlgHom
  let ιL := L.map ι.toAlgHom
  have hιKs_le : ιKs ≤ ιL := IntermediateField.map_mono ι.toAlgHom hKs_le
  let M_s : IntermediateField K' K̃ :=
    IntermediateField.extendScalars (le_sup_right : K' ≤ ιKs ⊔ K')
  let M_L : IntermediateField K' K̃ :=
    IntermediateField.extendScalars (le_sup_right : K' ≤ ιL ⊔ K')
  have hMs_le : M_s ≤ M_L := sup_le_sup_right hιKs_le K'
  let M_L' : IntermediateField M_s K̃ := IntermediateField.extendScalars hMs_le
  have htower : Module.finrank K' M_L = Module.finrank K' M_s * Module.finrank M_s M_L' := by
    have hML_eq : Module.finrank K' M_L = Module.finrank K' M_L' :=
      Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl K')
        { toFun := fun x ↦ ⟨x.1, x.2⟩
          invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
        (by ext c; rfl)
    rw [hML_eq, ← Module.finrank_mul_finrank K' M_s M_L']
  rw [htower]
  congr 1
  let E : IntermediateField ιKs K̃ := IntermediateField.extendScalars hιKs_le
  let eKs : separableClosure K L ≃+* ιKs :=
    { toFun := fun x ↦ ⟨ι x.1.1, ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨ι.symm y.1, hKs_le (by
        obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map Ks).mp y.2
        simpa [← hzy] using hz)⟩,
        (IntermediateField.mem_lift _).mp (by
          obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map Ks).mp y.2
          simpa [← hzy] using hz)⟩
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (ι.symm_apply_apply x.1.1))
      right_inv := fun y ↦ Subtype.ext (ι.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  let eL : L ≃+* E :=
    { toFun := fun x ↦ ⟨ι x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨ι.symm y.1, by
        obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map L).mp y.2
        simpa [← hzy] using hz⟩
      left_inv := fun x ↦ Subtype.ext (ι.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ι.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  have he_comm : (algebraMap ιKs E).comp eKs.toRingHom =
      eL.toRingHom.comp (algebraMap (separableClosure K L) L) := by
    ext x; rfl
  have hE_finrank : Module.finrank ιKs E = Module.finrank (separableClosure K L) L :=
    (Algebra.finrank_eq_of_equiv_equiv eKs eL he_comm).symm
  have hE_psep : IsPurelyInseparable ιKs E := by
    let p := ringExpChar (separableClosure K L)
    have : ExpChar ιKs p := expChar_of_injective_ringHom (f := eKs.toRingHom) eKs.injective p
    refine isPurelyInseparable_iff_pow_mem ιKs p |>.mpr fun y ↦ ?_
    obtain ⟨n, a, ha⟩ :=
      IsPurelyInseparable.pow_mem (separableClosure K L) p (eL.symm y)
    refine ⟨n, eKs a, ?_⟩
    have h1 := congrArg eL ha
    rw [map_pow, eL.apply_symm_apply] at h1
    have h2 : eL (algebraMap (separableClosure K L) L a) = algebraMap ιKs E (eKs a) :=
      (RingHom.congr_fun he_comm a).symm
    exact h2.symm.trans h1
  let S : IntermediateField ιKs K̃ := IntermediateField.adjoin ιKs (K' : Set K̃)
  have hS_sep : Algebra.IsSeparable ιKs S :=
    (IntermediateField.isSeparable_adjoin_iff_isSeparable ιKs K̃).mpr fun x hx ↦ by
      have hsepK : IsSeparable K x := by
        have h := Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : K')
        have hmin : minpoly K x = minpoly K (⟨x, hx⟩ : K') :=
          minpoly.algebraMap_eq (algebraMap K' K̃).injective ⟨x, hx⟩
        rwa [IsSeparable, hmin]
      exact hsepK.tower_top ιKs
  have hdisj : S.LinearDisjoint E :=
    S.linearDisjoint_of_isPurelyInseparable_of_isSeparable E
  have hrank := hdisj.lift_adjoin_rank_eq_lift_rank_right_of_isAlgebraic_right
  have hfin_disj :
      Module.finrank S
          (IntermediateField.extendScalars
            (show S ≤ (IntermediateField.adjoin E (S : Set K̃)).restrictScalars ιKs from
              IntermediateField.subset_adjoin E (S : Set K̃))) =
        Module.finrank ιKs E := by
    rw [Module.finrank, Module.finrank]
    exact congrArg Cardinal.toNat (by simpa using hrank)
  have hS_carrier : (S.restrictScalars K) = ιKs ⊔ K' := by
    apply le_antisymm
    · intro x hx
      have hle : S ≤ IntermediateField.extendScalars (le_sup_left : ιKs ≤ ιKs ⊔ K') :=
        IntermediateField.adjoin_le_iff.mpr fun y hy ↦ (le_sup_right : K' ≤ ιKs ⊔ K') hy
      exact hle hx
    · refine sup_le (fun x hx ↦ S.algebraMap_mem ⟨x, hx⟩)
        (fun x hx ↦ IntermediateField.subset_adjoin ιKs (K' : Set K̃) hx)
  have hES_carrier :
      ((IntermediateField.adjoin E (S : Set K̃)).restrictScalars ιKs).restrictScalars K =
        ιL ⊔ K' := by
    apply le_antisymm
    · intro x hx
      have hle : IntermediateField.adjoin E (S : Set K̃) ≤
          IntermediateField.extendScalars (le_sup_left : ιL ≤ ιL ⊔ K') := by
        refine IntermediateField.adjoin_le_iff.mpr fun y hy ↦ ?_
        have hy' : y ∈ ιKs ⊔ K' := hS_carrier ▸ hy
        exact sup_le_sup_right hιKs_le K' hy'
      exact hle hx
    · refine sup_le (fun x hx ↦ (IntermediateField.adjoin E (S : Set K̃)).algebraMap_mem ⟨x, hx⟩)
        (fun x hx ↦ IntermediateField.subset_adjoin E (S : Set K̃)
          (IntermediateField.subset_adjoin ιKs (K' : Set K̃) hx))
  have hfin_eq :
      Module.finrank M_s M_L' =
        Module.finrank S
          (IntermediateField.extendScalars
            (show S ≤ (IntermediateField.adjoin E (S : Set K̃)).restrictScalars ιKs from
              IntermediateField.subset_adjoin E (S : Set K̃))) := by
    refine Algebra.finrank_eq_of_equiv_equiv
      { toFun := fun x ↦ ⟨x.1, by change x.1 ∈ S.restrictScalars K; rw [hS_carrier]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by change x.1 ∈ ιKs ⊔ K'; rw [← hS_carrier]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      { toFun := fun x ↦ ⟨x.1, by
          change x.1 ∈
            ((IntermediateField.adjoin E (S : Set K̃)).restrictScalars ιKs).restrictScalars K
          rw [hES_carrier]
          exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by
          change x.1 ∈ ιL ⊔ K'
          rw [← hES_carrier]
          exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
      (by ext x; rfl)
  rw [hfin_eq, hfin_disj, hE_finrank]

/-- **Kuhlmann, Lemma 7.46(c)**: for a finite intermediate field `L` of `K̃/K` and a separable
intermediate field `K'` of `K̃/K`, the compositum degrees `[ι L ⊔ K' : K']` over representatives
`ι` of the double cosets `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)` sum to `[L : K]`
(equation (7.22) with `q_i = 1`). -/
theorem sum_finrank_compositum_eq_of_isSeparable_right (K' L : IntermediateField K K̃)
    [FiniteDimensional K L] [Algebra.IsSeparable K K']
    [Fintype (DoubleCoset.Quotient
      (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)))] :
    ∑ q : DoubleCoset.Quotient
        (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)),
      Module.finrank K'
        (IntermediateField.extendScalars (le_sup_right : K' ≤ L.map q.out.toAlgHom ⊔ K')) =
      Module.finrank K L := by
  let Ks := IntermediateField.lift (separableClosure K L)
  have hKs_le : Ks ≤ L := IntermediateField.lift_le _
  have : FiniteDimensional K Ks :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKs_le).toLinearMap
      (IntermediateField.inclusion hKs_le).injective
  have eKs : separableClosure K L ≃ₐ[K] Ks :=
    { toFun := fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hKs_le y.2⟩,
        (IntermediateField.mem_lift ⟨y.1, hKs_le y.2⟩).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : Algebra.IsSeparable K Ks := AlgEquiv.Algebra.isSeparable eKs
  have hfix : Ks.fixingSubgroup = L.fixingSubgroup := fixingSubgroup_lift_separableClosure L
  let QKs := DoubleCoset.Quotient
    (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (Ks.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))
  let QL := DoubleCoset.Quotient
    (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))
  let eQ : QL ≃ QKs := Quotient.congrRight fun _ _ ↦ by rw [hfix]
  let : Fintype QKs := Fintype.ofEquiv QL eQ
  have hsum_sep := (sum_finrank_compositum_of_isSeparable K' Ks).2
  have hsum_L :
      ∑ q : QL,
        Module.finrank K'
          (IntermediateField.extendScalars (le_sup_right : K' ≤ Ks.map q.out.toAlgHom ⊔ K')) =
      Module.finrank K Ks := by
    rw [← hsum_sep]
    refine Fintype.sum_equiv eQ _ _ fun q ↦ ?_
    refine finrank_compositum_eq_of_doubleCoset_mk_eq K' Ks ?_
    have h1 : eQ (DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup q.out) =
        DoubleCoset.mk K'.fixingSubgroup Ks.fixingSubgroup q.out := rfl
    rw [DoubleCoset.out_eq' q] at h1
    rw [← h1, DoubleCoset.out_eq' (eQ q)]
  calc
    ∑ q : QL,
      Module.finrank K'
        (IntermediateField.extendScalars (le_sup_right : K' ≤ L.map q.out.toAlgHom ⊔ K'))
      = ∑ q : QL,
          Module.finrank K'
            (IntermediateField.extendScalars (le_sup_right : K' ≤ Ks.map q.out.toAlgHom ⊔ K')) *
            Module.finrank (separableClosure K L) L := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        exact finrank_compositum_eq_mul_of_isSeparable K' L q.out
    _ = (∑ q : QL,
          Module.finrank K'
            (IntermediateField.extendScalars (le_sup_right : K' ≤ Ks.map q.out.toAlgHom ⊔ K'))) *
          Module.finrank (separableClosure K L) L := (Finset.sum_mul _ _ _).symm
    _ = Module.finrank K Ks * Module.finrank (separableClosure K L) L := by rw [hsum_L]
    _ = Module.finrank K (separableClosure K L) * Module.finrank (separableClosure K L) L := by
        rw [eKs.toLinearEquiv.finrank_eq]
    _ = Module.finrank K L := Module.finrank_mul_finrank K (separableClosure K L) L

end Lemma746c

section Lemma747

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Given a valuation extension `w` on `K̃` and `ι : K̃ ≃ₐ[K] K̃`, the restriction of `w ∘ ι`
(i.e. `ι⁻¹ • w`) to an intermediate field `L` of `K̃/K` is an extension of the valuation on `K`. -/
noncomputable def comapExtension (w : extensions K K̃) (L : IntermediateField K K̃)
    (ι : K̃ ≃ₐ[K] K̃) : extensions K L :=
  ⟨@ValuativeRel.comap L K̃ _ _ w.1 (ι.toRingHom.comp (algebraMap L K̃)), by
    let := w.1
    have : ValuativeExtension K K̃ := w.2
    let := @ValuativeRel.comap L K̃ _ _ w.1 (ι.toRingHom.comp (algebraMap L K̃))
    refine ⟨fun x y ↦ ?_⟩
    rw [@comap_vle_iff L K̃ _ _ w.1]
    change w.1.vle (ι (algebraMap K K̃ x)) (ι (algebraMap K K̃ y)) ↔ _
    rw [ι.commutes, ι.commutes]
    exact ValuativeExtension.vle_iff_vle x y⟩

@[simp]
theorem coe_comapExtension (w : extensions K K̃) (L : IntermediateField K K̃) (ι : K̃ ≃ₐ[K] K̃) :
    (comapExtension w L ι : ValuativeRel L) =
      @ValuativeRel.comap L K̃ _ _ w.1 (ι.toRingHom.comp (algebraMap L K̃)) :=
  rfl

/-- Two automorphisms `ι₁, ι₂ ∈ Gal(K̃/K)` induce the same extension `w ∘ ι` on `L` if and only if
they lie in the same double coset of `Gal(K̃ / K^h) \ Gal(K̃ / K) / Gal(K̃ / L)`
(Kuhlmann, Lemma 7.47). -/
theorem comapExtension_eq_iff_doubleCoset_mk_eq (w : extensions K K̃) (L : IntermediateField K K̃)
    (ι₁ ι₂ : K̃ ≃ₐ[K] K̃) :
    comapExtension w L ι₁ = comapExtension w L ι₂ ↔
      DoubleCoset.mk (henselization w).fixingSubgroup L.fixingSubgroup ι₁ =
        DoubleCoset.mk (henselization w).fixingSubgroup L.fixingSubgroup ι₂ := by
  have hfix : (henselization w).fixingSubgroup =
      (letI := w.1; (valuation K̃).valuationSubring.decompositionSubgroup K) := by
    let := w.1
    exact ValuationSubring.fixingSubgroup_decompositionField _
  rw [DoubleCoset.eq]
  constructor
  · intro heq
    let u₁ : ValuativeRel K̃ := @ValuativeRel.comap K̃ K̃ _ _ w.1 ι₁.toRingHom
    let u₂ : ValuativeRel K̃ := @ValuativeRel.comap K̃ K̃ _ _ w.1 ι₂.toRingHom
    let vL : ValuativeRel L := (comapExtension w L ι₁).1
    have hu₁ : letI := vL; letI := u₁; ValuativeExtension L K̃ := by
      let := vL; let := u₁
      exact ⟨fun x y ↦ by
        change u₁.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ vL.vle x y
        rw [@comap_vle_iff K̃ K̃ _ _ w.1]
        exact (@comap_vle_iff L K̃ _ _ w.1 (ι₁.toRingHom.comp (algebraMap L K̃)) x y).symm⟩
    have hu₂ : letI := vL; letI := u₂; ValuativeExtension L K̃ := by
      let := vL; let := u₂
      refine ⟨fun x y ↦ ?_⟩
      change u₂.vle (algebraMap L K̃ x) (algebraMap L K̃ y) ↔ vL.vle x y
      have hv : (comapExtension w L ι₁).1.vle x y ↔ (comapExtension w L ι₂).1.vle x y := by
        rw [heq]
      rw [@comap_vle_iff K̃ K̃ _ _ w.1]
      exact (hv.trans (@comap_vle_iff L K̃ _ _ w.1 _ x y)).symm
    obtain ⟨τ₀, hτ₀⟩ := @exists_comap_eq_of_mem_extensions L K̃ _ _ _ _ vL u₁ u₂ hu₁ hu₂
    let τ : K̃ ≃ₐ[K] K̃ := (L.fixingSubgroupEquiv.symm τ₀).1
    have hτ_mem : τ ∈ L.fixingSubgroup := (L.fixingSubgroupEquiv.symm τ₀).2
    have hτ_apply (x : K̃) : τ x = τ₀ x := congrFun (L.coe_fixingSubgroupEquiv_symm_apply τ₀) x
    let σ : K̃ ≃ₐ[K] K̃ := ι₂ * τ⁻¹ * ι₁⁻¹
    have hσ_mem : σ ∈ (henselization w).fixingSubgroup := by
      rw [hfix]
      let := w.1
      rw [mem_decompositionSubgroup_iff_vle]
      intro a b
      let c := (ι₁ * τ)⁻¹ a
      let d := (ι₁ * τ)⁻¹ b
      have hσc : σ a = ι₂ c := by
        change (ι₂ * τ⁻¹ * ι₁⁻¹) a = ι₂ ((ι₁ * τ)⁻¹ a)
        simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      have hσd : σ b = ι₂ d := by
        change (ι₂ * τ⁻¹ * ι₁⁻¹) b = ι₂ ((ι₁ * τ)⁻¹ b)
        simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      have hτc : ι₁ (τ c) = a := (ι₁ * τ).apply_symm_apply a
      have hτd : ι₁ (τ d) = b := (ι₁ * τ).apply_symm_apply b
      rw [hσc, hσd]
      have hrel : (@ValuativeRel.comap K̃ K̃ _ _ u₁ (τ₀ : K̃ →+* K̃)).vle c d ↔ u₂.vle c d := by
        rw [hτ₀]
      have hrel' : w.1.vle (ι₁ (τ₀ c)) (ι₁ (τ₀ d)) ↔ w.1.vle (ι₂ c) (ι₂ d) := by
        have h1 : (@ValuativeRel.comap K̃ K̃ _ _ u₁ (τ₀ : K̃ →+* K̃)).vle c d ↔
            w.1.vle (ι₁ (τ₀ c)) (ι₁ (τ₀ d)) := by
          rw [@comap_vle_iff K̃ K̃ _ _ u₁, @comap_vle_iff K̃ K̃ _ _ w.1]; rfl
        have h2 : u₂.vle c d ↔ w.1.vle (ι₂ c) (ι₂ d) := by
          rw [@comap_vle_iff K̃ K̃ _ _ w.1]; rfl
        exact h1.symm.trans (hrel.trans h2)
      change w.1.vle (ι₂ c) (ι₂ d) ↔ w.1.vle a b
      rw [← hτc, ← hτd, hτ_apply c, hτ_apply d]
      exact hrel'.symm
    exact ⟨σ, hσ_mem, τ, hτ_mem, by simp [σ, mul_assoc]⟩
  · rintro ⟨σ, hσ, τ, hτ, rfl⟩
    rw [hfix] at hσ
    apply Subtype.ext
    ext x y
    rw [coe_comapExtension, coe_comapExtension,
      @comap_vle_iff L K̃ _ _ w.1, @comap_vle_iff L K̃ _ _ w.1]
    change w.1.vle (ι₁ x.1) (ι₁ y.1) ↔ w.1.vle (σ (ι₁ (τ x.1))) (σ (ι₁ (τ y.1)))
    rw [(L.mem_fixingSubgroup_iff τ).mp hτ x.1 x.2, (L.mem_fixingSubgroup_iff τ).mp hτ y.1 y.2]
    let := w.1
    exact ((mem_decompositionSubgroup_iff_vle σ).mp hσ (ι₁ x.1) (ι₁ y.1)).symm

/-- **Kuhlmann, Lemma 7.47** (bijection): the distinct extensions of the valuation on `K` to an
intermediate field `L` of `K̃/K` correspond bijectively to the double cosets
`Gal(K̃ / K^h) \ Gal(K̃ / K) / Gal(K̃ / L)` via `ι ↦ (w ∘ ι)|_L`. -/
noncomputable def doubleCosetEquivExtensions (w : extensions K K̃) (L : IntermediateField K K̃) :
    DoubleCoset.Quotient
        ((henselization w).fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))
        (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) ≃
      extensions K L := by
  refine Equiv.ofBijective
    (Quotient.lift (comapExtension w L) fun ι₁ ι₂ h ↦
      (comapExtension_eq_iff_doubleCoset_mk_eq w L ι₁ ι₂).mpr (Quotient.sound h))
    ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn with
    | h ι₁ =>
      induction q₂ using Quotient.inductionOn with
      | h ι₂ =>
        exact (comapExtension_eq_iff_doubleCoset_mk_eq w L ι₁ ι₂).mp h
  · intro v
    let := v.1
    have : ValuativeExtension K L := v.2
    obtain ⟨u⟩ := instNonemptyExtensions L K̃
    have huK : u.1 ∈ extensions K K̃ := by
      let := u.1
      have : ValuativeExtension L K̃ := u.2
      exact ⟨fun a b ↦ by
        rw [IsScalarTower.algebraMap_apply K L K̃, IsScalarTower.algebraMap_apply K L K̃,
          ValuativeExtension.vle_iff_vle (A := L) (B := K̃),
          ValuativeExtension.vle_iff_vle (A := K) (B := L)]⟩
    obtain ⟨ι, hι⟩ := exists_comap_eq_of_mem_extensions w.2 huK
    refine ⟨DoubleCoset.mk (henselization w).fixingSubgroup L.fixingSubgroup ι, ?_⟩
    apply Subtype.ext
    change @ValuativeRel.comap L K̃ _ _ w.1 (ι.toRingHom.comp (algebraMap L K̃)) = v.1
    rw [← @comap_comap L K̃ K̃ _ _ _ w.1 ι.toRingHom (algebraMap L K̃)]
    have hι' : @ValuativeRel.comap K̃ K̃ _ _ w.1 ι.toRingHom = u.1 := hι
    rw [hι']
    ext x y
    rw [@comap_vle_iff L K̃ _ _ u.1]
    let := u.1
    have : ValuativeExtension L K̃ := u.2
    exact ValuativeExtension.vle_iff_vle x y

@[simp]
theorem doubleCosetEquivExtensions_mk (w : extensions K K̃) (L : IntermediateField K K̃)
    (ι : K̃ ≃ₐ[K] K̃) :
    doubleCosetEquivExtensions w L
        (DoubleCoset.mk (henselization w).fixingSubgroup L.fixingSubgroup ι) =
      comapExtension w L ι :=
  rfl

/-- **Kuhlmann, Lemma 7.47** (local degree identification): for any `ι ∈ Gal(K̃/K)`, setting
`u = ι⁻¹ • w`, `ι` restricts to a `K`-isomorphism identifying `K^{h(u)} = henselization u` with
`K^h = henselization w` and `L^{h(u)} = L ⊔ K^{h(u)}` with `ι L ⊔ K^h`, so
`[L ⊔ K^{h(u)} : K^{h(u)}] = [ι L ⊔ K^h : K^h]`. -/
theorem finrank_henselization_sup_eq (w : extensions K K̃) (L : IntermediateField K K̃)
    (ι : K̃ ≃ₐ[K] K̃) :
    Module.finrank (henselization (ι⁻¹ • w))
        (IntermediateField.extendScalars
          (le_sup_right : henselization (ι⁻¹ • w) ≤ L ⊔ henselization (ι⁻¹ • w))) =
      Module.finrank (henselization w)
        (IntermediateField.extendScalars
          (le_sup_right : henselization w ≤ L.map ι.toAlgHom ⊔ henselization w)) := by
  have hKh : (henselization (ι⁻¹ • w)).map ι.toAlgHom = henselization w := by
    rw [← henselization_smul, smul_inv_smul]
  have hLh : (L ⊔ henselization (ι⁻¹ • w)).map ι.toAlgHom =
      L.map ι.toAlgHom ⊔ henselization w := by
    rw [IntermediateField.map_sup, hKh]
  let e₁ : henselization (ι⁻¹ • w) ≃+* henselization w :=
    { toFun := fun x ↦ ⟨ι x.1, hKh ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨ι.symm y.1, by
        have hy : y.1 ∈ (henselization (ι⁻¹ • w)).map ι.toAlgHom := hKh.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := (IntermediateField.mem_map _).mp hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (ι.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ι.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  let e₂ : IntermediateField.extendScalars
        (le_sup_right : henselization (ι⁻¹ • w) ≤ L ⊔ henselization (ι⁻¹ • w)) ≃+*
      IntermediateField.extendScalars
        (le_sup_right : henselization w ≤ L.map ι.toAlgHom ⊔ henselization w) :=
    { toFun := fun x ↦ ⟨ι x.1, by
        change ι x.1 ∈ L.map ι.toAlgHom ⊔ henselization w
        rw [← hLh]
        exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨ι.symm y.1, by
        have hy : y.1 ∈ (L ⊔ henselization (ι⁻¹ • w)).map ι.toAlgHom := hLh.symm ▸ y.2
        obtain ⟨x, hx, hxy⟩ := (IntermediateField.mem_map _).mp hy
        simpa [← hxy] using hx⟩
      left_inv := fun x ↦ Subtype.ext (ι.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ι.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
  exact Algebra.finrank_eq_of_equiv_equiv e₁ e₂ (by ext x; rfl)

end Lemma747

end ValuativeRel
