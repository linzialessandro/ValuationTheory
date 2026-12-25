/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationPairing
public import Mathlib.GroupTheory.Sylow

/-!
# Unique pro-`p`-Sylow property and normal `p`-towers (Kuhlmann, Lemma 7.18 and Corollary 7.17)

Building on Theorem 7.16 (`RamificationFieldP.lean`) and the injective character embedding (7.14)
(`RamificationPairing.lean`), this file proves **Kuhlmann, Lemma 7.18** and **Corollary 7.17**:

* `ValuativeExtension.isProPPrimeGroup_gal_ramificationField_over_inertiaField`
  (**Kuhlmann, Lemma 7.18**): `Gal(V/T)` is an abelian pro-`p'`-group.
* `ValuativeExtension.coprime_card_gal_ramificationField_over_inertiaField`
  (**Kuhlmann, Lemma 7.18**, finite case): `Nat.Coprime (Nat.card Gal(V/T)) p`.
* `ValuativeExtension.sylow_eq_ramificationGroup_of_finite`
  (**Kuhlmann, Lemma 7.18**, finite Sylow uniqueness): when `L/K` is finite normal and `p` is prime,
  `(G^r).subgroupOf G^i` is the unique `p`-Sylow subgroup of `G^i`.
* `ValuativeExtension.le_ramificationGroup_of_isProPGroup`
  (**Kuhlmann, Lemma 7.18**, pro-`p` maximality): every pro-`p` subgroup of `G^i` is contained in
  `G^r`.
* `ValuativeExtension.exists_normal_tower_finrank_eq_residueExpChar`
  (**Kuhlmann, Corollary 7.17**): when `p = ringExpChar 𝓀[K]` is prime, every finite subextension
  `K₁/K₀` with `V ≤ K₀ ≤ K₁ ≤ L` admits a tower of normal extensions of degree `p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Corollary 7.17 and Lemma 7.18.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section AbelianProPPrimeHelpers

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]

private theorem isGalois_of_isMulCommutative (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (M : IntermediateField F E) : IsGalois F M := by
  rw [← InfiniteGalois.normal_iff_isGalois]
  refine ⟨fun n hn g ↦ ?_⟩
  rw [hcomm.is_comm.comm g n, mul_inv_cancel_right]
  exact hn

private theorem finrank_sup_dvd_mul_of_isMulCommutative (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (M₁ M₂ : IntermediateField F E) [FiniteDimensional F M₁] [FiniteDimensional F M₂] :
    Module.finrank F (M₁ ⊔ M₂ : IntermediateField F E) ∣
      Module.finrank F M₁ * Module.finrank F M₂ := by
  have hgal1 : IsGalois F M₁ := isGalois_of_isMulCommutative hcomm M₁
  have hgal2 : IsGalois F M₂ := isGalois_of_isMulCommutative hcomm M₂
  have hgalS : IsGalois F (M₁ ⊔ M₂ : IntermediateField F E) :=
    isGalois_of_isMulCommutative hcomm (M₁ ⊔ M₂)
  have hfinS : FiniteDimensional F (M₁ ⊔ M₂ : IntermediateField F E) :=
    IntermediateField.finiteDimensional_sup M₁ M₂
  let M := (M₁ ⊔ M₂ : IntermediateField F E)
  let mkRes (A : IntermediateField F E) (hAM : A ≤ M) [Normal F A] :
      (M ≃ₐ[F] M) →* (A ≃ₐ[F] A) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ ⟨x.1, hAM x.2⟩).1, by
            let σE : E ≃ₐ[F] E := σ.liftNormal E
            have h1 : (σ ⟨x.1, hAM x.2⟩).1 = σE x.1 :=
              (AlgEquiv.liftNormal_commutes σ E ⟨x.1, hAM x.2⟩).symm
            rw [h1]
            exact (AlgEquiv.restrictNormal_commutes σE A x) ▸
              ((AlgEquiv.restrictNormalHom A σE) x).2⟩
          invFun := fun x ↦ ⟨(σ.symm ⟨x.1, hAM x.2⟩).1, by
            let σE : E ≃ₐ[F] E := σ.symm.liftNormal E
            have h1 : (σ.symm ⟨x.1, hAM x.2⟩).1 = σE x.1 :=
              (AlgEquiv.liftNormal_commutes σ.symm E ⟨x.1, hAM x.2⟩).symm
            rw [h1]
            exact (AlgEquiv.restrictNormal_commutes σE A x) ▸
              ((AlgEquiv.restrictNormalHom A σE) x).2⟩
          left_inv := fun x ↦ Subtype.ext <| by
            change (σ.symm (σ ⟨x.1, hAM x.2⟩)).1 = x.1
            exact congrArg Subtype.val (σ.symm_apply_apply ⟨x.1, hAM x.2⟩)
          right_inv := fun x ↦ Subtype.ext <| by
            change (σ (σ.symm ⟨x.1, hAM x.2⟩)).1 = x.1
            exact congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, hAM x.2⟩)
          map_mul' := fun x y ↦ Subtype.ext <| by
            change (σ (⟨x.1, hAM x.2⟩ * ⟨y.1, hAM y.2⟩)).1 =
              (σ ⟨x.1, hAM x.2⟩).1 * (σ ⟨y.1, hAM y.2⟩).1
            exact congrArg Subtype.val (map_mul σ ⟨x.1, hAM x.2⟩ ⟨y.1, hAM y.2⟩)
          map_add' := fun x y ↦ Subtype.ext <| by
            change (σ (⟨x.1, hAM x.2⟩ + ⟨y.1, hAM y.2⟩)).1 =
              (σ ⟨x.1, hAM x.2⟩).1 + (σ ⟨y.1, hAM y.2⟩).1
            exact congrArg Subtype.val (map_add σ ⟨x.1, hAM x.2⟩ ⟨y.1, hAM y.2⟩)
          commutes' := fun c ↦ Subtype.ext <| by
            change (σ (algebraMap F M c)).1 = algebraMap F E c
            exact congrArg Subtype.val (σ.commutes c) }
      map_one' := by ext; rfl
      map_mul' := fun _ _ ↦ by ext; rfl }
  let r1 := mkRes M₁ le_sup_left
  let r2 := mkRes M₂ le_sup_right
  have hinj : Function.Injective (MonoidHom.prod r1 r2) := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have h1 : r1 σ = 1 := congrArg Prod.fst hσ
    have h2 : r2 σ = 1 := congrArg Prod.snd hσ
    let σE : E ≃ₐ[F] E := σ.liftNormal E
    have hfix_sub : ∀ (A : IntermediateField F E) (hAM : A ≤ M) [Normal F A],
        mkRes A hAM σ = 1 → A ≤ IntermediateField.fixedField (Subgroup.zpowers σE) := by
      intro A hAM _ hA x hx
      rw [IntermediateField.mem_fixedField_iff]
      have hσx : σE x = x := by
        have hc := AlgEquiv.liftNormal_commutes σ E ⟨x, hAM hx⟩
        have hr := congrArg (fun f : A ≃ₐ[F] A ↦ (f ⟨x, hx⟩).1) hA
        exact hc.trans hr
      rintro _ ⟨n, rfl⟩
      induction n with
      | zero => simp
      | succ k ih => dsimp only at ih ⊢; rw [zpow_add_one, AlgEquiv.mul_apply, hσx, ih]
      | pred k ih =>
        dsimp only at ih ⊢
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have hinv : σE⁻¹ x = x := σE.injective (by simpa using hσx.symm)
        rw [hinv, ih]
    have hsup := sup_le (hfix_sub M₁ le_sup_left h1) (hfix_sub M₂ le_sup_right h2)
    ext x
    have hfix_x : σE x.1 = x.1 :=
      (IntermediateField.mem_fixedField_iff _ x.1).mp (hsup x.2) σE ⟨1, by simp⟩
    exact (AlgEquiv.liftNormal_commutes σ E x).symm.trans hfix_x
  have hrange := Subgroup.card_subgroup_dvd_card (MonoidHom.prod r1 r2).range
  rw [Nat.card_congr (Equiv.ofBijective (MonoidHom.prod r1 r2).rangeRestrict
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩).symm,
    Nat.card_prod, IsGalois.card_aut_eq_finrank F M,
    IsGalois.card_aut_eq_finrank F M₁, IsGalois.card_aut_eq_finrank F M₂] at hrange
  exact hrange

/-- For an abelian Galois extension `E/F` and `p` equal to `1` or prime, if an intermediate field
`L₀` contains every finite subextension of `E/F` of degree coprime to `p`, then `E/L₀` is a
`p`-extension. -/
private theorem isProPGroup_over_of_forall_coprime_le (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    {p : ℕ} (hp : p.Prime ∨ p = 1) (L₀ : IntermediateField F E)
    (hL₀ : ∀ M : IntermediateField F E,
      FiniteDimensional F M → Nat.Coprime (Module.finrank F M) p → M ≤ L₀) :
    ValuativeRel.IsProPGroup p (E ≃ₐ[L₀] E) := by
  rw [ValuativeRel.isProPGroup_gal_iff_forall_finiteGalois]
  intro M hM_fin hM_gal
  classical
  let b := Module.finBasis L₀ M
  let M₀ : IntermediateField F E := IntermediateField.adjoin F (Set.range fun i ↦ (b i : E))
  have hM₀_fin : FiniteDimensional F M₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have hM₀_gal : IsGalois F M₀ := isGalois_of_isMulCommutative hcomm M₀
  rcases hp with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    obtain ⟨P⟩ : Nonempty (Sylow p (M₀ ≃ₐ[F] M₀)) := inferInstance
    let K₀ : IntermediateField F M₀ := IntermediateField.fixedField (P : Subgroup (M₀ ≃ₐ[F] M₀))
    let K₀' : IntermediateField F E := IntermediateField.lift K₀
    have hK₀_fin : FiniteDimensional F K₀ := FiniteDimensional.left F K₀ M₀
    have hK₀'_fin : FiniteDimensional F K₀' :=
      (IntermediateField.liftAlgEquiv K₀).toLinearEquiv.finiteDimensional
    have hK₀'_deg : Module.finrank F K₀' = (P : Subgroup (M₀ ≃ₐ[F] M₀)).index := by
      have heq_fin : Module.finrank F K₀' = Module.finrank F K₀ :=
        (IntermediateField.liftAlgEquiv K₀).toLinearEquiv.finrank_eq.symm
      rw [heq_fin]
      have hmul := Module.finrank_mul_finrank F K₀ M₀
      rw [IntermediateField.finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank F M₀,
        mul_comm] at hmul
      have hidx := Subgroup.card_mul_index (P : Subgroup (M₀ ≃ₐ[F] M₀))
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans hidx.symm)
    have hK₀'_cop : Nat.Coprime (Module.finrank F K₀') p := by
      rw [hK₀'_deg]
      exact (hp_prime.coprime_iff_not_dvd.mpr P.not_dvd_index).symm
    have hK₀'_le : K₀' ≤ L₀ := hL₀ K₀' hK₀'_fin hK₀'_cop
    let φ : L₀.fixingSubgroup →* (M₀ ≃ₐ[F] M₀) :=
      (AlgEquiv.restrictNormalHom M₀).comp L₀.fixingSubgroup.subtype
    have hφ_le : φ.range ≤ (P : Subgroup (M₀ ≃ₐ[F] M₀)) := by
      rintro _ ⟨σ, rfl⟩
      have : DiscreteTopology (M₀ ≃ₐ[F] M₀) := Finite.instDiscreteTopology
      have hfixP : K₀.fixingSubgroup = (P : Subgroup (M₀ ≃ₐ[F] M₀)) :=
        InfiniteGalois.fixingSubgroup_fixedField
          (⟨(P : Subgroup (M₀ ≃ₐ[F] M₀)), isClosed_discrete _⟩ : ClosedSubgroup (M₀ ≃ₐ[F] M₀))
      rw [← hfixP, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      apply Subtype.ext
      have hcomm' := AlgEquiv.restrictNormal_commutes σ.1 M₀ y
      change ((AlgEquiv.restrictNormalHom M₀ σ.1) y : E) = σ.1 y.1 at hcomm'
      have hyK₀' : y.1 ∈ K₀' := (IntermediateField.mem_lift y).mpr hy
      exact hcomm'.trans
        ((IntermediateField.mem_fixingSubgroup_iff L₀ σ.1).mp σ.2 y.1 (hK₀'_le hyK₀'))
    have hIm_p : IsPGroup p φ.range := P.isPGroup.to_le hφ_le
    let ψ : L₀.fixingSubgroup →* (M ≃ₐ[L₀] M) :=
      (AlgEquiv.restrictNormalHom M).comp L₀.fixingSubgroupEquiv.toMonoidHom
    have hψ_surj : Function.Surjective ψ :=
      (AlgEquiv.restrictNormalHom_surjective E).comp L₀.fixingSubgroupEquiv.surjective
    have hker_le : φ.ker ≤ ψ.ker := by
      intro σ hσ
      rw [MonoidHom.mem_ker] at hσ ⊢
      ext x
      have hspan : x ∈ Submodule.span L₀ (Set.range b) := by rw [b.span_eq]; trivial
      suffices ∀ y ∈ Submodule.span L₀ (Set.range b),
          ((AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ)) y : E) = (y : E) from
        this x hspan
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        have hcommM := AlgEquiv.restrictNormal_commutes (L₀.fixingSubgroupEquiv σ) M (b i)
        change ((AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ)) (b i) : E) =
          σ.1 (b i : E) at hcommM
        have hbiM₀ : (b i : E) ∈ M₀ := IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
        have hcommM₀ := AlgEquiv.restrictNormal_commutes σ.1 M₀ ⟨(b i : E), hbiM₀⟩
        change ((AlgEquiv.restrictNormalHom M₀ σ.1) ⟨(b i : E), hbiM₀⟩ : E) =
          σ.1 (b i : E) at hcommM₀
        have h1 : AlgEquiv.restrictNormalHom M₀ σ.1 = 1 := hσ
        rw [h1] at hcommM₀
        exact hcommM.trans hcommM₀.symm
      · simp
      · intro u v _ _ hu hv
        have hadd : (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ) (u + v) : E) =
            (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ) u : E) +
            (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ) v : E) := by
          rw [map_add]; rfl
        rw [hadd, hu, hv]; rfl
      · intro c u _ hu
        have hsmul : (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ) (c • u) : E) =
            (c : E) * (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ) u : E) := by
          change (AlgEquiv.restrictNormalHom M (L₀.fixingSubgroupEquiv σ)
            (algebraMap L₀ M c * u) : E) = _
          rw [map_mul, AlgEquiv.commutes]; rfl
        rw [hsmul, hu]; rfl
    let qmap : (L₀.fixingSubgroup ⧸ φ.ker) →* (M ≃ₐ[L₀] M) :=
      QuotientGroup.lift φ.ker ψ hker_le
    have hq_surj : Function.Surjective qmap := fun y ↦ by
      obtain ⟨x, rfl⟩ := hψ_surj y
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact (hIm_p.of_equiv (QuotientGroup.quotientKerEquivRange φ).symm).of_surjective qmap hq_surj
  · have hM₀_le : M₀ ≤ L₀ := hL₀ M₀ hM₀_fin (Nat.coprime_one_right _)
    have hM_bot : M = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hspan : (⟨x, hx⟩ : M) ∈ Submodule.span L₀ (Set.range b) := by
        rw [b.span_eq]; trivial
      suffices ∀ y ∈ Submodule.span L₀ (Set.range b), (y : E) ∈ (⊥ : IntermediateField L₀ E) from
        this ⟨x, hx⟩ hspan
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨i, rfl⟩
        exact IntermediateField.mem_bot.mpr
          ⟨⟨(b i : E), hM₀_le (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)⟩, rfl⟩
      · exact zero_mem _
      · intro u v _ _ hu hv; exact add_mem hu hv
      · intro c u _ hu; exact mul_mem (IntermediateField.mem_bot.mpr ⟨c, rfl⟩) hu
    have : Subsingleton (M ≃ₐ[L₀] M) := ⟨fun σ τ ↦ by
      ext x
      have hx : x.1 ∈ (⊥ : IntermediateField L₀ E) := hM_bot ▸ x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx
      have hx_eq : x = algebraMap L₀ M c := Subtype.ext hc.symm
      rw [hx_eq, σ.commutes, τ.commutes]⟩
    exact IsPGroup.of_subsingleton _ _

/-- If the join of all finite `p'`-subextensions of an abelian Galois extension `E/F` is `⊤`,
then `Gal(E/F)` is a pro-`p'`-group. -/
private theorem isProPPrimeGroup_of_pPrimeJoin_eq_top (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    {p : ℕ}
    (htop : sSup ({M : IntermediateField F E |
      FiniteDimensional F M ∧ Nat.Coprime (Module.finrank F M) p}) = ⊤) :
    ValuativeRel.IsProPPrimeGroup p (E ≃ₐ[F] E) := by
  let S : Set (IntermediateField F E) :=
    {M | FiniteDimensional F M ∧ Nat.Coprime (Module.finrank F M) p}
  have hS_dir : DirectedOn (· ≤ ·) S := by
    rintro M₁ ⟨h1, hc1⟩ M₂ ⟨h2, hc2⟩
    refine ⟨M₁ ⊔ M₂, ⟨IntermediateField.finiteDimensional_sup M₁ M₂, ?_⟩, le_sup_left, le_sup_right⟩
    exact (hc1.mul_left hc2).coprime_dvd_left (finrank_sup_dvd_mul_of_isMulCommutative hcomm M₁ M₂)
  have hbotS : (⊥ : IntermediateField F E) ∈ S :=
    ⟨inferInstance, by rw [IntermediateField.finrank_bot]; exact Nat.coprime_one_left p⟩
  let U : IntermediateField F E :=
    { carrier := ⋃ M ∈ S, (M : Set E)
      mul_mem' := by
        rintro a b ha hb
        obtain ⟨M₁, hM₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨M₂, hM₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        obtain ⟨M, hM, h1, h2⟩ := hS_dir M₁ hM₁ M₂ hM₂
        exact Set.mem_iUnion₂.mpr ⟨M, hM, M.mul_mem (h1 ha₁) (h2 hb₂)⟩
      one_mem' := Set.mem_iUnion₂.mpr ⟨⊥, hbotS, one_mem _⟩
      add_mem' := by
        rintro a b ha hb
        obtain ⟨M₁, hM₁, ha₁⟩ := Set.mem_iUnion₂.mp ha
        obtain ⟨M₂, hM₂, hb₂⟩ := Set.mem_iUnion₂.mp hb
        obtain ⟨M, hM, h1, h2⟩ := hS_dir M₁ hM₁ M₂ hM₂
        exact Set.mem_iUnion₂.mpr ⟨M, hM, M.add_mem (h1 ha₁) (h2 hb₂)⟩
      zero_mem' := Set.mem_iUnion₂.mpr ⟨⊥, hbotS, zero_mem _⟩
      inv_mem' := by
        rintro a ha
        obtain ⟨M, hM, haM⟩ := Set.mem_iUnion₂.mp ha
        exact Set.mem_iUnion₂.mpr ⟨M, hM, M.inv_mem haM⟩
      algebraMap_mem' := fun c ↦
        Set.mem_iUnion₂.mpr ⟨⊥, hbotS, (⊥ : IntermediateField F E).algebraMap_mem c⟩ }
  have hU_eq : sSup S = U :=
    le_antisymm (sSup_le fun M hM x hx ↦ Set.mem_iUnion₂.mpr ⟨M, hM, hx⟩)
      (fun x hx ↦ by
        obtain ⟨M, hM, hxM⟩ := Set.mem_iUnion₂.mp hx
        exact le_sSup hM hxM)
  have hmem_sSup : ∀ x : E, ∃ M ∈ S, x ∈ M := fun x ↦ by
    have hx : x ∈ U := hU_eq ▸ htop.symm ▸ trivial
    obtain ⟨M, hM, hxM⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨M, hM, hxM⟩
  rw [ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois]
  intro M hM_fin hM_gal
  rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank F M]
  classical
  let bM := Module.finBasis F M
  choose G hGS hGb using fun i ↦ hmem_sSup (bM i : E)
  have hfin_sup : ∃ G₀ ∈ S, ∀ i, G i ≤ G₀ := by
    suffices ∀ s : Finset (Fin (Module.finrank F M)), ∃ G₀ ∈ S, ∀ i ∈ s, G i ≤ G₀ by
      obtain ⟨G₀, hG₀S, hle⟩ := this Finset.univ
      exact ⟨G₀, hG₀S, fun i ↦ hle i (Finset.mem_univ i)⟩
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊥, ⟨inferInstance, ?_⟩, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      rw [IntermediateField.finrank_bot]
      exact Nat.coprime_one_left p
    | insert a s _ ih =>
      obtain ⟨G₀, hG₀S, hle⟩ := ih
      obtain ⟨G₁, hG₁S, hle1, hle2⟩ := hS_dir (G a) (hGS a) G₀ hG₀S
      refine ⟨G₁, hG₁S, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hle1
      · exact (hle i his).trans hle2
  obtain ⟨G₀, ⟨hG₀_fin, hG₀_cop⟩, hG₀_le⟩ := hfin_sup
  have hMG₀ : M ≤ G₀ := by
    intro x hx
    have hspan : (⟨x, hx⟩ : M) ∈ Submodule.span F (Set.range bM) := by rw [bM.span_eq]; trivial
    suffices ∀ y ∈ Submodule.span F (Set.range bM), (y : E) ∈ G₀ from this ⟨x, hx⟩ hspan
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩; exact hG₀_le i (hGb i)
    · exact zero_mem G₀
    · intro u v _ _ hu hv; exact add_mem hu hv
    · intro c u _ hu
      have hc : ((c • u : M) : E) = algebraMap F E c * (u : E) := by simp [Algebra.smul_def]
      rw [hc]
      exact mul_mem (G₀.algebraMap_mem c) hu
  have hdvd : Module.finrank F M ∣ Module.finrank F G₀ := by
    let : Algebra M G₀ := RingHom.toAlgebra (IntermediateField.inclusion hMG₀)
    have : IsScalarTower F M G₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact ⟨Module.finrank M G₀, (Module.finrank_mul_finrank F M G₀).symm⟩
  exact hG₀_cop.coprime_dvd_left hdvd

end AbelianProPPrimeHelpers

section Lemma718

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Auxiliary step for **Kuhlmann, Lemma 7.18**: if `E/F` is algebraic with `L₀` an intermediate
field such that `vE / vL₀` is a `p`-group (`p = ExpChar 𝓀[E]`), then any `σ ∈ G^i(E/F)` fixing `L₀`
has trivial inertia pairing `inertiaPairingHom F E σ = 1`. -/
private theorem inertiaPairingHom_eq_one_of_isPGroup_fixing
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    {p : ℕ} [ExpChar 𝓀[E] p]
    (L₀ : IntermediateField F E)
    [ValuativeRel L₀] [ValuativeExtension L₀ E]
    (hvp : IsPGroup p ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup L₀ E))
    (σ : (ValuativeRel.valuation E).valuationSubring.inertiaGroup F)
    (hσ : σ.1 ∈ L₀.fixingSubgroup) :
    inertiaPairingHom F E σ = 1 := by
  refine MonoidHom.ext fun q ↦ ?_
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k, hk⟩ := hvp (QuotientGroup.mk γ)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  obtain ⟨u, hu⟩ := hk
  obtain ⟨c, hc⟩ := ValuativeRel.valuation_surjective (K := L₀)
    (u : ValuativeRel.ValueGroupWithZero L₀)
  have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
  have hcE0 : (c : E) ≠ 0 := fun h0 ↦ hc0 (Subtype.ext h0)
  have hσc : σ.1 c.1 = c.1 := (IntermediateField.mem_fixingSubgroup_iff L₀ σ.1).mp hσ c.1 c.2
  have hγ_eq : γ ^ p ^ k = Units.mk0 (ValuativeRel.valuation E c.1)
      ((Valuation.ne_zero_iff _).mpr hcE0) := by
    apply Units.ext
    have h1 := congrArg Units.val hu
    change mapValueGroupWithZero L₀ E (u : ValuativeRel.ValueGroupWithZero L₀) =
      (γ : ValuativeRel.ValueGroupWithZero E) ^ p ^ k at h1
    rw [← hc, mapValueGroupWithZero_valuation] at h1
    exact h1.symm
  apply eq_one_of_pow_expChar_pow_eq_one p (n := k)
  rw [← map_pow, ← QuotientGroup.mk_pow, hγ_eq]
  apply Units.ext
  have hval := inertiaPairingHom_apply_valuation F E σ (Units.mk0 c.1 hcE0)
  change (inertiaPairingHom F E σ
    (QuotientGroup.mk (Units.mk0 (ValuativeRel.valuation E (Units.mk0 c.1 hcE0 : E))
      ((Valuation.ne_zero_iff _).mpr hcE0))) : 𝓀[E]) = 1
  rw [hval]
  have hdiv : σ.1 c.1 / c.1 = 1 := by rw [hσc, div_self hcE0]
  have hres : (ValuationSubring.ramificationPairingHom F
      (ValuativeRel.valuation E).valuationSubring σ (Units.mk0 c.1 hcE0) :
      IsLocalRing.ResidueField (ValuativeRel.valuation E).valuationSubring) = 1 := by
    change IsLocalRing.residue (ValuativeRel.valuation E).valuationSubring ⟨σ.1 c.1 / c.1, _⟩ = 1
    have hsub :
        (⟨σ.1 c.1 / c.1, by simp [hdiv]⟩ : (ValuativeRel.valuation E).valuationSubring) = 1 :=
      Subtype.ext hdiv
    simp [hsub]
  rw [hres, map_one]

/-- Abstract criterion for `Gal(E/F)` to be pro-`p'`: when `E/F` is abelian Galois with
`G^i(E/F) = ⊤` and `inertiaPairingHom F E` trivial-kernel, `Gal(E/F)` is a pro-`p'`-group. -/
private theorem isProPPrimeGroup_of_inertiaPairingHom_eq_one
    {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    {p : ℕ} [ExpChar 𝓀[E] p] (hp : p.Prime ∨ p = 1)
    (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (hi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hinj : ∀ σ : (ValuativeRel.valuation E).valuationSubring.inertiaGroup F,
      inertiaPairingHom F E σ = 1 → σ.1 = 1) :
    ValuativeRel.IsProPPrimeGroup p (E ≃ₐ[F] E) := by
  let S : Set (IntermediateField F E) :=
    {M | FiniteDimensional F M ∧ Nat.Coprime (Module.finrank F M) p}
  let L₀ : IntermediateField F E := sSup S
  have hproP : ValuativeRel.IsProPGroup p (E ≃ₐ[L₀] E) :=
    isProPGroup_over_of_forall_coprime_le hcomm hp L₀ fun M hfin hcop ↦ le_sSup ⟨hfin, hcop⟩
  let := ValuativeRel.comap (algebraMap L₀ E)
  have hL₀E : ValuativeExtension L₀ E := ValuativeExtension.of_comap L₀ E
  have hvp : IsPGroup p ((ValuativeRel.ValueGroupWithZero E)ˣ ⧸ valueGroupSubgroup L₀ E) :=
    isPGroup_valueGroupQuotient_of_isProPGroup hproP
  apply isProPPrimeGroup_of_pPrimeJoin_eq_top hcomm
  change L₀ = ⊤
  rw [← InfiniteGalois.fixedField_fixingSubgroup L₀, eq_top_iff]
  intro x _
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hσi : σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F := by
    change σ ∈ ValuativeRel.inertiaGroup F (L := E)
    rw [hi]
    trivial
  have hσ1 : σ = 1 := hinj ⟨σ, hσi⟩ (inertiaPairingHom_eq_one_of_isPGroup_fixing L₀ hvp ⟨σ, hσi⟩ hσ)
  rw [hσ1]
  rfl

/-- **Kuhlmann, Lemma 7.18**: `Gal(V/T)` is a pro-`p'`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isProPPrimeGroup_gal_ramificationField_over_inertiaField :
    ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
      (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
            ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hExpVT : ExpChar 𝓀[VT] (ringExpChar 𝓀[K]) := by
    have hKT : ValuativeExtension K T :=
      valuativeExtension_of_intermediateField (ValuativeRel.inertiaField K (L := L))
    have hExpT : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact expChar_of_injective_ringHom (algebraMap 𝓀[T] 𝓀[VT]).injective (ringExpChar 𝓀[K])
  refine isProPPrimeGroup_of_inertiaPairingHom_eq_one (F := T) (E := VT)
    (expChar_is_prime_or_one 𝓀[K] (ringExpChar 𝓀[K]))
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) ?_
  intro σ hσ
  exact (injective_iff_map_eq_one _).mp (ramificationPairingVHom_injective (K := K) (L := L)) σ.1
    ((congrArg (inertiaPairingHom T VT) (Subtype.ext rfl)).trans hσ)

/-- **Kuhlmann, Lemma 7.18** (finite case): when `L/K` is finite normal, `Gal(V/T)` has order
coprime to `p = ringExpChar 𝓀[K]`. -/
theorem coprime_card_gal_ramificationField_over_inertiaField [FiniteDimensional K L] :
    Nat.Coprime
      (Nat.card (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
            ValuativeRel.inertiaField K (L := L)]
        IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
      (ringExpChar 𝓀[K]) := by
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have : DiscreteTopology (VT ≃ₐ[ValuativeRel.inertiaField K (L := L)] VT) :=
    Finite.instDiscreteTopology
  exact ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp
    (isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L))

/-- **Kuhlmann, Lemma 7.18** (finite Sylow uniqueness): when `L/K` is finite normal and
`p = ringExpChar 𝓀[K]` is prime, `(G^r).subgroupOf G^i` is the unique `p`-Sylow subgroup of
`G^i`. -/
theorem sylow_eq_ramificationGroup_of_finite [FiniteDimensional K L]
    [Fact (ringExpChar 𝓀[K]).Prime]
    (P : Sylow (ringExpChar 𝓀[K]) (ValuativeRel.inertiaGroup K (L := L))) :
    (P : Subgroup (ValuativeRel.inertiaGroup K (L := L))) =
      (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
        (ValuativeRel.inertiaGroup K (L := L)) := by
  let Gi := ValuativeRel.inertiaGroup K (L := L)
  let GrSub : Subgroup Gi := (ValuativeRel.ramificationGroup K (L := L)).subgroupOf Gi
  have hGrP : IsPGroup (ringExpChar 𝓀[K]) GrSub :=
    (isPGroup_ramificationGroup (K := K) (L := L)).of_equiv
      (Subgroup.subgroupOfEquivOfLe ValuativeRel.ramificationGroup_le_inertiaGroup).symm
  have hle : GrSub ≤ P := hGrP.le_sylow_of_normal P
  have hge : (P : Subgroup Gi) ≤ GrSub := by
    intro g hg
    let q : Gi ⧸ GrSub := QuotientGroup.mk g
    have hp_q : IsPGroup (ringExpChar 𝓀[K])
        ((P : Subgroup Gi).map (QuotientGroup.mk' GrSub)) :=
      P.isPGroup.map (QuotientGroup.mk' GrSub)
    have hcop_q : Nat.Coprime (Nat.card (Gi ⧸ GrSub)) (ringExpChar 𝓀[K]) := by
      rw [Nat.card_congr (inertiaQuotientRamificationEquivGal (K := K) (L := L)).toEquiv]
      exact coprime_card_gal_ramificationField_over_inertiaField (K := K) (L := L)
    have hp'_q : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K])
        ((P : Subgroup Gi).map (QuotientGroup.mk' GrSub)) :=
      (ValuativeRel.isPPrimeGroup_iff_coprime_card.mpr hcop_q).to_subgroup _
    have : Subsingleton ((P : Subgroup Gi).map (QuotientGroup.mk' GrSub)) :=
      ValuativeRel.subsingleton_of_isPGroup_of_isPPrimeGroup hp_q hp'_q
    have hq1 : (⟨q, ⟨g, hg, rfl⟩⟩ : (P : Subgroup Gi).map (QuotientGroup.mk' GrSub)) = 1 :=
      Subsingleton.elim _ _
    exact (QuotientGroup.eq_one_iff g).mp (congrArg Subtype.val hq1)
  exact le_antisymm hge hle

/-- **Kuhlmann, Lemma 7.18** (arbitrary-degree pro-`p` maximality): every subgroup `H` of `G^i`
that is a pro-`p`-group (for the subspace Krull topology) is contained in `G^r`. -/
theorem le_ramificationGroup_of_isProPGroup {H : Subgroup (L ≃ₐ[K] L)}
    (hH_le : H ≤ ValuativeRel.inertiaGroup K (L := L))
    (hHp : ValuativeRel.IsProPGroup (ringExpChar 𝓀[K]) H) :
    H ≤ ValuativeRel.ramificationGroup K (L := L) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  have hcomm : IsMulCommutative (VT ≃ₐ[T] VT) :=
    isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L)
  have hTfix : T.fixingSubgroup = B.inertiaGroup K := ValuationSubring.fixingSubgroup_inertiaField B
  let ιH : H →* T.fixingSubgroup :=
    { toFun := fun g ↦ ⟨g.1, hTfix.symm ▸ hH_le g.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hιH_cont : Continuous ιH := continuous_subtype_val.subtype_mk _
  let resH : H →* (VT ≃ₐ[T] VT) :=
    ((AlgEquiv.restrictNormalHom VT).comp
      (ValuativeRel.fixingSubgroupEquivContinuous T).toMonoidHom).comp ιH
  have hresH_cont : Continuous resH :=
    ((InfiniteGalois.restrictNormalHom_continuous VT).comp
      (ValuativeRel.fixingSubgroupEquivContinuous T).continuous).comp hιH_cont
  intro g hg
  rw [← ValuativeRel.fixingSubgroup_ramificationField, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let E : IntermediateField T VT := IntermediateField.adjoin T ({(⟨x, hx⟩ : VT)} : Set VT)
  have hE_fin : FiniteDimensional T E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  have hE_gal : IsGalois T E := isGalois_of_isMulCommutative hcomm E
  let resE : H →* (E ≃ₐ[T] E) := (AlgEquiv.restrictNormalHom E).comp resH
  have hresE_cont : Continuous resE :=
    (InfiniteGalois.restrictNormalHom_continuous E).comp hresH_cont
  have hker_open : IsOpen (resE.ker : Set H) := by
    have : DiscreteTopology (E ≃ₐ[T] E) := Finite.instDiscreteTopology
    exact (isOpen_discrete ({1} : Set (E ≃ₐ[T] E))).preimage hresE_cont
  have hp_img : IsPGroup (ringExpChar 𝓀[K]) resE.range :=
    (hHp resE.ker hker_open).of_equiv (QuotientGroup.quotientKerEquivRange resE)
  have hp'_E : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K]) (E ≃ₐ[T] E) :=
    (ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois.mp
      (isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L))) E hE_fin hE_gal
  have : Subsingleton resE.range :=
    ValuativeRel.subsingleton_of_isPGroup_of_isPPrimeGroup hp_img (hp'_E.to_subgroup _)
  have h1 : resE ⟨g, hg⟩ = 1 :=
    congrArg Subtype.val (Subsingleton.elim (⟨resE ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩ : resE.range) 1)
  have hcomm1 := AlgEquiv.restrictNormal_commutes (resH ⟨g, hg⟩) E
    ⟨⟨x, hx⟩, IntermediateField.mem_adjoin_simple_self T _⟩
  change ((resE ⟨g, hg⟩) ⟨⟨x, hx⟩, _⟩ : VT) = resH ⟨g, hg⟩ ⟨x, hx⟩ at hcomm1
  rw [h1] at hcomm1
  have hcomm2 := AlgEquiv.restrictNormal_commutes (T.fixingSubgroupEquiv (ιH ⟨g, hg⟩)) VT ⟨x, hx⟩
  change (resH ⟨g, hg⟩ ⟨x, hx⟩ : L) = g x at hcomm2
  exact hcomm2.symm.trans (congrArg Subtype.val hcomm1.symm)

end Lemma718

end ValuativeExtension
