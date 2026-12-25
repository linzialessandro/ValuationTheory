/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.RamificationSylow
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Abstract tame Galois extension core (for Kuhlmann, Theorem 7.19)

This file develops the abstract-field machinery underlying **Kuhlmann, Theorem 7.19**, free of
`IntermediateField.extendScalars` wrappers so that elaborator and kernel checks stay fast:

* `ValuativeExtension.tame_finite_galois_core` : for a finite Galois extension `E/F` with
  `G^i(E/F) = ⊤` and `Nat.Coprime [E:F] (ringExpChar 𝓀[F])`, proves `[E:F] = ramificationIdx F E`,
  `inertiaDeg F E = 1`, `vE / vF` is a `p'`-group, `inertiaPairingHom F E` is bijective, and
  `Nonempty ((E ≃ₐ[F] E) ≃* valueGroupQuotient F E)`.
* `ValuativeExtension.tame_abelian_galois_properties` : for an arbitrary-degree abelian pro-`p'`
  Galois extension `E/F` with `G^i(E/F) = ⊤`, proves `𝓀[F] → 𝓀[E]` is surjective, `vE / vF` is a
  `p'`-group, and `inertiaPairingHom F E` is surjective onto `Hom(vE/vF, 𝓀[E]ˣ)`.
* `ValuativeExtension.tame_abelian_mem_fixingSubgroup_iff` : for any intermediate field `K'` of
  `E/F`, `σ ∈ K'.fixingSubgroup` iff `inertiaPairingHom F E σ` vanishes on `vK' / vF`.
* `ValuativeExtension.tame_abelian_intermediate_finrank_eq_ramificationIdx` : for any intermediate
  fields `F ≤ K₀ ≤ K₁ ≤ E` with `K₁ / K₀` finite, `[K₁ : K₀] = ramificationIdx K₀ K₁` and
  `inertiaDeg K₀ K₁ = 1`.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Helpers

/-- Unfold `ValuativeRel.inertiaGroup F (L := E) = ⊤` to membership in the `ValuationSubring`
inertia group. -/
lemma mem_inertiaGroup_of_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel E] (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤) (σ : E ≃ₐ[F] E) :
    σ ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F := by
  change σ ∈ ValuativeRel.inertiaGroup F (L := E)
  rw [hGi]
  trivial

/-- Canonical inclusion `(vE / vF)_{p'} →* vE / vF` is injective. -/
lemma pPrimeQuotientIncl_injective (p : ℕ) {G : Type*} [CommGroup G] (H : Subgroup G) :
    Function.Injective (pPrimeQuotientIncl p H) := by
  rw [injective_iff_map_eq_one]
  intro q hq
  obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
  change QuotientGroup.mk g = (1 : G ⧸ H) at hq
  rw [QuotientGroup.eq_one_iff] at hq ⊢
  exact hq

/-- Bijectivity from injectivity and equal `Nat.card` on finite types. -/
private lemma bijective_of_injective_of_card_eq {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hinj : Function.Injective f) (hcard : Nat.card α = Nat.card β) :
    Function.Bijective f := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, by simpa only [← Nat.card_eq_fintype_card] using hcard⟩

/-- In an abelian Galois extension `E/F`, every intermediate field `M` is Galois over `F`. -/
lemma isGalois_intermediateField_of_comm {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    (M : IntermediateField F E) : IsGalois F M := by
  have : M.fixingSubgroup.Normal :=
    ⟨fun n hn g ↦ by rw [hcomm.is_comm.comm g n, mul_inv_cancel_right]; exact hn⟩
  exact (InfiniteGalois.normal_iff_isGalois M).mp inferInstance

/-- If `G^i(E/F) = ⊤` for a Galois extension `E/F`, then `G^i(M/F) = ⊤` for every normal
intermediate field `M` of `E/F`. -/
lemma inertiaGroup_eq_top_of_normal_subextension {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] [ValuativeRel E]
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (M : IntermediateField F E) [Normal F M] :
    letI := ValuativeRel.comap (algebraMap M E)
    ValuativeRel.inertiaGroup F (L := M) = ⊤ := by
  let := ValuativeRel.comap (algebraMap M E)
  rw [eq_top_iff]
  intro σ _
  change σ ∈ (ValuativeRel.valuation M).valuationSubring.inertiaGroup F
  rw [ValuationSubring.mem_inertiaGroup_iff]
  intro x hx
  let σE : E ≃ₐ[F] E := σ.liftNormal E
  have hσE : σE ∈ (ValuativeRel.valuation E).valuationSubring.inertiaGroup F :=
    mem_inertiaGroup_of_eq_top hGi σE
  have hxE : (x : E) ∈ (ValuativeRel.valuation E).valuationSubring := by
    rw [ValuativeRel.valuationSubring_comap] at hx
    exact hx
  have hnuE : σE x - x ∈ (ValuativeRel.valuation E).valuationSubring.nonunits :=
    (ValuationSubring.mem_inertiaGroup_iff.mp hσE) x hxE
  have hcomm : (σ x : E) = σE x := (AlgEquiv.liftNormal_commutes σ E x).symm
  rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnuE ⊢
  rw [← map_one (ValuativeRel.valuation M), ← (ValuativeRel.valuation M).vlt_iff_lt,
    ← ValuativeRel.not_vle, ValuativeRel.comap_vle_iff]
  intro hge
  have hge' : (1 : E) ≤ᵥ (σ x : E) - (x : E) := hge
  rw [hcomm, (ValuativeRel.valuation E).vle_iff_le, map_one] at hge'
  exact hnuE.not_ge hge'

/-- For an abelian pro-`p'` Galois extension `E/F`, every finite intermediate field `M` has degree
coprime to `p`. -/
lemma coprime_finrank_of_isProPPrimeGroup {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (hcomm : IsMulCommutative (E ≃ₐ[F] E))
    {p : ℕ} (hp' : ValuativeRel.IsProPPrimeGroup p (E ≃ₐ[F] E))
    (M : IntermediateField F E) [FiniteDimensional F M] :
    Nat.Coprime (Module.finrank F M) p := by
  have : IsGalois F M := isGalois_intermediateField_of_comm hcomm M
  have hpro_M : ValuativeRel.IsProPPrimeGroup p (M ≃ₐ[F] M) :=
    hp'.of_continuous_surjective (AlgEquiv.restrictNormalHom M)
      (InfiniteGalois.restrictNormalHom_continuous M)
      (AlgEquiv.restrictNormalHom_surjective E)
  have : DiscreteTopology (M ≃ₐ[F] M) := Finite.instDiscreteTopology
  rw [← IsGalois.card_aut_eq_finrank F M]
  exact ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp hpro_M

end Helpers

section FiniteTameCore

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
  [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]

/-- If `E/F` is a finite Galois extension of degree coprime to `p = ringExpChar 𝓀[F]` with
`G^i(E/F) = ⊤`, then `G^r(E/F) = ⊥` and `inertiaPairingHom F E` restricted to `(vE/vF)_{p'}` is
injective. -/
private theorem inertiaPairingHom_pPrime_injective
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hcop : Nat.Coprime (Module.finrank F E) (ringExpChar 𝓀[F])) :
    let p := ringExpChar 𝓀[F]
    let H := valueGroupSubgroup F E
    let Qp := ValuativeRel.pPrimeDivisibleClosure p H ⧸
      H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H)
    let φ : (E ≃ₐ[F] E) →* (Qp →* 𝓀[E]ˣ) :=
      { toFun := fun σ ↦
          (inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩).comp
            (pPrimeQuotientIncl p H)
        map_one' := by
          ext q; simp only [MonoidHom.comp_apply, MonoidHom.one_apply]
          have h1 : (⟨1, mem_inertiaGroup_of_eq_top hGi 1⟩ :
              (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) = 1 := rfl
          rw [h1, map_one, MonoidHom.one_apply]
        map_mul' := fun σ τ ↦ by
          ext q; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
          have hmul : (⟨σ * τ, mem_inertiaGroup_of_eq_top hGi (σ * τ)⟩ :
              (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) =
              ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ * ⟨τ, mem_inertiaGroup_of_eq_top hGi τ⟩ := rfl
          rw [hmul, map_mul, MonoidHom.mul_apply] }
    Function.Injective φ := by
  intro p H Qp φ
  have hGr_p : IsPGroup p (ValuativeRel.ramificationGroup F (L := E)) :=
    isPGroup_ramificationGroup (K := F) (L := E)
  have hGal_p' : ValuativeRel.IsPPrimeGroup p (E ≃ₐ[F] E) := by
    rw [ValuativeRel.isPPrimeGroup_iff_coprime_card, IsGalois.card_aut_eq_finrank F E]
    exact hcop
  have hGr_sub : Subsingleton (ValuativeRel.ramificationGroup F (L := E)) :=
    ValuativeRel.subsingleton_of_isPGroup_of_isPPrimeGroup hGr_p (hGal_p'.to_subgroup _)
  have hExpE : ExpChar 𝓀[E] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[E]).injective p
  rw [injective_iff_map_eq_one]
  intro σ hσ
  have hker : (⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ :
      (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) ∈
      (inertiaPairingHom F E).ker := by
    rw [MonoidHom.mem_ker]
    refine MonoidHom.ext fun q ↦ ?_
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    have hfin : IsOfFinOrder (QuotientGroup.mk γ : valueGroupQuotient F E) :=
      isOfFinOrder_valueGroupQuotient F E _
    let N := orderOf (QuotientGroup.mk γ : valueGroupQuotient F E)
    have hN_pos : 0 < N := hfin.orderOf_pos
    have hN_pow : γ ^ N ∈ H := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      exact pow_orderOf_eq_one _
    have hsplit : ∃ (k m : ℕ), N = p ^ k * m ∧ 0 < m ∧ Nat.Coprime m p := by
      have hExp : ExpChar 𝓀[F] p := inferInstance
      generalize hpdef : p = p' at hExp
      cases hExp with
      | zero => exact ⟨0, N, by simp, hN_pos, Nat.coprime_one_right N⟩
      | prime hp_prime =>
        refine ⟨N.factorization p', N / p' ^ (N.factorization p'), ?_, ?_, ?_⟩
        · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd N p')).symm
        · exact Nat.div_pos (Nat.le_of_dvd hN_pos (Nat.ordProj_dvd N p'))
            (pow_pos hp_prime.pos _)
        · exact (hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime hN_pos.ne')).symm
    obtain ⟨k, m, hN_eq, hm_pos, hm_cop⟩ := hsplit
    have hγpk : γ ^ p ^ k ∈ ValuativeRel.pPrimeDivisibleClosure p H :=
      ⟨m, hm_pos, hm_cop, by rw [← pow_mul, ← hN_eq]; exact hN_pow⟩
    apply eq_one_of_pow_expChar_pow_eq_one p (n := k)
    rw [← map_pow, ← QuotientGroup.mk_pow]
    exact congrArg (fun f ↦ f (QuotientGroup.mk ⟨γ ^ p ^ k, hγpk⟩)) hσ
  rw [ker_inertiaPairingHom F E, Subgroup.mem_subgroupOf] at hker
  have hmem : σ ∈ ValuativeRel.ramificationGroup F (L := E) := hker
  exact congrArg Subtype.val (Subsingleton.elim (⟨σ, hmem⟩ :
    ValuativeRel.ramificationGroup F (L := E)) 1)

/-- Core cardinality argument of **Kuhlmann, Theorem 7.19** in the finite Galois case. -/
theorem tame_finite_galois_core
    (hGi : ValuativeRel.inertiaGroup F (L := E) = ⊤)
    (hcop : Nat.Coprime (Module.finrank F E) (ringExpChar 𝓀[F])) :
    Module.finrank F E = ramificationIdx F E ∧
    inertiaDeg F E = 1 ∧
    ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[F]) (valueGroupQuotient F E) ∧
    Function.Bijective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) ∧
    Nonempty ((E ≃ₐ[F] E) ≃* valueGroupQuotient F E) := by
  let p := ringExpChar 𝓀[F]
  let H := valueGroupSubgroup F E
  let Qp := ValuativeRel.pPrimeDivisibleClosure p H ⧸
    H.subgroupOf (ValuativeRel.pPrimeDivisibleClosure p H)
  let φ : (E ≃ₐ[F] E) →* (Qp →* 𝓀[E]ˣ) :=
    { toFun := fun σ ↦
        (inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩).comp
          (pPrimeQuotientIncl p H)
      map_one' := by
        ext q; simp only [MonoidHom.comp_apply, MonoidHom.one_apply]
        have h1 : (⟨1, mem_inertiaGroup_of_eq_top hGi 1⟩ :
            (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) = 1 := rfl
        rw [h1, map_one, MonoidHom.one_apply]
      map_mul' := fun σ τ ↦ by
        ext q; simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]
        have hmul : (⟨σ * τ, mem_inertiaGroup_of_eq_top hGi (σ * τ)⟩ :
            (ValuativeRel.valuation E).valuationSubring.inertiaGroup F) =
            ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩ * ⟨τ, mem_inertiaGroup_of_eq_top hGi τ⟩ := rfl
        rw [hmul, map_mul, MonoidHom.mul_apply] }
  have hφ_inj : Function.Injective φ := inertiaPairingHom_pPrime_injective hGi hcop
  have hincl_inj : Function.Injective (pPrimeQuotientIncl p H) := pPrimeQuotientIncl_injective p H
  have hfund : ramificationIdx F E * inertiaDeg F E ≤ Module.finrank F E :=
    ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := E)
  have hf_pos : 0 < inertiaDeg F E := inertiaDeg_pos (K := F) (L := E)
  have he_le : ramificationIdx F E ≤ Module.finrank F E := by nlinarith
  have he_pos : 0 < ramificationIdx F E := one_le_ramificationIdx (K := F) (L := E)
  have hQ_fin : Finite (valueGroupQuotient F E) :=
    Nat.finite_of_card_ne_zero (by change ramificationIdx F E ≠ 0; exact he_pos.ne')
  have hQp_fin : Finite Qp := Finite.of_injective (pPrimeQuotientIncl p H) hincl_inj
  have hQp_p' : ValuativeRel.IsPPrimeGroup p Qp :=
    ValuativeRel.isPPrimeGroup_pPrimeDivisibleClosure_quotient p H
  have hQp_cop : Nat.Coprime (Nat.card Qp) p :=
    ValuativeRel.isPPrimeGroup_iff_coprime_card.mp hQp_p'
  have hexp_pos : 0 < Monoid.exponent Qp :=
    Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have hexp_dvd : Monoid.exponent Qp ∣ Nat.card Qp := by
    let : Fintype Qp := Fintype.ofFinite Qp
    rw [Nat.card_eq_fintype_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ pow_card_eq_one
  have hexp_cop : Nat.Coprime (Monoid.exponent Qp) p := hQp_cop.coprime_dvd_left hexp_dvd
  have hExpE : ExpChar 𝓀[E] p :=
    expChar_of_injective_ringHom (algebraMap 𝓀[F] 𝓀[E]).injective p
  have hNeZero : NeZero ((Monoid.exponent Qp : ℕ) : 𝓀[E]) := by
    constructor
    intro h0
    rcases expChar_is_prime_or_one 𝓀[F] p with hp_prime | hp_one
    · have : CharP 𝓀[E] p := (expChar_prime_iff 𝓀[E] hp_prime).mp hExpE
      have hdvd : p ∣ Monoid.exponent Qp := (CharP.cast_eq_zero_iff 𝓀[E] p _).mp h0
      exact hp_prime.not_dvd_one (hexp_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl)
    · have hE1 : ExpChar 𝓀[E] 1 := hp_one ▸ hExpE
      cases hE1 with
      | zero => exact hexp_pos.ne' (Nat.cast_eq_zero.mp h0)
      | prime hp1 => exact hp1.ne_one rfl
  let algCl := AlgebraicClosure 𝓀[E]
  let post : (Qp →* 𝓀[E]ˣ) →* (Qp →* algClˣ) :=
    { toFun := fun χ ↦ (Units.map (algebraMap 𝓀[E] algCl).toMonoidHom).comp χ
      map_one' := by ext q; simp
      map_mul' := fun χ₁ χ₂ ↦ by ext q; simp }
  have hpost_inj : Function.Injective post := by
    intro χ₁ χ₂ h
    refine MonoidHom.ext fun q ↦ Units.ext ?_
    have h1 := congrArg (fun f : Qp →* algClˣ ↦ (f q : algCl)) h
    exact (algebraMap 𝓀[E] algCl).injective h1
  have hcard_dual : Nat.card (Qp →* algClˣ) = Nat.card Qp :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Qp algCl
  have hdual_fin : Finite (Qp →* algClˣ) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_dual]; exact Nat.card_pos.ne')
  have hhomE_fin : Finite (Qp →* 𝓀[E]ˣ) := Finite.of_injective post hpost_inj
  have h1 : Module.finrank F E ≤ Nat.card (Qp →* 𝓀[E]ˣ) := by
    rw [← IsGalois.card_aut_eq_finrank F E]
    exact Nat.card_le_card_of_injective φ hφ_inj
  have h2 : Nat.card (Qp →* 𝓀[E]ˣ) ≤ Nat.card (Qp →* algClˣ) :=
    Nat.card_le_card_of_injective post hpost_inj
  have h3 : Nat.card Qp ≤ ramificationIdx F E :=
    Nat.card_le_card_of_injective (pPrimeQuotientIncl p H) hincl_inj
  have hfin_eq_e : Module.finrank F E = ramificationIdx F E := by omega
  have hf_eq_1 : inertiaDeg F E = 1 := by nlinarith
  have hcard_Qp_eq : Nat.card Qp = Nat.card (valueGroupQuotient F E) := by
    change Nat.card Qp = ramificationIdx F E
    omega
  have hincl_bij : Function.Bijective (pPrimeQuotientIncl p H) :=
    bijective_of_injective_of_card_eq hincl_inj hcard_Qp_eq
  let eIncl : Qp ≃* valueGroupQuotient F E := MulEquiv.ofBijective _ hincl_bij
  have hQ_p' : ValuativeRel.IsPPrimeGroup p (valueGroupQuotient F E) := hQp_p'.of_equiv eIncl
  have hcard_φ : Nat.card (E ≃ₐ[F] E) = Nat.card (Qp →* 𝓀[E]ˣ) := by
    rw [IsGalois.card_aut_eq_finrank F E]
    omega
  have hφ_bij : Function.Bijective φ := bijective_of_injective_of_card_eq hφ_inj hcard_φ
  have hcard_post : Nat.card (Qp →* 𝓀[E]ˣ) = Nat.card (Qp →* algClˣ) := by omega
  have hpost_bij : Function.Bijective post := bijective_of_injective_of_card_eq hpost_inj hcard_post
  have hpair_bij : Function.Bijective (fun σ : E ≃ₐ[F] E ↦
      inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) := by
    let eComp : (valueGroupQuotient F E →* 𝓀[E]ˣ) ≃* (Qp →* 𝓀[E]ˣ) :=
      { toFun := fun χ ↦ χ.comp eIncl.toMonoidHom
        invFun := fun χ ↦ χ.comp eIncl.symm.toMonoidHom
        left_inv := fun χ ↦ MonoidHom.ext fun q ↦ by simp
        right_inv := fun χ ↦ MonoidHom.ext fun q ↦ by simp
        map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ rfl }
    have hcomp_eq : (fun σ : E ≃ₐ[F] E ↦
        inertiaPairingHom F E ⟨σ, mem_inertiaGroup_of_eq_top hGi σ⟩) = eComp.symm ∘ φ := by
      ext σ q
      simp [eComp, φ, eIncl]
    rw [hcomp_eq]
    exact eComp.symm.bijective.comp hφ_bij
  obtain ⟨eDual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity Qp algCl
  let eGal : (E ≃ₐ[F] E) ≃* valueGroupQuotient F E :=
    ((MulEquiv.ofBijective φ hφ_bij).trans (MulEquiv.ofBijective post hpost_bij)).trans
      (eDual.trans eIncl)
  exact ⟨hfin_eq_e, hf_eq_1, hQ_p', hpair_bij, ⟨eGal⟩⟩

end FiniteTameCore


end ValuativeExtension
