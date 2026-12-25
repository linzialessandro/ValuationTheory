/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ArtinSchreierProjective
public import ValuationTheory.Tame.InertiaGalContinuous

/-!
# Projectivity of Sylow `p`-subgroups of `G / G^r` (Kuhlmann, §13.8, Lemma 13.29)

Proves that for a henselian valued field `(K, v)` of residue characteristic `p > 0`, every profinite
Sylow `p`-subgroup of `Gal(K^r / K) ≃ₜ* G / G^r` is a projective (`p`-free) pro-`p`-group.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.8, Lemma 13.29 (p. 338).
-/

@[expose] public section

namespace ValuativeRel

open scoped ValuativeRel

universe u

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K
local notation "Kˢᵉᵖ" => separableClosure K (AlgebraicClosure K)

section Lemma1329

variable [ValuativeRel K] [IsHenselian K]

private noncomputable def inertiaInRamField :
    IntermediateField K (absoluteRamificationField K) where
  carrier := {x | x.1 ∈ absoluteInertiaField K}
  mul_mem' := fun hx hy ↦ (absoluteInertiaField K).mul_mem hx hy
  one_mem' := (absoluteInertiaField K).one_mem
  add_mem' := fun hx hy ↦ (absoluteInertiaField K).add_mem hx hy
  zero_mem' := (absoluteInertiaField K).zero_mem
  inv_mem' := fun _ hx ↦ (absoluteInertiaField K).inv_mem hx
  algebraMap_mem' := fun k ↦ (absoluteInertiaField K).algebraMap_mem k

private noncomputable def inertiaInRamFieldEquiv :
    inertiaInRamField (K := K) ≃ₐ[K] absoluteInertiaField K where
  toFun := fun x ↦ ⟨x.1.1, x.2⟩
  invFun := fun y ↦ ⟨⟨y.1, absoluteInertiaField_le_absoluteRamificationField K y.2⟩, y.2⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  commutes' := fun _ ↦ rfl

private theorem isProPPrimeGroup_fixingSubgroup_inertiaInRamField
    {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p] :
    IsProPPrimeGroup p (inertiaInRamField (K := K)).fixingSubgroup := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let Ki := absoluteInertiaField K
  let Kr := absoluteRamificationField K
  let Ki_in_Kr := inertiaInRamField (K := K)
  let eKi := inertiaInRamFieldEquiv (K := K)
  have hexp : ringExpChar 𝓀[K] = p := by
    have : ExpChar 𝓀[K] p := ExpChar.prime hp.out
    exact ringExpChar.eq 𝓀[K] p
  let Kr_over_Ki :=
    IntermediateField.extendScalars (absoluteInertiaField_le_absoluteRamificationField K)
  have hp'_ext : IsProPPrimeGroup p (Kr_over_Ki ≃ₐ[Ki] Kr_over_Ki) := by
    rw [← hexp]
    open ValuativeExtension in
    exact isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField K
  let φ : (Kr ≃ₐ[Ki_in_Kr] Kr) →* (Kr_over_Ki ≃ₐ[Ki] Kr_over_Ki) :=
    { toFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, x.2⟩).1, (τ ⟨x.1, x.2⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, x.2⟩).1, (τ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x ↦
            Subtype.ext (congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x ↦
            Subtype.ext (congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y ↦
            Subtype.ext (congrArg Subtype.val (map_mul τ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y ↦
            Subtype.ext (congrArg Subtype.val (map_add τ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun y ↦ Subtype.ext <|
            congrArg Subtype.val (τ.commutes (eKi.symm y)) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  have hφ_bij : Function.Bijective φ :=
    ⟨fun τ₁ τ₂ h ↦ AlgEquiv.ext fun x ↦ Subtype.ext (congrArg Subtype.val
        (AlgEquiv.congr_fun h ⟨x.1, x.2⟩)),
     fun ρ ↦
      ⟨{ toFun := fun x ↦ ⟨(ρ ⟨x.1, x.2⟩).1, (ρ ⟨x.1, x.2⟩).2⟩
         invFun := fun x ↦ ⟨(ρ.symm ⟨x.1, x.2⟩).1, (ρ.symm ⟨x.1, x.2⟩).2⟩
         left_inv := fun x ↦
           Subtype.ext (congrArg Subtype.val (ρ.symm_apply_apply ⟨x.1, x.2⟩))
         right_inv := fun x ↦
           Subtype.ext (congrArg Subtype.val (ρ.apply_symm_apply ⟨x.1, x.2⟩))
         map_mul' := fun x y ↦
           Subtype.ext (congrArg Subtype.val (map_mul ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
         map_add' := fun x y ↦
           Subtype.ext (congrArg Subtype.val (map_add ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
         commutes' := fun y ↦ Subtype.ext <|
           congrArg Subtype.val (ρ.commutes (eKi y)) },
       by ext x; rfl⟩⟩
  let eKr : Kr ≃+* Kr_over_Ki :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hφ_cont : Continuous φ := continuous_gal_of_ringEquiv eKr φ fun _ _ ↦ rfl
  have : IsGalois Ki_in_Kr Kr := IsGalois.tower_top_of_isGalois K Ki_in_Kr Kr
  have : IsGalois Ki Kr_over_Ki :=
    ValuationSubring.isGalois_ramificationField_over_inertiaField
      (K := K) (valuation K̃).valuationSubring
  have : T2Space (Kr_over_Ki ≃ₐ[Ki] Kr_over_Ki) :=
    (InfiniteGalois.continuousMulEquivToLimit Ki Kr_over_Ki).toHomeomorph.symm.t2Space
  let eKer : Ki_in_Kr.fixingSubgroup ≃ₜ* (Kr_over_Ki ≃ₐ[Ki] Kr_over_Ki) :=
    (fixingSubgroupEquivContinuous Ki_in_Kr).trans
      (continuousMulEquiv_of_bijective φ hφ_cont hφ_bij)
  exact hp'_ext.of_continuousMulEquiv eKer.symm

/-- **Kuhlmann, §13.8, Lemma 13.29 (on `Gal(K^r / K)`)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, every profinite Sylow
`p`-subgroup of `Gal(K^r / K)` is a projective (`p`-free) pro-`p`-group. -/
theorem isProjectiveProP_of_isProfiniteSylow_gal_absoluteRamificationField
    {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (P : ClosedSubgroup (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K))
    (hP : IsProfiniteSylow p P) :
    IsProjectiveProP p P := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let Ki := absoluteInertiaField K
  let Kr := absoluteRamificationField K
  let Ki_in_Kr := inertiaInRamField (K := K)
  let eKi := inertiaInRamFieldEquiv (K := K)
  have : Normal K Ki_in_Kr := Normal.of_algEquiv eKi.symm
  let res : (Kr ≃ₐ[K] Kr) →* (Ki ≃ₐ[K] Ki) :=
    (AlgEquiv.autCongr eKi).toMonoidHom.comp (AlgEquiv.restrictNormalHom Ki_in_Kr)
  have hres_cont : Continuous res :=
    (autCongrContinuous eKi).continuous.comp
      (InfiniteGalois.restrictNormalHom_continuous Ki_in_Kr)
  have hres_ker : res.ker = Ki_in_Kr.fixingSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← (AlgEquiv.autCongr eKi).map_one, (AlgEquiv.autCongr eKi).injective.eq_iff,
      ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker Ki_in_Kr]
  have hker_p' : IsProPPrimeGroup p Ki_in_Kr.fixingSubgroup :=
    isProPPrimeGroup_fixingSubgroup_inertiaInRamField (K := K)
  -- Since `P` is pro-`p` and `res.ker` is pro-`p'`, `P ∩ res.ker = ⊥`.
  have hres_inj_P : Function.Injective (res.comp P.toSubgroup.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    by_contra hxne
    have hx1 : x.1 ≠ 1 := fun h ↦ hxne (Subtype.ext h)
    have hex_a : ∃ a : Kr, x.1 a ≠ a := by
      by_contra! h; exact hx1 (AlgEquiv.ext h)
    obtain ⟨a, ha⟩ := hex_a
    let Ea : IntermediateField K Kr := IntermediateField.adjoin K ({a} : Set Kr)
    have : FiniteDimensional K Ea :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    let E : IntermediateField K Kr := IntermediateField.normalClosure K Ea Kr
    have hE_open : IsOpen (E.fixingSubgroup : Set (Kr ≃ₐ[K] Kr)) :=
      IntermediateField.fixingSubgroup_isOpen E
    have hE_norm : E.fixingSubgroup.Normal :=
      (InfiniteGalois.normal_iff_isGalois E).mpr inferInstance
    let U : OpenNormalSubgroup (Kr ≃ₐ[K] Kr) := ⟨⟨E.fixingSubgroup, hE_open⟩, hE_norm⟩
    have hxnotU : x.1 ∉ U.toSubgroup := fun h ↦ ha <| h ⟨a,
      IntermediateField.le_normalClosure Ea (IntermediateField.subset_adjoin K {a} rfl)⟩
    have hx_ker : x.1 ∈ Ki_in_Kr.fixingSubgroup := hres_ker ▸ hx
    let q : (Kr ≃ₐ[K] Kr) ⧸ U.toSubgroup := QuotientGroup.mk x.1
    have hqp : ∃ k : ℕ, q ^ p ^ k = 1 := by
      let UP : Subgroup P := U.toSubgroup.subgroupOf P.toSubgroup
      have : UP.Normal := U.isNormal'.subgroupOf _
      have hUP_open : IsOpen (UP : Set P) := U.isOpen'.preimage continuous_subtype_val
      obtain ⟨k, hk⟩ := hP.1 UP hUP_open (QuotientGroup.mk x)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
      refine ⟨k, ?_⟩
      change (QuotientGroup.mk x.1 : (Kr ≃ₐ[K] Kr) ⧸ U.toSubgroup) ^ p ^ k = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hk
    have hqp' : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ q ^ n = 1 := by
      let Uker : Subgroup Ki_in_Kr.fixingSubgroup := U.toSubgroup.subgroupOf Ki_in_Kr.fixingSubgroup
      have : Uker.Normal := U.isNormal'.subgroupOf _
      have hUker_open : IsOpen (Uker : Set Ki_in_Kr.fixingSubgroup) :=
        U.isOpen'.preimage continuous_subtype_val
      obtain ⟨n, hn_pos, hn_cop, hn_pow⟩ := hker_p' Uker hUker_open (QuotientGroup.mk ⟨x.1, hx_ker⟩)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn_pow
      refine ⟨n, hn_pos, hn_cop, ?_⟩
      change (QuotientGroup.mk x.1 : (Kr ≃ₐ[K] Kr) ⧸ U.toSubgroup) ^ n = 1
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact hn_pow
    obtain ⟨k, hk⟩ := hqp
    obtain ⟨n, _, hcop, hn⟩ := hqp'
    have hord : orderOf q = 1 :=
      Nat.eq_one_of_dvd_one
        ((hcop.symm.pow_left k).gcd_eq_one ▸
          Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hk) (orderOf_dvd_of_pow_eq_one hn))
    exact hxnotU ((QuotientGroup.eq_one_iff x.1).mp (orderOf_eq_one_iff.mp hord))
  -- Transport `P ≃ₜ* P.map res ≤ Gal(K^i / K) ≃ₜ* Gal(𝓀[K̃] / 𝓀[K])` and apply Artin–Schreier.
  have : T2Space (Ki ≃ₐ[K] Ki) :=
    (InfiniteGalois.continuousMulEquivToLimit K Ki).toHomeomorph.symm.t2Space
  let Q : ClosedSubgroup (Ki ≃ₐ[K] Ki) :=
    ⟨P.toSubgroup.map res, (P.isClosed'.isCompact.image hres_cont).isClosed⟩
  let fPQ : P →* Q := (res.comp P.toSubgroup.subtype).codRestrict Q.toSubgroup
    fun x ↦ ⟨x.1, x.2, rfl⟩
  have hfPQ_cont : Continuous fPQ := (hres_cont.comp continuous_subtype_val).subtype_mk _
  have hfPQ_bij : Function.Bijective fPQ :=
    ⟨fun _ _ h ↦ hres_inj_P (congrArg Subtype.val h), fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.isClosed'.isCompact
  let ePQ : P ≃ₜ* Q := continuousMulEquiv_of_bijective fPQ hfPQ_cont hfPQ_bij
  let eRes : (Ki ≃ₐ[K] Ki) ≃ₜ* (𝓀[K̃] ≃ₐ[𝓀[K]] 𝓀[K̃]) :=
    absoluteInertiaFieldGalContinuousMulEquiv (K := K)
  let Q' : ClosedSubgroup (𝓀[K̃] ≃ₐ[𝓀[K]] 𝓀[K̃]) :=
    ⟨Q.toSubgroup.map eRes.toMonoidHom, eRes.toHomeomorph.isClosedMap _ Q.isClosed'⟩
  have hmemQ : ∀ y : Q', eRes.symm y.1 ∈ Q := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; change eRes.symm (eRes x) ∈ Q
    rwa [eRes.symm_apply_apply]
  let eQQ' : Q ≃ₜ* Q' :=
    { toFun := fun x ↦ ⟨eRes x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨eRes.symm y.1, hmemQ y⟩
      left_inv := fun x ↦ Subtype.ext (eRes.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eRes.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul eRes x.1 y.1)
      continuous_toFun :=
        (eRes.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
      continuous_invFun := (eRes.symm.continuous.comp continuous_subtype_val).subtype_mk hmemQ }
  have : IsAlgClosed 𝓀[K̃] := isAlgClosed_residueField
  have hQ'_proP : IsProPGroup p Q' := (hP.1.of_continuousMulEquiv ePQ).of_continuousMulEquiv eQQ'
  have hQ'_proj : IsProjectiveProP p Q' :=
    isProjectiveProP_of_closedSubgroup_gal_algClosed Q' hQ'_proP
  exact hQ'_proj.of_continuousMulEquiv (ePQ.trans eQQ').symm

/-- **Kuhlmann, §13.8, Lemma 13.29 (on `G / G^r`)**:
For a henselian valued field `(K, v)` of residue characteristic `p > 0`, every profinite Sylow
`p`-subgroup of `Gal(K^sep / K) ⧸ fixingSubgroup K^r` is a projective (`p`-free) pro-`p`-group. -/
theorem isProjectiveProP_of_isProfiniteSylow_gal_quotient_ramFieldInSep
    {p : ℕ} [Fact p.Prime] [CharP 𝓀[K] p] :
    letI : (ramFieldInSep (K := K)).fixingSubgroup.Normal :=
      (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr isGalois_ramFieldInSep
    ∀ P : ClosedSubgroup ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ (ramFieldInSep (K := K)).fixingSubgroup),
      IsProfiniteSylow p P → IsProjectiveProP p P := by
  have : IsGalois K (ramFieldInSep (K := K)) := isGalois_ramFieldInSep
  have hnorm : (ramFieldInSep (K := K)).fixingSubgroup.Normal :=
    (InfiniteGalois.normal_iff_isGalois (ramFieldInSep (K := K))).mpr this
  let N : ClosedSubgroup (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    ⟨(ramFieldInSep (K := K)).fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed _⟩
  have : T2Space (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) :=
    (InfiniteGalois.continuousMulEquivToLimit K Kˢᵉᵖ).toHomeomorph.symm.t2Space
  have : T2Space ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) := t2Space_quotient_closed N
  have : TotallyDisconnectedSpace ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closed N
  let res : (Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) →*
      (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) :=
    (AlgEquiv.autCongr (ramFieldInSepEquiv (K := K))).toMonoidHom.comp
      (AlgEquiv.restrictNormalHom (ramFieldInSep (K := K)))
  have hres_cont : Continuous res :=
    (autCongrContinuous (ramFieldInSepEquiv (K := K))).continuous.comp
      (InfiniteGalois.restrictNormalHom_continuous (ramFieldInSep (K := K)))
  have hres_surj : Function.Surjective res :=
    (AlgEquiv.autCongr (ramFieldInSepEquiv (K := K))).surjective.comp
      (AlgEquiv.restrictNormalHom_surjective Kˢᵉᵖ)
  have hres_ker : res.ker = N.toSubgroup := by
    ext σ
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      ← (AlgEquiv.autCongr (ramFieldInSepEquiv (K := K))).map_one,
      (AlgEquiv.autCongr (ramFieldInSepEquiv (K := K))).injective.eq_iff,
      ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker (ramFieldInSep (K := K))]
  let φ : ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) →*
      (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) :=
    QuotientGroup.lift N.toSubgroup res fun _ hx ↦ hres_ker.symm ▸ hx
  have hφ_cont : Continuous φ := continuous_coinduced_dom.mpr hres_cont
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun y ↦ let ⟨x, hx⟩ := hres_surj y; ⟨QuotientGroup.mk x, hx⟩⟩
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hres_ker]
    exact hq
  have : T2Space (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) :=
    (InfiniteGalois.continuousMulEquivToLimit K
      (absoluteRamificationField K)).toHomeomorph.symm.t2Space
  let e : ((Kˢᵉᵖ ≃ₐ[K] Kˢᵉᵖ) ⧸ N.toSubgroup) ≃ₜ*
      (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) :=
    continuousMulEquiv_of_bijective φ hφ_cont hφ_bij
  intro P hP
  let Q : ClosedSubgroup (absoluteRamificationField K ≃ₐ[K] absoluteRamificationField K) :=
    ⟨P.toSubgroup.map e.toMonoidHom, (P.isClosed'.isCompact.image e.continuous).isClosed⟩
  have hQ_syl : IsProfiniteSylow p Q := hP.of_continuousMulEquiv e
  have hQ_proj : IsProjectiveProP p Q :=
    isProjectiveProP_of_isProfiniteSylow_gal_absoluteRamificationField Q hQ_syl
  have hmem : ∀ y : Q, e.symm y.1 ∈ P := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxy⟩; rw [← hxy]; change e.symm (e x) ∈ P; rwa [e.symm_apply_apply]
  let ePQ : P ≃ₜ* Q :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, hmem y⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
      continuous_toFun :=
        (e.continuous.comp continuous_subtype_val).subtype_mk fun x ↦ ⟨x.1, x.2, rfl⟩
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem }
  exact hQ_proj.of_continuousMulEquiv ePQ.symm

end Lemma1329

end ValuativeRel
