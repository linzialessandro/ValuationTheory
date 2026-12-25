/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteSylow

/-!
# Projective (`p`-free) pro-`p`-groups and finite abelian splitting (Kuhlmann, §13.7)

Defines projective (`p`-free) pro-`p`-groups via the finite `p`-group lifting property, proves
splitting of finite `p`-kernel extensions onto a projective pro-`p`-group, and proves the finite
abelian case of Kuhlmann Theorem 13.28 via Gaschütz's Theorem (Theorem 13.25) and profinite Sylow
`p`-subgroups.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, Theorem 13.28 (p. 337).
-/

@[expose] public section

namespace ValuativeRel

section ProjectiveProP

/-- A topological group `Q` is a projective (`p`-free) pro-`p`-group if it is a pro-`p`-group
satisfying the lifting property against every surjective homomorphism between finite `p`-groups
(equivalently, `Q` is a free pro-`p`-group, or `cd_p(Q) ≤ 1`)
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, p. 337). -/
def IsProjectiveProP (p : ℕ) (Q : Type*) [Group Q] [TopologicalSpace Q] : Prop :=
  IsProPGroup p Q ∧
    ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B]
      [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B],
      IsPGroup p A → ∀ (f : A →* B), Function.Surjective f →
        ∀ (φ : Q →* B), Continuous φ → ∃ ψ : Q →* A, Continuous ψ ∧ f.comp ψ = φ

/-- Projectivity of pro-`p`-groups is invariant under `ContinuousMulEquiv`. -/
theorem IsProjectiveProP.of_continuousMulEquiv {p : ℕ} {Q₁ Q₂ : Type*}
    [Group Q₁] [Group Q₂] [TopologicalSpace Q₁] [TopologicalSpace Q₂]
    (hQ₁ : IsProjectiveProP p Q₁) (e : Q₁ ≃ₜ* Q₂) : IsProjectiveProP p Q₂ := by
  refine ⟨hQ₁.1.of_continuousMulEquiv e, fun A B _ _ _ _ _ _ _ _ hA f hf φ hφ ↦ ?_⟩
  obtain ⟨ψ, hψ_cont, hψ_eq⟩ :=
    hQ₁.2 A B hA f hf (φ.comp e.toMonoidHom) (hφ.comp e.continuous)
  refine ⟨ψ.comp e.symm.toMonoidHom, hψ_cont.comp e.symm.continuous, ?_⟩
  ext x
  have hx : f (ψ (e.symm x)) = φ (e (e.symm x)) := DFunLike.congr_fun hψ_eq (e.symm x)
  rw [e.apply_symm_apply] at hx
  exact hx

private theorem isPGroup_of_normal_of_quotient {p : ℕ} {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (hN : IsPGroup p N) (hQ : IsPGroup p (G ⧸ N)) :
    IsPGroup p G := fun g ↦ by
  obtain ⟨k₂, hk₂⟩ := hQ (QuotientGroup.mk g)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk₂
  obtain ⟨k₁, hk₁⟩ := hN ⟨g ^ p ^ k₂, hk₂⟩
  refine ⟨k₂ + k₁, ?_⟩
  rw [pow_add, pow_mul]
  exact congrArg Subtype.val hk₁

/-- If `P` is a profinite group and `K ◁ P` is a finite normal `p`-subgroup such that `P ⧸ K` is
a projective (`p`-free) pro-`p`-group, then `K` admits a closed complement in `P`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, proof of Theorem 13.28). -/
theorem exists_closedComplement_of_finite_normal_of_isProjectiveProP {p : ℕ}
    {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
    (K : Subgroup P) [hK : K.Normal] [Finite K]
    (hKp : IsPGroup p K) (hQ : IsProjectiveProP p (P ⧸ K)) :
    ∃ H : ClosedSubgroup P, Subgroup.IsComplement' K H.toSubgroup := by
  classical
  have h1V : (1 : P) ∈ ((K : Set P) \ {1})ᶜ := fun h ↦ h.2 rfl
  obtain ⟨U, hUV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((Set.toFinite (K : Set P)).subset Set.sdiff_subset).isClosed.isOpen_compl h1V
  have hUK : U.toSubgroup ⊓ K = ⊥ := eq_bot_iff.mpr fun g ⟨hgU, hgK⟩ ↦
    by_contra fun hne ↦ hUV hgU ⟨hgK, hne⟩
  let qK := QuotientGroup.mk' K
  let qU := QuotientGroup.mk' U.toSubgroup
  have hKU_norm : (K ⊔ U.toSubgroup).Normal := Subgroup.sup_normal K U.toSubgroup
  have hKU_open : IsOpen ((K ⊔ U.toSubgroup : Subgroup P) : Set P) :=
    Subgroup.isOpen_mono le_sup_right U.isOpen'
  let qKU := QuotientGroup.mk' (K ⊔ U.toSubgroup)
  let A := P ⧸ U.toSubgroup
  let B := P ⧸ (K ⊔ U.toSubgroup)
  have : Finite A := finite_quotient_open U.isOpen'
  have : Finite B := finite_quotient_open hKU_open
  have : DiscreteTopology A :=
    (QuotientGroup.discreteTopology_iff (N := U.toSubgroup)).mpr U.isOpen'
  have : DiscreteTopology B :=
    (QuotientGroup.discreteTopology_iff (N := K ⊔ U.toSubgroup)).mpr hKU_open
  have hBp : IsPGroup p B := by
    let M : Subgroup (P ⧸ K) := (K ⊔ U.toSubgroup).map qK
    have : M.Normal := hKU_norm.map qK (QuotientGroup.mk'_surjective K)
    have hMopen : IsOpen (M : Set (P ⧸ K)) := isOpen_coinduced.mpr <|
      show IsOpen (qK ⁻¹' (M : Set (P ⧸ K))) by
        rwa [show qK ⁻¹' (M : Set (P ⧸ K)) = ((K ⊔ U.toSubgroup : Subgroup P) : Set P) from
          Set.ext fun g ↦ mem_map_mk'_of_le le_sup_left g]
    let π : (P ⧸ K) ⧸ M →* B := QuotientGroup.lift M
      (QuotientGroup.map K (K ⊔ U.toSubgroup) (MonoidHom.id P) le_sup_left)
      (by rintro _ ⟨g, hg, rfl⟩; exact (QuotientGroup.eq_one_iff g).mpr hg)
    have hπ_surj : Function.Surjective π := fun b ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ b
      exact ⟨QuotientGroup.mk (qK g), rfl⟩
    exact (hQ.1 M hMopen).of_surjective π hπ_surj
  have hAp : IsPGroup p A := by
    let K' : Subgroup A := K.map qU
    have : K'.Normal := hK.map qU (QuotientGroup.mk'_surjective U.toSubgroup)
    have hK'p : IsPGroup p K' := hKp.of_equiv (mulEquivMapOfInfBot hUK)
    let fA : A ⧸ K' →* B := QuotientGroup.lift K'
      (QuotientGroup.map U.toSubgroup (K ⊔ U.toSubgroup) (MonoidHom.id P) le_sup_right)
      (by rintro _ ⟨k, hk, rfl⟩; exact (QuotientGroup.eq_one_iff k).mpr (Subgroup.mem_sup_left hk))
    have hfA_inj : Function.Injective fA := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup a
      rw [MonoidHom.mem_ker] at hx
      have hgKU : g ∈ K ⊔ U.toSubgroup := (QuotientGroup.eq_one_iff g).mp hx
      rcases Subgroup.mem_sup_of_normal_left.mp hgKU with ⟨k, hk, u, hu, hku⟩
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      refine ⟨k, hk, ?_⟩
      have hqu : qU u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
      rw [← hku, map_mul, hqu, mul_one]
    exact isPGroup_of_normal_of_quotient K' hK'p (hBp.of_injective fA hfA_inj)
  let f : A →* B := QuotientGroup.map U.toSubgroup (K ⊔ U.toSubgroup) (MonoidHom.id P) le_sup_right
  have hf_surj : Function.Surjective f := fun b ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ b
    exact ⟨qU g, rfl⟩
  let φ : P ⧸ K →* B := QuotientGroup.map K (K ⊔ U.toSubgroup) (MonoidHom.id P) le_sup_left
  have hφ_cont : Continuous φ := continuous_coinduced_dom.mpr QuotientGroup.continuous_mk
  let A₀ : Type := Shrink.{0} A
  let B₀ : Type := Shrink.{0} B
  let eA : A₀ ≃* A := Shrink.mulEquiv
  let eB : B₀ ≃* B := Shrink.mulEquiv
  let tA₀ : TopologicalSpace A₀ := ⊥
  let tB₀ : TopologicalSpace B₀ := ⊥
  have : DiscreteTopology A₀ := ⟨rfl⟩
  have : DiscreteTopology B₀ := ⟨rfl⟩
  have : Finite A₀ := Finite.of_equiv A eA.symm.toEquiv
  have : Finite B₀ := Finite.of_equiv B eB.symm.toEquiv
  have hA₀p : IsPGroup p A₀ := hAp.of_equiv eA.symm
  let f₀ : A₀ →* B₀ := (eB.symm.toMonoidHom.comp f).comp eA.toMonoidHom
  have hf₀_surj : Function.Surjective f₀ :=
    (eB.symm.surjective.comp hf_surj).comp eA.surjective
  let φ₀ : P ⧸ K →* B₀ := eB.symm.toMonoidHom.comp φ
  have hφ₀_cont : Continuous φ₀ := (continuous_of_discreteTopology (f := eB.symm)).comp hφ_cont
  obtain ⟨ψ₀, hψ₀_cont, hψ₀_eq⟩ := hQ.2 A₀ B₀ hA₀p f₀ hf₀_surj φ₀ hφ₀_cont
  let ψ : P ⧸ K →* A := eA.toMonoidHom.comp ψ₀
  have hψ_cont : Continuous ψ := (continuous_of_discreteTopology (f := eA)).comp hψ₀_cont
  have hfψ : f.comp ψ = φ := by
    ext x
    have hx := DFunLike.congr_fun hψ₀_eq (qK x)
    have := congrArg eB hx
    simpa [f₀, φ₀, ψ, qK] using this
  let Hsub : Subgroup P := MonoidHom.eqLocus (ψ.comp qK) qU
  have hH_cl : IsClosed (Hsub : Set P) :=
    isClosed_eq (hψ_cont.comp QuotientGroup.continuous_mk) QuotientGroup.continuous_mk
  refine ⟨⟨Hsub, hH_cl⟩, isComplement'_of_inf_mul ?_ ?_⟩
  · refine eq_bot_iff.mpr fun g ⟨hgK, hgH⟩ ↦ ?_
    have hqK1 : qK g = 1 := (QuotientGroup.eq_one_iff g).mpr hgK
    have hqU1 : qU g = 1 := by
      have hgH' : ψ (qK g) = qU g := hgH
      rw [← hgH', hqK1, map_one]
    exact hUK ▸ ⟨(QuotientGroup.eq_one_iff g).mp hqU1, hgK⟩
  · intro g
    obtain ⟨x₂, hx₂⟩ := QuotientGroup.mk'_surjective U.toSubgroup (ψ (qK g))
    have hqKU : qKU g = qKU x₂ := by
      have h1 : f (ψ (qK g)) = φ (qK g) := DFunLike.congr_fun hfψ (qK g)
      rw [← hx₂] at h1
      exact h1.symm
    have hdiff : g * x₂⁻¹ ∈ K ⊔ U.toSubgroup := mul_inv_mem_of_mk'_eq hqKU
    rcases Subgroup.mem_sup_of_normal_left.mp hdiff with ⟨k, hk, u, hu, hku⟩
    refine ⟨k, hk, k⁻¹ * g, ?_, mul_inv_cancel_left k g⟩
    change ψ (qK (k⁻¹ * g)) = qU (k⁻¹ * g)
    have hqKk : qK k⁻¹ = 1 := (QuotientGroup.eq_one_iff k⁻¹).mpr (K.inv_mem hk)
    have hqUu : qU u = 1 := (QuotientGroup.eq_one_iff u).mpr hu
    have hkg : k⁻¹ * g = u * x₂ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hku, inv_mul_cancel_right]
    rw [map_mul, hqKk, one_mul, hkg, map_mul, hqUu, one_mul, hx₂]

/-- **Kuhlmann, §13.7, Theorem 13.28 (Part 1: finite abelian `p`-subgroup case)**:
Let `G` be a profinite group, `p` a prime, and `N ◁ G` a finite abelian normal `p`-subgroup.
Suppose every profinite Sylow `p`-subgroup `S` of `G ⧸ N` is a projective (`p`-free) pro-`p`-group.
Then `N` admits an open (hence closed) complement in `G`. -/
theorem exists_open_complement_of_finite_abelian_proP_of_sylow_isProjectiveProP
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {p : ℕ} [Fact p.Prime]
    (N : Subgroup G) [hN : N.Normal] [Finite N] [IsMulCommutative N]
    (hNp : IsPGroup p N)
    (hfree : ∀ S : ClosedSubgroup (G ⧸ N), IsProfiniteSylow p S → IsProjectiveProP p S) :
    ∃ H : ClosedSubgroup G, Subgroup.IsComplement' N H.toSubgroup ∧ IsOpen (H : Set G) := by
  let Nc : ClosedSubgroup G := ⟨N, (Set.toFinite (N : Set G)).isClosed⟩
  have hN_proP : IsProPGroup p Nc := IsProPGroup.of_isPGroup hNp
  obtain ⟨P, hP_syl, hNP⟩ := exists_isProfiniteSylow_ge Nc hN_proP
  have hNP' : N ≤ P.toSubgroup := hNP
  have : T2Space (G ⧸ N) := t2Space_quotient_closed Nc
  have : TotallyDisconnectedSpace (G ⧸ N) := totallyDisconnectedSpace_quotient_closed Nc
  let qN := QuotientGroup.mk' N
  let P' : ClosedSubgroup (G ⧸ N) :=
    ⟨P.toSubgroup.map qN, (P.isClosed'.isCompact.image QuotientGroup.continuous_mk).isClosed⟩
  have hP'_syl : IsProfiniteSylow p P' :=
    hP_syl.map_of_surjective qN QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)
  have hP'_proj : IsProjectiveProP p P' := hfree P' hP'_syl
  let K : Subgroup P := N.subgroupOf P.toSubgroup
  have : K.Normal := hN.subgroupOf P.toSubgroup
  let fP : P →* P' := (qN.comp P.toSubgroup.subtype).codRestrict P'.toSubgroup
    fun x ↦ ⟨x.1, x.2, rfl⟩
  have hfP_cont : Continuous fP :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hfP_ker : fP.ker = K := by
    ext ⟨x, hx⟩
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    exact QuotientGroup.eq_one_iff x
  have hfP_surj : Function.Surjective fP := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
  let φ : P ⧸ K →* P' := QuotientGroup.lift K fP fun x hx ↦ hfP_ker.symm ▸ hx
  have hφ_cont : Continuous φ := continuous_coinduced_dom.mpr hfP_cont
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun y ↦ let ⟨x, hx⟩ := hfP_surj y; ⟨QuotientGroup.mk x, hx⟩⟩
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hfP_ker]
    exact hq
  have : IsTopologicalGroup P := inferInstanceAs (IsTopologicalGroup P.toSubgroup)
  have : CompactSpace P := isCompact_iff_compactSpace.mp P.isClosed'.isCompact
  let e : (P ⧸ K) ≃ₜ* P' := continuousMulEquiv_of_bijective φ hφ_cont hφ_bij
  have hPK_proj : IsProjectiveProP p (P ⧸ K) := hP'_proj.of_continuousMulEquiv e.symm
  let eK : K ≃* N :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun n ↦ ⟨⟨n.1, hNP' n.2⟩, n.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : Finite K := Finite.of_equiv N eK.symm.toEquiv
  have hKp : IsPGroup p K := hNp.of_equiv eK.symm
  obtain ⟨H₀, hH₀⟩ := exists_closedComplement_of_finite_normal_of_isProjectiveProP K hKp hPK_proj
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := N)).mp hNp
  refine exists_open_complement_of_profinite_finite_abelian_normal hNP' ?_ ⟨H₀, hH₀⟩
  intro U hU hUopen
  rw [hk]
  exact (hP_syl.2 U hUopen).pow_right k

end ProjectiveProP

end ValuativeRel
