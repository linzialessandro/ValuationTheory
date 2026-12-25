/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.Gaschutz
public import Mathlib.GroupTheory.Sylow

/-!
# Profinite Sylow `p`-subgroups

Formalizes profinite Sylow `p`-subgroups: definition via finite quotients, existence (including
containment of any closed pro-`p` subgroup in a Sylow `p`-subgroup via inverse limits of finite
sets), conjugacy, and preservation under continuous surjective homomorphisms.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7.
* [L. Ribes and P. Zalesskii, *Profinite Groups*][ribesZalesskii], §2.3.
-/

@[expose] public section

open scoped Pointwise

namespace ValuativeRel

section ProfiniteHelpers

/-- A quotient of a profinite group by a closed normal subgroup is `T2Space`. -/
theorem t2Space_quotient_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : ClosedSubgroup G) [N.toSubgroup.Normal] :
    T2Space (G ⧸ N.toSubgroup) :=
  have : T1Space (G ⧸ N.toSubgroup) :=
    (QuotientGroup.t1Space_iff (N := N.toSubgroup)).mpr N.isClosed'
  inferInstance

/-- A quotient of a profinite group by a closed normal subgroup is `TotallyDisconnectedSpace`. -/
theorem totallyDisconnectedSpace_quotient_closed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (K : ClosedSubgroup G) [K.toSubgroup.Normal] :
    TotallyDisconnectedSpace (G ⧸ K.toSubgroup) := by
  have : T1Space (G ⧸ K.toSubgroup) :=
    (QuotientGroup.t1Space_iff (N := K.toSubgroup)).mpr K.isClosed'
  rw [totallyDisconnectedSpace_iff_connectedComponent_subsingleton]
  refine fun a ↦ (Set.subsingleton_iff_singleton mem_connectedComponent).mpr <|
    Set.ext fun b ↦ ⟨fun hb ↦ by_contra fun hne ↦ ?_, fun hb ↦ hb ▸ mem_connectedComponent⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  have hxy : y⁻¹ * x ∉ K.toSubgroup := fun h ↦
    hne (Set.mem_singleton_iff.mpr (QuotientGroup.eq.mpr h))
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open K, Subgroup.mem_sInf] at hxy; push Not at hxy
  obtain ⟨O, ⟨hOopen, hKO⟩, hnotO⟩ := hxy; let q := QuotientGroup.mk' K.toSubgroup
  have hpre : q ⁻¹' (q '' (O : Set G)) = (O : Set G) := Set.ext fun g ↦ mem_map_mk'_of_le hKO g
  have hclopen : IsClopen (q y • (q '' (O : Set G))) :=
    ⟨(Homeomorph.mulLeft (q y)).isClosedMap _ (isClosed_coinduced.mpr <|
        show IsClosed (q ⁻¹' _) by rw [hpre]; exact (⟨O, hOopen⟩ : OpenSubgroup G).isClosed),
     (Homeomorph.mulLeft (q y)).isOpenMap _ (isOpen_coinduced.mpr <|
        show IsOpen (q ⁻¹' _) by rw [hpre]; exact hOopen)⟩
  have hx_not : q x ∉ q y • (q '' (O : Set G)) := by
    rintro ⟨_, ⟨o, ho, rfl⟩, hmul⟩
    have hmul' : q y * q o = q x := hmul
    have : q (y⁻¹ * x) = q o := by rw [map_mul, map_inv, ← hmul', inv_mul_cancel_left]
    have hmem : y⁻¹ * x ∈ q ⁻¹' (q '' (O : Set G)) := ⟨o, ho, this.symm⟩
    rw [hpre] at hmem; exact hnotO hmem
  exact hx_not ((connectedComponent_eq hb ▸ IsClopen.connectedComponent_subset hclopen
    ⟨1, ⟨1, O.one_mem, map_one q⟩, mul_one _⟩) mem_connectedComponent)

/-- A continuous bijective homomorphism from a compact topological group to a T2 topological group
is a `ContinuousMulEquiv`. -/
noncomputable def continuousMulEquiv_of_bijective {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hcont : Continuous f) (hbij : Function.Bijective f) : G ≃ₜ* H :=
  let e : G ≃* H := MulEquiv.ofBijective f hbij
  let he : G ≃ₜ H := hcont.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { toMulEquiv := e
    continuous_toFun := he.continuous_toFun
    continuous_invFun := he.continuous_invFun }

/-- A closed subgroup of a profinite group is a pro-`p`-group iff its image in every finite
quotient by an open normal subgroup is a `p`-group. -/
theorem isProPGroup_closedSubgroup_iff {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (P : ClosedSubgroup G) :
    IsProPGroup p P ↔
      ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
        IsPGroup p (P.toSubgroup.map (QuotientGroup.mk' U)) := by
  constructor
  · intro hP U hU hUopen
    let Usub : Subgroup P := U.subgroupOf P.toSubgroup
    have : Usub.Normal := hU.subgroupOf P.toSubgroup
    have hUsub_open : IsOpen (Usub : Set P) := hUopen.preimage continuous_subtype_val
    let f : P →* P.toSubgroup.map (QuotientGroup.mk' U) :=
      ((QuotientGroup.mk' U).comp P.toSubgroup.subtype).codRestrict _ fun x ↦ ⟨x.1, x.2, rfl⟩
    have hf_ker : f.ker = Usub := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change QuotientGroup.mk' U x = 1 ↔ x ∈ U
      exact QuotientGroup.eq_one_iff x
    have hf_surj : Function.Surjective f := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    let e : (P ⧸ Usub) ≃* P.toSubgroup.map (QuotientGroup.mk' U) :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    exact (hP Usub hUsub_open).of_equiv e
  · intro h V hV hVopen
    obtain ⟨W, hWopen, hWeq⟩ := isOpen_induced_iff.mp hVopen
    have h1W : (1 : G) ∈ W := by
      have : (1 : P) ∈ Subtype.val ⁻¹' W := by rw [hWeq]; exact V.one_mem
      exact this
    obtain ⟨U, hUW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
    let Usub : Subgroup P := U.toSubgroup.subgroupOf P.toSubgroup
    have : Usub.Normal := U.isNormal'.subgroupOf P.toSubgroup
    have hUsubV : Usub ≤ V := fun x hx ↦ by
      have : x ∈ Subtype.val ⁻¹' W := hUW hx
      rwa [hWeq] at this
    let f : P →* P.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) :=
      ((QuotientGroup.mk' U.toSubgroup).comp P.toSubgroup.subtype).codRestrict _
        fun x ↦ ⟨x.1, x.2, rfl⟩
    have hf_ker : f.ker = Usub := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change QuotientGroup.mk' U.toSubgroup x = 1 ↔ x ∈ U.toSubgroup
      exact QuotientGroup.eq_one_iff x
    have hf_surj : Function.Surjective f := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
    let e : (P ⧸ Usub) ≃* P.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) :=
      (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hPU : IsPGroup p (P ⧸ Usub) := (h U.toSubgroup U.isOpen').of_equiv e.symm
    let π : P ⧸ Usub →* P ⧸ V := QuotientGroup.map Usub V (MonoidHom.id P) hUsubV
    have hπ_surj : Function.Surjective π := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨QuotientGroup.mk x, rfl⟩
    exact hPU.of_surjective π hπ_surj

/-- A closed subgroup of a profinite pro-`p`-group is a pro-`p`-group. -/
theorem IsProPGroup.of_closedSubgroup {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (hG : IsProPGroup p G) (H : ClosedSubgroup G) : IsProPGroup p H :=
  (isProPGroup_closedSubgroup_iff H).mpr fun U _ hUopen ↦ (hG U hUopen).to_subgroup _

/-- An element of a profinite group belongs to a closed subgroup `H` iff its image in every finite
quotient `G ⧸ U` belongs to the image of `H`. -/
theorem mem_closedSubgroup_iff_forall_openNormal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (H : ClosedSubgroup G) (x : G) :
    x ∈ H ↔ ∀ U : OpenNormalSubgroup G,
      QuotientGroup.mk' U.toSubgroup x ∈ H.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) := by
  refine ⟨fun hx U ↦ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
  change x ∈ H.toSubgroup
  rw [ProfiniteGrp.closedSubgroup_eq_sInf_open H, Subgroup.mem_sInf]
  intro O ⟨hO, hHO⟩
  obtain ⟨U, hUO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO O.one_mem
  obtain ⟨h, hh, hqh⟩ := hx U
  simpa using O.mul_mem (hUO (mul_inv_mem_of_mk'_eq hqh.symm)) (hHO hh)

/-- Two closed subgroups of a profinite group are equal iff they have the same image in every
quotient by an open normal subgroup. -/
theorem closedSubgroup_eq_of_map_mk'_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {H₁ H₂ : ClosedSubgroup G}
    (h : ∀ U : OpenNormalSubgroup G,
      H₁.toSubgroup.map (QuotientGroup.mk' U.toSubgroup) =
        H₂.toSubgroup.map (QuotientGroup.mk' U.toSubgroup)) :
    H₁ = H₂ := by
  apply ClosedSubgroup.toSubgroup_injective
  ext x
  change x ∈ H₁ ↔ x ∈ H₂
  rw [mem_closedSubgroup_iff_forall_openNormal H₁, mem_closedSubgroup_iff_forall_openNormal H₂]
  simp_rw [h]

end ProfiniteHelpers

section FiniteSylow

/-- In a finite group, a `p`-subgroup whose index is coprime to `p` is a Sylow `p`-subgroup. -/
theorem exists_sylow_eq_of_isPGroup_of_coprime_index {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hP : IsPGroup p H) (hcop : Nat.Coprime H.index p) :
    ∃ S : Sylow p G, S.toSubgroup = H := by
  obtain ⟨S, hHS⟩ := hP.exists_le_sylow
  refine ⟨S, le_antisymm ?_ hHS⟩
  have hrel : H.relIndex S.toSubgroup ∣ H.index := by
    rw [← Subgroup.relIndex_mul_index hHS]
    exact dvd_mul_right _ _
  have hcop_rel : Nat.Coprime (H.relIndex S.toSubgroup) p := hcop.coprime_dvd_left hrel
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := S.toSubgroup)).mp S.isPGroup
  have hrel_dvd_card : H.relIndex S.toSubgroup ∣ Nat.card S.toSubgroup := by
    rw [Subgroup.relIndex, ← Subgroup.card_mul_index (H.subgroupOf S.toSubgroup)]
    exact dvd_mul_left _ _
  rw [hk] at hrel_dvd_card
  have hrel_eq_one : H.relIndex S.toSubgroup = 1 :=
    Nat.eq_one_of_dvd_one
      ((hcop_rel.pow_right k).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hrel_dvd_card)
  exact (Subgroup.relIndex_eq_one.mp hrel_eq_one)

/-- The image of a Sylow `p`-subgroup under a surjective homomorphism between finite groups is a
`p`-group with index coprime to `p`. -/
theorem isPGroup_and_coprime_index_map_sylow {p : ℕ} [hp : Fact p.Prime]
    {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hf : Function.Surjective f) (S : Sylow p A) :
    IsPGroup p (S.toSubgroup.map f) ∧ Nat.Coprime (S.toSubgroup.map f).index p := by
  refine ⟨S.isPGroup.map f, ?_⟩
  have hle : S.toSubgroup ≤ (S.toSubgroup.map f).comap f := Subgroup.le_comap_map f S.toSubgroup
  have hdvd : (S.toSubgroup.map f).index ∣ S.toSubgroup.index := by
    rw [← Subgroup.index_comap_of_surjective (S.toSubgroup.map f) hf]
    exact Subgroup.index_dvd_of_le hle
  have hcopS : Nat.Coprime S.toSubgroup.index p :=
    (hp.out.coprime_iff_not_dvd.mpr S.not_dvd_index).symm
  exact hcopS.coprime_dvd_left hdvd

/-- The image of a Sylow `p`-subgroup under a surjective homomorphism between finite groups is
again a Sylow `p`-subgroup. -/
theorem exists_sylow_eq_map_of_surjective {p : ℕ} [Fact p.Prime]
    {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hf : Function.Surjective f) (S : Sylow p A) :
    ∃ S' : Sylow p B, S'.toSubgroup = S.toSubgroup.map f :=
  let ⟨h1, h2⟩ := isPGroup_and_coprime_index_map_sylow f hf S
  exists_sylow_eq_of_isPGroup_of_coprime_index h1 h2

end FiniteSylow

section ProfiniteSylow

/-- A closed subgroup `P` of a topological group `G` is a profinite Sylow `p`-subgroup if `P` is a
pro-`p`-group and its image in every quotient by an open normal subgroup has index coprime to `p`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7;
[L. Ribes and P. Zalesskii, *Profinite Groups*][ribesZalesskii], §2.3). -/
def IsProfiniteSylow (p : ℕ) {G : Type*} [Group G] [TopologicalSpace G]
    (P : ClosedSubgroup G) : Prop :=
  IsProPGroup p P ∧
    ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
      Nat.Coprime (P.toSubgroup.map (QuotientGroup.mk' U)).index p

/-- A closed subgroup `P` of a profinite group `G` is a profinite Sylow `p`-subgroup iff its image
in every finite quotient `G ⧸ U` by an open normal subgroup `U` is a `p`-group of index coprime to
`p` (i.e. a Sylow `p`-subgroup of `G ⧸ U`). -/
theorem isProfiniteSylow_iff_forall_openNormal {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {P : ClosedSubgroup G} :
    IsProfiniteSylow p P ↔
      ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
        IsPGroup p (P.toSubgroup.map (QuotientGroup.mk' U)) ∧
          Nat.Coprime (P.toSubgroup.map (QuotientGroup.mk' U)).index p := by
  rw [IsProfiniteSylow, isProPGroup_closedSubgroup_iff]
  exact ⟨fun ⟨h1, h2⟩ U hU hUopen ↦ ⟨h1 U hUopen, h2 U hUopen⟩,
    fun h ↦ ⟨fun U hU hUopen ↦ (h U hUopen).1, fun U hU hUopen ↦ (h U hUopen).2⟩⟩

/-- **Existence of profinite Sylow `p`-subgroups containing a given closed pro-`p` subgroup**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7;
[L. Ribes and P. Zalesskii, *Profinite Groups*][ribesZalesskii], Theorem 2.3.5):
Every closed pro-`p` subgroup `Q` of a profinite group `G` is contained in a profinite Sylow
`p`-subgroup `P` of `G`. -/
theorem exists_isProfiniteSylow_ge.{u} {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (Q : ClosedSubgroup G) (hQ : IsProPGroup p Q) :
    ∃ P : ClosedSubgroup G, IsProfiniteSylow p P ∧ Q ≤ P := by
  classical
  let qU : ∀ U : OpenNormalSubgroup G, G →* G ⧸ U.toSubgroup :=
    fun U ↦ QuotientGroup.mk' U.toSubgroup
  let π : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → (G ⧸ V.toSubgroup) →* (G ⧸ U.toSubgroup) :=
    fun {V U} hVU ↦ QuotientGroup.map V.toSubgroup U.toSubgroup (MonoidHom.id G) hVU
  have hπ_surj : ∀ {V U : OpenNormalSubgroup G} (hVU : V ≤ U), Function.Surjective (π hVU) :=
    fun {V U} hVU y ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup y
      exact ⟨qU V g, rfl⟩
  let S : OpenNormalSubgroup G → Type u := fun U ↦
    {P' : Sylow p (G ⧸ U.toSubgroup) // Q.toSubgroup.map (qU U) ≤ P'.toSubgroup}
  have hS_ne : ∀ U, Nonempty (S U) := fun U ↦ by
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    have hQp : IsPGroup p (Q.toSubgroup.map (qU U)) :=
      (isProPGroup_closedSubgroup_iff Q).mp hQ U.toSubgroup U.isOpen'
    obtain ⟨P', hQP'⟩ := hQp.exists_le_sylow
    exact ⟨⟨P', hQP'⟩⟩
  have hS_fin : ∀ U, Finite (S U) := fun U ↦ by
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    exact Finite.of_injective (fun x : S U ↦ (x.1.toSubgroup : Set (G ⧸ U.toSubgroup)))
      fun _ _ h ↦ Subtype.ext (Sylow.ext (SetLike.coe_injective h))
  let mapS : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V → S U := fun {V U} hVU ⟨P', hQP'⟩ ↦ by
    have : Finite (G ⧸ V.toSubgroup) := finite_quotient_open V.isOpen'
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    have hex := exists_sylow_eq_map_of_surjective (π hVU) (hπ_surj hVU) P'
    refine ⟨hex.choose, ?_⟩
    rw [hex.choose_spec]
    have hmap : Q.toSubgroup.map (qU U) = (Q.toSubgroup.map (qU V)).map (π hVU) := by
      rw [Subgroup.map_map]; rfl
    rw [hmap]
    exact Subgroup.map_mono hQP'
  have hmapS_sub : ∀ {V U : OpenNormalSubgroup G} (hVU : V ≤ U) (x : S V),
      (mapS hVU x).1.toSubgroup = x.1.toSubgroup.map (π hVU) := fun hVU ⟨P', hQP'⟩ ↦ by
    dsimp only [mapS]
    exact (exists_sylow_eq_map_of_surjective (π hVU) (hπ_surj hVU) P').choose_spec
  have hmapS_id : ∀ U (x : S U), mapS le_rfl x = x := fun U x ↦ by
    apply Subtype.ext; apply Sylow.ext; rw [hmapS_sub]
    ext y; simp only [Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z; exact hzy ▸ hz,
      fun hy ↦ ⟨y, hy, by obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y; rfl⟩⟩
  have hmapS_comp : ∀ {W U V} (hWU : W ≤ U) (hUV : U ≤ V) (x : S W),
      mapS hUV (mapS hWU x) = mapS (hWU.trans hUV) x := fun hWU hUV x ↦ by
    apply Subtype.ext; apply Sylow.ext
    rw [hmapS_sub hUV (mapS hWU x), hmapS_sub hWU x, hmapS_sub (hWU.trans hUV) x, Subgroup.map_map]
    congr 1; ext y; rfl
  let : ∀ U, TopologicalSpace (S U) := fun _ ↦ ⊥
  have : ∀ U, DiscreteTopology (S U) := fun _ ↦ ⟨rfl⟩
  have : ∀ U, CompactSpace (S U) := fun U ↦ have := hS_fin U; inferInstance
  let K : OpenNormalSubgroup G → Set (∀ U, S U) := fun U ↦
    {f | ∀ V (hUV : U ≤ V), mapS hUV (f U) = f V}
  have hK_cl : ∀ U, IsClosed (K U) := fun U ↦ by
    rw [show K U = ⋂ V, ⋂ (hUV : U ≤ V), {f : ∀ W, S W | mapS hUV (f U) = f V} by ext; simp [K]]
    exact isClosed_iInter fun V ↦ isClosed_iInter fun hUV ↦
      isClosed_eq ((continuous_of_discreteTopology (f := mapS hUV)).comp (continuous_apply U))
        (continuous_apply V)
  have hK_ne : ∀ U, (K U).Nonempty := fun U ↦ let ⟨xU⟩ := hS_ne U
    ⟨fun V ↦ if h : U ≤ V then mapS h xU else Classical.choice (hS_ne V),
      fun V hUV ↦ by simp only [dite_eq_left, le_rfl, hUV, hmapS_id]⟩
  have hK_mono : ∀ {W U}, W ≤ U → K W ⊆ K U := fun hWU _ hf V hV ↦ by
    rw [← hf _ hWU, ← hf V (hWU.trans hV), hmapS_comp hWU hV]
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun U₁ U₂ ↦ ⟨U₁ ⊓ U₂, hK_mono inf_le_left, hK_mono inf_le_right⟩)
    hK_ne (fun U ↦ (hK_cl U).isCompact) hK_cl
  rw [Set.mem_iInter] at hf
  let Psub : Subgroup G := ⨅ U : OpenNormalSubgroup G, (f U).1.toSubgroup.comap (qU U)
  have hP_cl : IsClosed (Psub : Set G) := by
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun U ↦
      (⟨(f U).1.toSubgroup.comap (qU U), isOpen_comap_mk' U.isOpen' _⟩ : OpenSubgroup G).isClosed
  let P : ClosedSubgroup G := ⟨Psub, hP_cl⟩
  have hQP : Q ≤ P := fun g hg ↦ Subgroup.mem_iInf.mpr fun U ↦ (f U).2 ⟨g, hg, rfl⟩
  have hPmap : ∀ U : OpenNormalSubgroup G,
      P.toSubgroup.map (qU U) = (f U).1.toSubgroup := fun U ↦ by
    apply le_antisymm
    · rintro _ ⟨g, hg, rfl⟩; exact Subgroup.mem_iInf.mp hg U
    · intro y hy
      let A : OpenNormalSubgroup G → Set G := fun W ↦
        {g : G | qU W g ∈ (f W).1.toSubgroup ∧ qU U g = y}
      have hA_cl : ∀ W, IsClosed (A W) := fun W ↦ by
        have h1 : IsClosed ((f W).1.toSubgroup.comap (qU W) : Set G) :=
          (⟨_, isOpen_comap_mk' W.isOpen' _⟩ : OpenSubgroup G).isClosed
        have h2 : IsClosed ((qU U) ⁻¹' {y}) := by
          have : T1Space (G ⧸ U.toSubgroup) :=
            (QuotientGroup.t1Space_iff (N := U.toSubgroup)).mpr U.isClosed
          exact isClosed_singleton.preimage QuotientGroup.continuous_mk
        exact h1.inter h2
      have hA_ne : ∀ W, (A W).Nonempty := fun W ↦ by
        let V := W ⊓ U
        have hVU : (f V).1.toSubgroup.map (π inf_le_right) = (f U).1.toSubgroup := by
          rw [← hmapS_sub inf_le_right, hf V U inf_le_right]
        rw [← hVU] at hy
        obtain ⟨z, hz, hzy⟩ := hy
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup z
        have hVW : (f V).1.toSubgroup.map (π inf_le_left) = (f W).1.toSubgroup := by
          rw [← hmapS_sub inf_le_left, hf V W inf_le_left]
        exact ⟨g, hVW ▸ ⟨qU V g, hz, rfl⟩, hzy⟩
      have hA_mono : ∀ {W₁ W₂}, W₁ ≤ W₂ → A W₁ ⊆ A W₂ := fun hW g ⟨hg1, hg2⟩ ↦ by
        have hmap : (f _).1.toSubgroup.map (π hW) = (f _).1.toSubgroup := by
          rw [← hmapS_sub hW, hf _ _ hW]
        exact ⟨hmap ▸ ⟨qU _ g, hg1, rfl⟩, hg2⟩
      obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
        (fun W₁ W₂ ↦ ⟨W₁ ⊓ W₂, hA_mono inf_le_left, hA_mono inf_le_right⟩)
        hA_ne (fun W ↦ (hA_cl W).isCompact) hA_cl
      rw [Set.mem_iInter] at hg
      exact ⟨g, Subgroup.mem_iInf.mpr fun W ↦ (hg W).1, (hg U).2⟩
  refine ⟨P, isProfiniteSylow_iff_forall_openNormal.mpr fun U hU hUopen ↦ ?_, hQP⟩
  let Uo : OpenNormalSubgroup G := ⟨⟨U, hUopen⟩, hU⟩
  have : Finite (G ⧸ Uo.toSubgroup) := finite_quotient_open Uo.isOpen'
  rw [show P.toSubgroup.map (QuotientGroup.mk' U) = (f Uo).1.toSubgroup from hPmap Uo]
  exact ⟨(f Uo).1.isPGroup,
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (f Uo).1.not_dvd_index).symm⟩

/-- **Existence of profinite Sylow `p`-subgroups**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7):
Every profinite group `G` has a profinite Sylow `p`-subgroup. -/
theorem exists_isProfiniteSylow {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G] :
    ∃ P : ClosedSubgroup G, IsProfiniteSylow p P := by
  let botC : ClosedSubgroup G := ⟨⊥, isClosed_singleton⟩
  have hbot : IsProPGroup p botC := fun N _ _ q ↦
    ⟨0, by
      obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      have hx1 : (⟨x, hx⟩ : botC) = 1 := Subtype.ext (Subgroup.mem_bot.mp hx)
      rw [hx1]; simp⟩
  obtain ⟨P, hP, _⟩ := exists_isProfiniteSylow_ge botC hbot
  exact ⟨P, hP⟩

/-- **Conjugacy of profinite Sylow `p`-subgroups**
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7;
[L. Ribes and P. Zalesskii, *Profinite Groups*][ribesZalesskii], Theorem 2.3.5):
Any two profinite Sylow `p`-subgroups of a profinite group `G` are conjugate in `G`. -/
theorem exists_conj_eq_of_isProfiniteSylow {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {P₁ P₂ : ClosedSubgroup G} (hP₁ : IsProfiniteSylow p P₁) (hP₂ : IsProfiniteSylow p P₂) :
    ∃ g : G, P₁.toSubgroup.map (MulAut.conj g) = P₂.toSubgroup := by
  let qU : ∀ U : OpenNormalSubgroup G, G →* G ⧸ U.toSubgroup :=
    fun U ↦ QuotientGroup.mk' U.toSubgroup
  let C : OpenNormalSubgroup G → Set G := fun U ↦
    {g : G | (P₁.toSubgroup.map (qU U)).map (MulAut.conj (qU U g)) = P₂.toSubgroup.map (qU U)}
  have hC_ne : ∀ U, (C U).Nonempty := fun U ↦ by
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    obtain ⟨h1p, h1c⟩ := isProfiniteSylow_iff_forall_openNormal.mp hP₁ U.toSubgroup U.isOpen'
    obtain ⟨h2p, h2c⟩ := isProfiniteSylow_iff_forall_openNormal.mp hP₂ U.toSubgroup U.isOpen'
    obtain ⟨S₁, hS₁⟩ := exists_sylow_eq_of_isPGroup_of_coprime_index h1p h1c
    obtain ⟨S₂, hS₂⟩ := exists_sylow_eq_of_isPGroup_of_coprime_index h2p h2c
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq (G ⧸ U.toSubgroup) S₁ S₂
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
    refine ⟨g, ?_⟩
    change (P₁.toSubgroup.map (qU U)).map (MulAut.conj (qU U g)) = P₂.toSubgroup.map (qU U)
    rw [← hS₁, ← hS₂, ← hx]
    ext y
    simp only [Subgroup.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ ⟨z, hz, rfl⟩,
      fun ⟨z, hz, hzy⟩ ↦ ⟨z, hz, hzy⟩⟩
  have hC_cl : ∀ U, IsClosed (C U) := fun U ↦ by
    have : DiscreteTopology (G ⧸ U.toSubgroup) :=
      (QuotientGroup.discreteTopology_iff (N := U.toSubgroup)).mpr U.isOpen'
    let D : Set (G ⧸ U.toSubgroup) :=
      {x | (P₁.toSubgroup.map (qU U)).map (MulAut.conj x) = P₂.toSubgroup.map (qU U)}
    exact (isClosed_discrete D).preimage QuotientGroup.continuous_mk
  have hC_mono : ∀ {W U : OpenNormalSubgroup G}, W ≤ U → C W ⊆ C U := fun {W U} hWU g hg ↦ by
    let π := QuotientGroup.map W.toSubgroup U.toSubgroup (MonoidHom.id G) hWU
    have h := congrArg (Subgroup.map π) hg
    have h1 : ∀ P : ClosedSubgroup G, (P.toSubgroup.map (qU W)).map π = P.toSubgroup.map (qU U) :=
      fun P ↦ by rw [Subgroup.map_map]; rfl
    rw [h1 P₂] at h
    change (P₁.toSubgroup.map (qU U)).map (MulAut.conj (qU U g)) = P₂.toSubgroup.map (qU U)
    rw [← h, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
    congr 1
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun U₁ U₂ ↦ ⟨U₁ ⊓ U₂, hC_mono inf_le_left, hC_mono inf_le_right⟩)
    hC_ne (fun U ↦ (hC_cl U).isCompact) hC_cl
  rw [Set.mem_iInter] at hg
  have hconj_cont : Continuous (MulAut.conj g).toMonoidHom :=
    (continuous_const_mul g).mul continuous_const
  let P₁g : ClosedSubgroup G :=
    ⟨P₁.toSubgroup.map (MulAut.conj g).toMonoidHom,
      (P₁.isClosed'.isCompact.image hconj_cont).isClosed⟩
  refine ⟨g, congrArg ClosedSubgroup.toSubgroup
    (closedSubgroup_eq_of_map_mk'_eq (H₁ := P₁g) (H₂ := P₂) fun U ↦ ?_)⟩
  change (P₁.toSubgroup.map (MulAut.conj g).toMonoidHom).map (qU U) = P₂.toSubgroup.map (qU U)
  rw [← hg U, Subgroup.map_map, Subgroup.map_map]
  congr 1

/-- The image of a profinite Sylow `p`-subgroup under a continuous surjective homomorphism between
profinite groups is a profinite Sylow `p`-subgroup
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7;
[L. Ribes and P. Zalesskii, *Profinite Groups*][ribesZalesskii], Proposition 2.3.7). -/
theorem IsProfiniteSylow.map_of_surjective {p : ℕ} [Fact p.Prime]
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H]
    {P : ClosedSubgroup G} (hP : IsProfiniteSylow p P)
    (f : G →* H) (hcont : Continuous f) (hsurj : Function.Surjective f) :
    IsProfiniteSylow p
      (⟨P.toSubgroup.map f, (P.isClosed'.isCompact.image hcont).isClosed⟩ : ClosedSubgroup H) := by
  rw [isProfiniteSylow_iff_forall_openNormal]
  intro V hV hVopen
  let U : Subgroup G := V.comap f
  have : U.Normal := hV.comap f
  have hUopen : IsOpen (U : Set G) := hVopen.preimage hcont
  have : Finite (G ⧸ U) := finite_quotient_open hUopen
  have : Finite (H ⧸ V) := finite_quotient_open hVopen
  obtain ⟨hPp, hPc⟩ := isProfiniteSylow_iff_forall_openNormal.mp hP U hUopen
  obtain ⟨S, hS⟩ := exists_sylow_eq_of_isPGroup_of_coprime_index hPp hPc
  let fbar : G ⧸ U →* H ⧸ V :=
    QuotientGroup.lift U ((QuotientGroup.mk' V).comp f) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  have hfbar_surj : Function.Surjective fbar := fun y ↦ by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective V y
    obtain ⟨g, rfl⟩ := hsurj h
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hmap : (P.toSubgroup.map f).map (QuotientGroup.mk' V) = S.toSubgroup.map fbar := by
    rw [hS, Subgroup.map_map, Subgroup.map_map]; rfl
  rw [hmap]
  exact isPGroup_and_coprime_index_map_sylow fbar hfbar_surj S

/-- Profinite Sylow `p`-subgroups are preserved under `ContinuousMulEquiv`. -/
theorem IsProfiniteSylow.of_continuousMulEquiv {p : ℕ} [Fact p.Prime]
    {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] [T2Space H]
    {P : ClosedSubgroup G} (hP : IsProfiniteSylow p P) (e : G ≃ₜ* H) :
    IsProfiniteSylow p
      (⟨P.toSubgroup.map e.toMonoidHom,
        (P.isClosed'.isCompact.image e.continuous).isClosed⟩ : ClosedSubgroup H) :=
  hP.map_of_surjective e.toMonoidHom e.continuous e.surjective

end ProfiniteSylow

end ValuativeRel
