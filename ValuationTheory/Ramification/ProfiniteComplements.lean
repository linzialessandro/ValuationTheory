/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.FiniteSchurZassenhaus

/-!
# Profinite Schur–Zassenhaus Theorem (Kuhlmann, §13.7, Theorem 13.26)

Formalizes the profinite Schur–Zassenhaus theorem (Kuhlmann, §13.7, Theorem 13.26, Parts II and
III): existence and conjugacy of closed complements for a finite solvable normal subgroup, and for
a closed pro-`p` normal subgroup with pro-`p'` quotient in a profinite group.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, Theorem 13.26 (pp. 335–336).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative commutatorElement

namespace ValuativeRel

section ProfiniteSchurZassenhaus

/-- **Kuhlmann, §13.7, Theorem 13.26 (Part II: profinite `G`, finite solvable `N`)**:
Let `G` be a profinite group and `N ◁ G` a finite solvable normal subgroup whose order is coprime
to the index of `N · U` in `G` for every open normal subgroup `U ◁_o G`. Then `N` admits an open
(hence closed) complement in `G`, and any two closed complements of `N` in `G` are conjugate by an
element of `N`. -/
theorem exists_and_conj_complement_of_profinite_finite_solvable.{u}
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {N : Subgroup G} [hN : N.Normal] [Finite N] [Group.IsSolvable N]
    (hcop : ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
      Nat.Coprime (Nat.card N) (N.map (QuotientGroup.mk' U)).index) :
    (∃ H : ClosedSubgroup G, Subgroup.IsComplement' N H.toSubgroup ∧ IsOpen (H : Set G)) ∧
      ∀ H₁ H₂ : ClosedSubgroup G,
        Subgroup.IsComplement' N H₁.toSubgroup → Subgroup.IsComplement' N H₂.toSubgroup →
        ∃ n ∈ N, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ := by
  constructor
  · have h1V : (1 : G) ∈ ((N : Set G) \ {1})ᶜ := fun h ↦ h.2 rfl
    obtain ⟨U, hUV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      ((Set.toFinite (N : Set G)).subset Set.sdiff_subset).isClosed.isOpen_compl h1V
    have hUN : U.toSubgroup ⊓ N = ⊥ := eq_bot_iff.mpr fun g ⟨hgU, hgN⟩ ↦
      by_contra fun hne ↦ hUV hgU ⟨hgN, hne⟩
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    let q := QuotientGroup.mk' U.toSubgroup
    have : (N.map q).Normal := hN.map q (QuotientGroup.mk'_surjective _)
    have hcop' : Nat.Coprime (Nat.card (N.map q)) (N.map q).index := by
      rw [← Nat.card_congr (mulEquivMapOfInfBot hUN).toEquiv]; exact hcop U.toSubgroup U.isOpen'
    obtain ⟨H', hH'⟩ := Subgroup.exists_right_complement'_of_coprime hcop'
    have hH_open := isOpen_comap_mk' U.isOpen' H'
    exact ⟨⟨H'.comap q, (⟨H'.comap q, hH_open⟩ : OpenSubgroup G).isClosed⟩,
      isComplement'_comap_quotient hUN hH', hH_open⟩
  · intro H₁ H₂ hH₁ hH₂
    obtain ⟨U, hUV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      ((isOpen_of_isComplement'_finite H₁ hH₁).inter (isOpen_of_isComplement'_finite H₂ hH₂))
      ⟨H₁.one_mem, H₂.one_mem⟩
    have hUH₁ : U.toSubgroup ≤ H₁.toSubgroup := fun _ hu ↦ (hUV hu).1
    have hUH₂ : U.toSubgroup ≤ H₂.toSubgroup := fun _ hu ↦ (hUV hu).2
    have hUN : U.toSubgroup ⊓ N = ⊥ := eq_bot_iff.mpr fun _ ⟨hgU, hgN⟩ ↦
      Subgroup.mem_bot.mpr (eq_one_of_isComplement' hH₁ hgN (hUH₁ hgU))
    have : Finite (G ⧸ U.toSubgroup) := finite_quotient_open U.isOpen'
    let q := QuotientGroup.mk' U.toSubgroup
    have : (N.map q).Normal := hN.map q (QuotientGroup.mk'_surjective _)
    let eN := mulEquivMapOfInfBot hUN
    have : Group.IsSolvable (N.map q) := Group.isSolvable_of_surjective eN.surjective
    have hcop' : Nat.Coprime (Nat.card (N.map q)) (N.map q).index := by
      rw [← Nat.card_congr eN.toEquiv]; exact hcop U.toSubgroup U.isOpen'
    have hcomp : ∀ {H : Subgroup G}, U.toSubgroup ≤ H → Subgroup.IsComplement' N H →
        Subgroup.IsComplement' (N.map q) (H.map q) := fun hUH hH ↦
      isComplement'_of_inf_mul (eq_bot_iff.mpr fun _ ⟨⟨n, hn, hqn⟩, hH'⟩ ↦ by
        subst hqn
        rw [eq_one_of_isComplement' hH hn ((mem_map_mk'_of_le hUH n).mp hH'), map_one]; rfl)
        fun x ↦ by
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
          obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hnh⟩ := hH.2 g
          exact ⟨q n, ⟨n, hn, rfl⟩, q h, ⟨h, hh, rfl⟩, by rw [← map_mul]; exact congrArg q hnh⟩
    obtain ⟨_, ⟨n, hn, rfl⟩, hconj⟩ := exists_conj_complement_of_finite_solvable hcop'
      (hcomp hUH₁ hH₁) (hcomp hUH₂ hH₂)
    refine ⟨n, hn, fun g ↦ ?_⟩
    change g ∈ H₂.toSubgroup ↔ n⁻¹ * g * n ∈ H₁.toSubgroup
    rw [← mem_map_mk'_of_le hUH₂ g, hconj (q g), ← map_inv, ← map_mul, ← map_mul,
      mem_map_mk'_of_le hUH₁]

private theorem totallyDisconnectedSpace_quotient_closed {G : Type*} [Group G] [TopologicalSpace G]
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

/-- **Kuhlmann, §13.7, Theorem 13.26 (Part III: profinite `G`, pro-`p` `N`, pro-`p'` `G ⧸ N`)**:
Let `G` be a profinite group, `p` a prime, and `N ◁ G` a closed normal subgroup which is a
pro-`p`-group such that `G ⧸ N` is a pro-`p'`-group. Then:
1. `N` admits a closed complement `H` in `G` (`Subgroup.IsComplement' N.toSubgroup H.toSubgroup`).
2. Any two closed complements `H₁, H₂` of `N` in `G` are conjugate by an element of `N`. -/
theorem exists_and_conj_closedComplement_of_isProPGroup_isProPPrimeQuotient.{u}
    {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {N : ClosedSubgroup G} [hN_norm : N.toSubgroup.Normal]
    (hN : IsProPGroup p N) (hQ : IsProPPrimeGroup p (G ⧸ N.toSubgroup)) :
    (∃ H : ClosedSubgroup G, Subgroup.IsComplement' N.toSubgroup H.toSubgroup) ∧
      ∀ H₁ H₂ : ClosedSubgroup G,
        Subgroup.IsComplement' N.toSubgroup H₁.toSubgroup →
        Subgroup.IsComplement' N.toSubgroup H₂.toSubgroup →
        ∃ n ∈ N.toSubgroup, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ := by
  classical
  let NU : OpenNormalSubgroup G → ClosedSubgroup G := fun U ↦
    ⟨N.toSubgroup ⊓ U.toSubgroup, N.isClosed'.inter U.isClosed⟩
  have hNU_norm : ∀ U, (NU U).toSubgroup.Normal := fun _ ↦ Subgroup.normal_inf_normal _ _
  let qU : ∀ U, G →* G ⧸ (NU U).toSubgroup := fun U ↦ QuotientGroup.mk' (NU U).toSubgroup
  let Nq : ∀ U, Subgroup (G ⧸ (NU U).toSubgroup) := fun U ↦ N.toSubgroup.map (qU U)
  have hNq_norm : ∀ U, (Nq U).Normal := fun U ↦ hN_norm.map (qU U) (QuotientGroup.mk'_surjective _)
  have hstep : ∀ U : OpenNormalSubgroup G,
      (∃ H : ClosedSubgroup (G ⧸ (NU U).toSubgroup),
        Subgroup.IsComplement' (Nq U) H.toSubgroup ∧ IsOpen (H : Set (G ⧸ (NU U).toSubgroup))) ∧
      (∀ H₁ H₂ : ClosedSubgroup (G ⧸ (NU U).toSubgroup),
        Subgroup.IsComplement' (Nq U) H₁.toSubgroup →
        Subgroup.IsComplement' (Nq U) H₂.toSubgroup →
        ∃ n ∈ Nq U, ∀ x, x ∈ H₂ ↔ n⁻¹ * x * n ∈ H₁) ∧
      Finite (Nq U) := fun U ↦ by
    have := hNU_norm U; have := hNq_norm U
    have : T1Space (G ⧸ (NU U).toSubgroup) :=
      (QuotientGroup.t1Space_iff (N := (NU U).toSubgroup)).mpr (NU U).isClosed'
    have : TotallyDisconnectedSpace (G ⧸ (NU U).toSubgroup) :=
      totallyDisconnectedSpace_quotient_closed (NU U)
    let UsubN : Subgroup N := U.toSubgroup.subgroupOf N.toSubgroup
    have : UsubN.Normal := U.isNormal'.subgroupOf N.toSubgroup
    have hUsubN_open : IsOpen (UsubN : Set N) := U.isOpen'.preimage continuous_subtype_val
    have : IsTopologicalGroup N := inferInstanceAs (IsTopologicalGroup N.toSubgroup)
    have : Finite (N ⧸ UsubN) := finite_quotient_open hUsubN_open
    let fN : N →* Nq U :=
      ((qU U).comp N.toSubgroup.subtype).codRestrict (Nq U) fun n ↦ ⟨n.1, n.2, rfl⟩
    have hfN_ker : fN.ker = UsubN := by
      ext ⟨n, hn⟩; rw [MonoidHom.mem_ker, Subtype.ext_iff]
      change QuotientGroup.mk n = (1 : G ⧸ (NU U).toSubgroup) ↔ n ∈ U.toSubgroup
      rw [QuotientGroup.eq_one_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn, h⟩⟩
    let eNq : (N ⧸ UsubN) ≃* Nq U := (QuotientGroup.quotientMulEquivOfEq hfN_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fN fun ⟨_, n, hn, rfl⟩ ↦ ⟨⟨n, hn⟩, rfl⟩)
    have : Finite (Nq U) := Finite.of_equiv _ eNq.toEquiv
    have hNq_p : IsPGroup p (Nq U) := (hN UsubN hUsubN_open).of_equiv eNq
    have : Group.IsNilpotent (Nq U) := hNq_p.isNilpotent
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := Nq U)).mp hNq_p
    have hcop : ∀ (V : Subgroup (G ⧸ (NU U).toSubgroup)) [V.Normal],
        IsOpen (V : Set (G ⧸ (NU U).toSubgroup)) →
        Nat.Coprime (Nat.card (Nq U)) ((Nq U).map (QuotientGroup.mk' V)).index :=
      fun V hV hVopen ↦ by
        let W : Subgroup G := (Nq U ⊔ V).comap (qU U)
        have hNW : N.toSubgroup ≤ W := fun n hn ↦ Subgroup.mem_sup_left ⟨n, hn, rfl⟩
        have : W.Normal := (Subgroup.sup_normal (Nq U) V).comap (qU U)
        have hW_open : IsOpen (W : Set G) :=
          (Subgroup.isOpen_mono le_sup_right hVopen).preimage QuotientGroup.continuous_mk
        let W' := W.map (QuotientGroup.mk' N.toSubgroup)
        have : W'.Normal := ‹W.Normal›.map _ (QuotientGroup.mk'_surjective _)
        have hW'_open : IsOpen (W' : Set (G ⧸ N.toSubgroup)) := isOpen_coinduced.mpr <|
          show IsOpen ((QuotientGroup.mk' N.toSubgroup) ⁻¹' (W' : Set _)) by
            rwa [show (QuotientGroup.mk' N.toSubgroup) ⁻¹' (W' : Set _) = (W : Set G) from
              Set.ext fun g ↦ mem_map_mk'_of_le hNW g]
        have : ((Nq U).map (QuotientGroup.mk' V)).Normal :=
          (hNq_norm U).map _ (QuotientGroup.mk'_surjective V)
        let ψ := (QuotientGroup.mk' ((Nq U).map (QuotientGroup.mk' V))).comp
          ((QuotientGroup.mk' V).comp (qU U))
        have hψ_ker : ψ.ker = W := by
          ext g
          have heq1 : QuotientGroup.mk' ((Nq U).map (QuotientGroup.mk' V))
              (QuotientGroup.mk' V (qU U g)) = 1 ↔
              QuotientGroup.mk' V (qU U g) ∈ (Nq U).map (QuotientGroup.mk' V) :=
            QuotientGroup.eq_one_iff _
          change QuotientGroup.mk' _ (QuotientGroup.mk' V (qU U g)) = 1 ↔ qU U g ∈ Nq U ⊔ V
          rw [heq1]
          refine ⟨fun ⟨_, ⟨n, hn, rfl⟩, hqn⟩ ↦ by
            simpa using (Nq U ⊔ V).mul_mem (Subgroup.mem_sup_right (mul_inv_mem_of_mk'_eq hqn.symm))
              (Subgroup.mem_sup_left ⟨n, hn, rfl⟩), fun hg ↦ by
            rcases Subgroup.mem_sup_of_normal_left.mp hg with ⟨x, hx, v, hv, hxv⟩
            have hqv : QuotientGroup.mk' V v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
            exact ⟨x, hx, by rw [← hxv, map_mul, hqv, mul_one]⟩⟩
        let φ : (G ⧸ N.toSubgroup) ⧸ W' →* _ := QuotientGroup.lift W'
          (QuotientGroup.lift N.toSubgroup ψ fun n hn ↦ by rw [hψ_ker]; exact hNW hn)
          (by rintro _ ⟨w, hw, rfl⟩; change ψ w = 1; rw [← MonoidHom.mem_ker, hψ_ker]; exact hw)
        have hφ_surj : Function.Surjective φ := fun z ↦
          let ⟨g, hg⟩ := ((QuotientGroup.mk'_surjective _).comp
            ((QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _))) z
          ⟨QuotientGroup.mk (QuotientGroup.mk g), hg⟩
        have : Finite ((G ⧸ (NU U).toSubgroup) ⧸ V) := finite_quotient_open hVopen
        rw [hk, Subgroup.index_eq_card]
        exact (isPPrimeGroup_iff_coprime_card.mp
          ((hQ W' hW'_open).of_surjective hφ_surj)).symm.pow_left k
    have h2 := exists_and_conj_complement_of_profinite_finite_solvable hcop
    exact ⟨h2.1, h2.2, inferInstance⟩
  let π : ∀ {V U : OpenNormalSubgroup G}, V ≤ U →
      (G ⧸ (NU V).toSubgroup) →* (G ⧸ (NU U).toSubgroup) := fun {V U} hVU ↦
    let := hNU_norm V; let := hNU_norm U
    QuotientGroup.map _ _ (MonoidHom.id G) (inf_le_inf_left N.toSubgroup hVU)
  have hπ_cont : ∀ {V U : OpenNormalSubgroup G} (hVU : V ≤ U), Continuous (π hVU) := fun {V U} _ ↦
    let := hNU_norm V; let := hNU_norm U; continuous_coinduced_dom.mpr QuotientGroup.continuous_mk
  let S : OpenNormalSubgroup G → Type u := fun U ↦
    {H : ClosedSubgroup (G ⧸ (NU U).toSubgroup) // Subgroup.IsComplement' (Nq U) H.toSubgroup}
  let mapComp : ∀ {V U : OpenNormalSubgroup G}, V ≤ U → S V → S U := fun {V U} hVU ⟨H, hH⟩ ↦
    let := hNU_norm V; let := hNU_norm U
    have : T1Space (G ⧸ (NU U).toSubgroup) :=
      (QuotientGroup.t1Space_iff (N := (NU U).toSubgroup)).mpr (NU U).isClosed'
    ⟨⟨H.toSubgroup.map (π hVU), (H.isClosed'.isCompact.image (hπ_cont hVU)).isClosed⟩,
      isComplement'_of_inf_mul (eq_bot_iff.mpr fun _ ⟨⟨n, hn, hqn⟩, ⟨x, hxH, hπx⟩⟩ ↦ by
        subst hqn; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ x
        have hdiff : g * n⁻¹ ∈ (NU U).toSubgroup := mul_inv_mem_of_mk'_eq hπx
        have hinf := eq_one_of_isComplement' hH
          ⟨g, by simpa using N.toSubgroup.mul_mem hdiff.1 hn, rfl⟩ hxH
        change π hVU (qU V g) = qU U n at hπx; rw [hinf, map_one] at hπx; exact hπx.symm)
      fun y ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y
        obtain ⟨⟨⟨_, n, hn, rfl⟩, ⟨x, hxH⟩⟩, hmul⟩ := hH.2 (qU V g); dsimp only at hmul
        exact ⟨qU U n, ⟨n, hn, rfl⟩, π hVU x, ⟨x, hxH, rfl⟩, by
          have := congrArg (π hVU) hmul; rwa [map_mul] at this⟩⟩
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  constructor
  · have hS_ne : ∀ U, Nonempty (S U) := fun U ↦ let ⟨H, hH, _⟩ := (hstep U).1; ⟨⟨H, hH⟩⟩
    have hS_fin : ∀ U, Finite (S U) := fun U ↦ by
      obtain ⟨H₀, hH₀, _⟩ := (hstep U).1; have := (hstep U).2.2
      have := hNU_norm U; have := hNq_norm U
      have : T1Space (G ⧸ (NU U).toSubgroup) :=
        (QuotientGroup.t1Space_iff (N := (NU U).toSubgroup)).mpr (NU U).isClosed'
      let f : Nq U → S U := fun n ↦
        ⟨⟨H₀.toSubgroup.map (MulAut.conj n.1).toMonoidHom, (H₀.isClosed'.isCompact.image
          ((continuous_const_mul n.1).mul continuous_const)).isClosed⟩, isComplement'_conj hH₀ n.1⟩
      refine Finite.of_surjective f fun ⟨H, hH⟩ ↦ ?_
      obtain ⟨n, hn, hconj⟩ := (hstep U).2.1 H₀ H hH₀ hH
      refine ⟨⟨n, hn⟩, Subtype.ext (ClosedSubgroup.toSubgroup_injective (Subgroup.ext fun x ↦ ?_))⟩
      change x ∈ H₀.toSubgroup.map (MulAut.conj n).toMonoidHom ↔ x ∈ H; rw [hconj x]
      exact ⟨by rintro ⟨h, hh, rfl⟩; change n⁻¹ * (n * h * n⁻¹) * n ∈ H₀.toSubgroup
                simpa [mul_assoc] using hh,
        fun hx ↦ ⟨n⁻¹ * x * n, hx, by change n * (n⁻¹ * x * n) * n⁻¹ = x; group⟩⟩
    let : ∀ U, TopologicalSpace (S U) := fun _ ↦ ⊥
    have : ∀ U, DiscreteTopology (S U) := fun _ ↦ ⟨rfl⟩
    have : ∀ U, CompactSpace (S U) := fun U ↦ have := hS_fin U; inferInstance
    let K : OpenNormalSubgroup G → Set (∀ U, S U) := fun U ↦
      {f | ∀ V (hUV : U ≤ V), mapComp hUV (f U) = f V}
    have hK_cl : ∀ U, IsClosed (K U) := fun U ↦ by
      rw [show K U = ⋂ V, ⋂ (hUV : U ≤ V), {f : ∀ W, S W | mapComp hUV (f U) = f V} by
        ext; simp [K]]
      exact isClosed_iInter fun V ↦ isClosed_iInter fun hUV ↦
        isClosed_eq ((continuous_of_discreteTopology (f := mapComp hUV)).comp (continuous_apply U))
          (continuous_apply V)
    have hmc_id : ∀ U (x : S U), mapComp le_rfl x = x := fun U ⟨H, _⟩ ↦
      Subtype.ext <| ClosedSubgroup.toSubgroup_injective <| Subgroup.ext fun y ↦
        ⟨fun ⟨z, hz, hzy⟩ ↦ by obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z; exact hzy ▸ hz,
         fun hy ↦ ⟨y, hy, by obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ y; rfl⟩⟩
    have hmc_comp : ∀ {W U V} (hWU : W ≤ U) (hUV : U ≤ V) (x : S W),
        mapComp hUV (mapComp hWU x) = mapComp (hWU.trans hUV) x := fun hWU hUV ⟨_, _⟩ ↦
      Subtype.ext <| ClosedSubgroup.toSubgroup_injective <| Subgroup.ext fun y ↦
        ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z
            exact ⟨qU _ g, hz, rfl⟩,
         by rintro ⟨z, hz, rfl⟩; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ z
            exact ⟨qU _ g, ⟨qU _ g, hz, rfl⟩, rfl⟩⟩
    have hK_ne : ∀ U, (K U).Nonempty := fun U ↦ let ⟨hU⟩ := hS_ne U
      ⟨fun V ↦ if h : U ≤ V then mapComp h hU else Classical.choice (hS_ne V),
        fun V hUV ↦ by simp only [dite_eq_left, le_rfl, hUV, hmc_id]⟩
    have hK_mono : ∀ {W U}, W ≤ U → K W ⊆ K U := fun hWU _ hf V hV ↦ by
      rw [← hf _ hWU, ← hf V (hWU.trans hV), hmc_comp hWU hV]
    obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
      (fun U₁ U₂ ↦ ⟨U₁ ⊓ U₂, hK_mono inf_le_left, hK_mono inf_le_right⟩)
      hK_ne (fun U ↦ (hK_cl U).isCompact) hK_cl
    rw [Set.mem_iInter] at hf
    let Hsub : Subgroup G := ⨅ U : OpenNormalSubgroup G, (f U).1.toSubgroup.comap (qU U)
    have hH_cl : IsClosed (Hsub : Set G) := by
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun U ↦ have := hNU_norm U
        (f U).1.isClosed'.preimage QuotientGroup.continuous_mk
    refine ⟨⟨Hsub, hH_cl⟩, isComplement'_of_inf_mul
      (eq_bot_iff.mpr fun n ⟨hnN, hnH⟩ ↦ by_contra fun hne ↦ ?_) fun g ↦ ?_⟩
    · obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        isClosed_singleton.isOpen_compl (Ne.symm hne)
      have hinf := eq_one_of_isComplement' (f U).2 ⟨n, hnN, rfl⟩ (Subgroup.mem_iInf.mp hnH U)
      exact hU ((QuotientGroup.eq_one_iff n).mp hinf).2 rfl
    · let A : OpenNormalSubgroup G → Set N := fun U ↦
        {n : N | qU U (n.1⁻¹ * g) ∈ (f U).1.toSubgroup}
      have hA_cl : ∀ U, IsClosed (A U) := fun U ↦ have := hNU_norm U
        (f U).1.isClosed'.preimage
          (QuotientGroup.continuous_mk.comp (continuous_subtype_val.inv.mul continuous_const))
      have hA_ne : ∀ U, (A U).Nonempty := fun U ↦ by
        obtain ⟨⟨⟨_, n, hn, rfl⟩, ⟨x, hx⟩⟩, hmul⟩ := (f U).2.2 (qU U g); dsimp only at hmul
        exact ⟨⟨n, hn⟩, by
          change qU U (n⁻¹ * g) ∈ (f U).1.toSubgroup
          rwa [map_mul, map_inv, ← hmul, inv_mul_cancel_left]⟩
      have hA_mono : ∀ {W U}, W ≤ U → A W ⊆ A U := fun hWU n hn ↦ by
        have hmem : π hWU (qU _ (n.1⁻¹ * g)) ∈ (mapComp hWU (f _)).1 := ⟨_, hn, rfl⟩
        rwa [hf _ _ hWU] at hmem
      obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
        (fun U₁ U₂ ↦ ⟨U₁ ⊓ U₂, hA_mono inf_le_left, hA_mono inf_le_right⟩)
        hA_ne (fun U ↦ (hA_cl U).isCompact) hA_cl
      exact ⟨n.1, n.2, n.1⁻¹ * g, Subgroup.mem_iInf.mpr fun U ↦ Set.mem_iInter.mp hn U,
        mul_inv_cancel_left n.1 g⟩
  · intro H₁ H₂ hH₁ hH₂
    let Hmap : ClosedSubgroup G → ∀ U, ClosedSubgroup (G ⧸ (NU U).toSubgroup) := fun H U ↦
      have := hNU_norm U
      have : T1Space (G ⧸ (NU U).toSubgroup) :=
        (QuotientGroup.t1Space_iff (N := (NU U).toSubgroup)).mpr (NU U).isClosed'
      ⟨H.toSubgroup.map (qU U), (H.isClosed'.isCompact.image QuotientGroup.continuous_mk).isClosed⟩
    let C : OpenNormalSubgroup G → Set N := fun U ↦
      {n : N | ∀ g : G, qU U g ∈ Hmap H₂ U ↔ qU U (n.1⁻¹ * g * n.1) ∈ Hmap H₁ U}
    have hC_ne : ∀ U, (C U).Nonempty := fun U ↦ by
      have := hNU_norm U
      obtain ⟨_, ⟨n, hn, rfl⟩, hconj⟩ := (hstep U).2.1 (Hmap H₁ U) (Hmap H₂ U)
        (isComplement'_map_quotient inf_le_left hH₁) (isComplement'_map_quotient inf_le_left hH₂)
      exact ⟨⟨n, hn⟩, fun g ↦ by simpa [map_mul, map_inv] using hconj (qU U g)⟩
    have hC_cl : ∀ U, IsClosed (C U) := fun U ↦ by
      have := hNU_norm U; have := (hstep U).2.2
      have hopen1 : IsOpen (Hmap H₁ U : Set (G ⧸ (NU U).toSubgroup)) :=
        isOpen_of_isComplement'_finite (Hmap H₁ U) (isComplement'_map_quotient inf_le_left hH₁)
      rw [show C U = ⋂ g : G, {n : N | qU U g ∈ Hmap H₂ U ↔ qU U (n.1⁻¹ * g * n.1) ∈ Hmap H₁ U}
        by ext; simp [C]]
      refine isClosed_iInter fun g ↦ ?_
      have hcont : Continuous (fun n : N ↦ qU U (n.1⁻¹ * g * n.1)) :=
        QuotientGroup.continuous_mk.comp
          ((continuous_subtype_val.inv.mul continuous_const).mul continuous_subtype_val)
      by_cases hg : qU U g ∈ Hmap H₂ U
      · simp only [hg, true_iff]; exact (Hmap H₁ U).isClosed'.preimage hcont
      · simp only [hg, false_iff]; exact hopen1.isClosed_compl.preimage hcont
    have hC_mono : ∀ {W U}, W ≤ U → C W ⊆ C U := fun {W U} hWU n hn g ↦ by
      have := hNU_norm W; have := hNU_norm U
      refine ⟨fun ⟨h, hh, hqh⟩ ↦ ?_, fun ⟨h₁, hh₁, hqh₁⟩ ↦ ?_⟩
      · rcases (hn h).mp ⟨h, hh, rfl⟩ with ⟨h₁, hh₁, hq1⟩
        have hπ : qU U h₁ = qU U (n.1⁻¹ * h * n.1) := congrArg (π hWU) hq1
        exact ⟨h₁, hh₁, by rw [hπ, map_mul, map_mul, map_inv, hqh, ← map_inv, ← map_mul, ← map_mul]⟩
      · rcases (hn (n.1 * h₁ * n.1⁻¹)).mpr (by
            rw [show n.1⁻¹ * (n.1 * h₁ * n.1⁻¹) * n.1 = h₁ by group]; exact ⟨h₁, hh₁, rfl⟩)
          with ⟨h₂, hh₂, hq2⟩
        have hπ : qU U h₂ = qU U (n.1 * h₁ * n.1⁻¹) := congrArg (π hWU) hq2
        exact ⟨h₂, hh₂, by
          rw [hπ, map_mul, map_mul, map_inv, hqh₁, map_mul, map_mul, map_inv]; group⟩
    obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      (fun U₁ U₂ ↦ ⟨U₁ ⊓ U₂, hC_mono inf_le_left, hC_mono inf_le_right⟩)
      hC_ne (fun U ↦ (hC_cl U).isCompact) hC_cl
    rw [Set.mem_iInter] at hn
    have hmem_all : ∀ (H : ClosedSubgroup G) (x : G), (∀ U, qU U x ∈ Hmap H U) → x ∈ H :=
      fun H x hx ↦ (ProfiniteGrp.closedSubgroup_eq_sInf_open H ▸ Subgroup.mem_sInf).mpr
        fun O ⟨hO, hHO⟩ ↦ by
          obtain ⟨U, hUO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO O.one_mem
          rcases hx U with ⟨h, hh, hqh⟩; have := hNU_norm U
          simpa using O.mul_mem (hUO (mul_inv_mem_of_mk'_eq hqh.symm).2) (hHO hh)
    exact ⟨n.1, n.2, fun g ↦ ⟨fun hg ↦ hmem_all H₁ _ fun U ↦ (hn U g).mp ⟨g, hg, rfl⟩,
      fun hg ↦ hmem_all H₂ _ fun U ↦ (hn U g).mpr ⟨_, hg, rfl⟩⟩⟩

end ProfiniteSchurZassenhaus

end ValuativeRel
