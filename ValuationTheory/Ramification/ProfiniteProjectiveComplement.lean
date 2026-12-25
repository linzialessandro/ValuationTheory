/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProfiniteProjective

/-!
# Complements of pro-`p` normal subgroups (Kuhlmann, §13.7, Theorem 13.28)

Formalizes Kuhlmann Theorem 13.28: if `G` is a profinite group, `N` is a closed normal
pro-`p`-subgroup of `G`, and every profinite Sylow `p`-subgroup of `G ⧸ N` is a projective
(`p`-free) pro-`p`-group, then `N` admits a closed complement in `G`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, Theorem 13.28 (p. 337).
-/

@[expose] public section

open scoped IsMulCommutative

namespace ValuativeRel

section ElementaryAbelianQuotient

private theorem exists_normal_index_eq_prime_aux {p : ℕ} [hp : Fact p.Prime] :
    ∀ (k : ℕ) {Q : Type*} [Group Q] [Finite Q],
      IsPGroup p Q → Nat.card Q = p ^ (k + 1) →
      ∃ M : Subgroup Q, M.Normal ∧ M.index = p := by
  intro k
  induction k with
  | zero =>
    intro Q _ _ _ hcard
    refine ⟨⊥, inferInstance, ?_⟩
    rw [Subgroup.index_bot, hcard, pow_one]
  | succ k ih =>
    intro Q _ _ hQ hcard
    have hcard_gt : 1 < Nat.card Q := by
      rw [hcard]
      exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hcard_gt
    have : Nontrivial (Subgroup.center Q) := hQ.center_nontrivial
    have hZ_p : IsPGroup p (Subgroup.center Q) := hQ.to_subgroup _
    obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := Subgroup.center Q)).mp hZ_p
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      have hcard1 : Nat.card (Subgroup.center Q) = 1 := by rw [hm, hm0, pow_zero]
      exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' hcard1
    have hp_dvd_Z : p ∣ Nat.card (Subgroup.center Q) := by
      rw [hm]
      exact dvd_pow_self p hm_pos.ne'
    have : Fintype (Subgroup.center Q) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at hp_dvd_Z
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Z
    let Z₁ : Subgroup Q := Subgroup.zpowers z.1
    have hZ₁_norm : Z₁.Normal := ⟨fun a ha g ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      have hcomm : g * z.1 ^ n = z.1 ^ n * g :=
        Commute.zpow_right (Subgroup.mem_center_iff.mp z.2 g) n
      rw [hcomm, mul_inv_cancel_right]
      exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩⟩
    have hz1_ord : orderOf z.1 = p := by
      rw [Subgroup.orderOf_coe, hz_ord]
    have hZ₁_card : Nat.card Z₁ = p := by
      rw [Nat.card_zpowers, hz1_ord]
    have hQ_quot_card : Nat.card (Q ⧸ Z₁) = p ^ (k + 1) := by
      have hmul := Subgroup.card_mul_index Z₁
      rw [hZ₁_card, Subgroup.index_eq_card, hcard, pow_succ'] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
    obtain ⟨M', hM'_norm, hM'_idx⟩ := ih (hQ.to_quotient Z₁) hQ_quot_card
    refine ⟨M'.comap (QuotientGroup.mk' Z₁), hM'_norm.comap _, ?_⟩
    rw [Subgroup.index_comap_of_surjective M' (QuotientGroup.mk'_surjective Z₁)]
    exact hM'_idx

/-- Every nontrivial finite `p`-group has a normal subgroup of index `p`, whose quotient is
abelian of order `p`. -/
theorem exists_normal_index_eq_prime_of_isPGroup {p : ℕ} [hp : Fact p.Prime]
    {Q : Type*} [Group Q] [Finite Q] [Nontrivial Q] (hQ : IsPGroup p Q) :
    ∃ (M : Subgroup Q) (_ : M.Normal), M.index = p ∧ IsMulCommutative (Q ⧸ M) := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p) (G := Q)).mp hQ
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : Nat.card Q = 1 := by rw [hn, hn0, pow_zero]
    exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  obtain ⟨M, hM_norm, hM_idx⟩ := exists_normal_index_eq_prime_aux k hQ hn
  have hcard : Nat.card (Q ⧸ M) = p := by rw [← Subgroup.index_eq_card, hM_idx]
  have hcyc : IsCyclic (Q ⧸ M) := isCyclic_of_prime_card hcard
  have hcomm : IsMulCommutative (Q ⧸ M) := ⟨⟨fun x y ↦ by
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    obtain ⟨a, rfl⟩ := hg x
    obtain ⟨b, rfl⟩ := hg y
    rw [← zpow_add, add_comm, zpow_add]⟩⟩
  exact ⟨M, hM_norm, hM_idx, hcomm⟩

/-- Every nontrivial closed normal pro-`p` subgroup `N₀` of a profinite group `G` contains a
strictly smaller closed normal subgroup `N₁ ◁ G` such that `N₀ ⧸ N₁` is a finite abelian
`p`-group ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, proof of Theorem 13.28).
-/
theorem exists_closedNormal_lt_finite_abelian_quotient {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    (N₀ : ClosedSubgroup G) [hN₀_norm : N₀.toSubgroup.Normal]
    (hN₀_proP : IsProPGroup p N₀) (hN₀_ne : N₀.toSubgroup ≠ ⊥) :
    ∃ (N₁ : ClosedSubgroup G) (hN₁ : N₁.toSubgroup.Normal),
      have := hN₁.subgroupOf N₀.toSubgroup
      N₁ < N₀ ∧
      Finite (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) ∧
      IsMulCommutative (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) ∧
      IsPGroup p (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) := by
  have : IsTopologicalGroup N₀ := inferInstanceAs (IsTopologicalGroup N₀.toSubgroup)
  have : CompactSpace N₀ := isCompact_iff_compactSpace.mp N₀.isClosed'.isCompact
  have hex : ∃ x ∈ N₀.toSubgroup, x ≠ 1 := by
    by_contra h
    push Not at h
    exact hN₀_ne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (h x hx))
  obtain ⟨x, hxN₀, hxne⟩ := hex
  obtain ⟨U, hUx⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isClosed_singleton.isOpen_compl (Ne.symm hxne)
  have hxnotU : x ∉ U.toSubgroup := fun hxU ↦ hUx hxU rfl
  let UN₀ : Subgroup N₀ := U.toSubgroup.subgroupOf N₀.toSubgroup
  have : UN₀.Normal := U.isNormal'.subgroupOf N₀.toSubgroup
  have hUN₀_open : IsOpen (UN₀ : Set N₀) := U.isOpen'.preimage continuous_subtype_val
  let Q := N₀ ⧸ UN₀
  have : Finite Q := finite_quotient_open hUN₀_open
  have hQp : IsPGroup p Q := hN₀_proP UN₀ hUN₀_open
  have : Nontrivial Q := ⟨⟨QuotientGroup.mk ⟨x, hxN₀⟩, 1, fun h ↦
    hxnotU ((QuotientGroup.eq_one_iff (⟨x, hxN₀⟩ : N₀)).mp h)⟩⟩
  obtain ⟨Mbar, hMbar_norm, hMbar_idx, hMbar_comm⟩ :=
    exists_normal_index_eq_prime_of_isPGroup hQp
  let M : Subgroup N₀ := Mbar.comap (QuotientGroup.mk' UN₀)
  have hM_norm : M.Normal := hMbar_norm.comap _
  have hUN₀_M : UN₀ ≤ M := fun a ha ↦ by
    change QuotientGroup.mk' UN₀ a ∈ Mbar
    have h1 : QuotientGroup.mk' UN₀ a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    rw [h1]
    exact Mbar.one_mem
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    have h1 : M.index = 1 := by rw [htop, Subgroup.index_top]
    rw [Subgroup.index_comap_of_surjective Mbar (QuotientGroup.mk'_surjective UN₀),
      hMbar_idx] at h1
    exact (Fact.out : p.Prime).ne_one h1
  have hM_comm : ∀ a b : N₀, a * b * a⁻¹ * b⁻¹ ∈ M := fun a b ↦ by
    change QuotientGroup.mk' UN₀ (a * b * a⁻¹ * b⁻¹) ∈ Mbar
    rw [← QuotientGroup.eq_one_iff]
    let qa : Q ⧸ Mbar := QuotientGroup.mk (QuotientGroup.mk' UN₀ a)
    let qb : Q ⧸ Mbar := QuotientGroup.mk (QuotientGroup.mk' UN₀ b)
    have hmul : qa * qb = qb * qa := mul_comm qa qb
    change qa * qb * qa⁻¹ * qb⁻¹ = 1
    rw [hmul]; group
  let MG : Subgroup G := M.map N₀.toSubgroup.subtype
  have hMG_lt : MG < N₀.toSubgroup := lt_of_le_of_ne
    (fun _ ⟨a, _, ha⟩ ↦ ha ▸ a.2) fun heq ↦ hM_ne_top (eq_top_iff.mpr fun a _ ↦ by
      have haMG : a.1 ∈ MG := heq ▸ a.2
      obtain ⟨b, hbM, hba⟩ := haMG
      exact Subtype.ext hba ▸ hbM)
  let N₁sub : Subgroup G := ⨅ g : G, MG.map (MulAut.conj g).toMonoidHom
  have hN₁_norm : N₁sub.Normal := ⟨fun y hy h ↦ Subgroup.mem_iInf.mpr fun g ↦ by
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_iInf.mp hy (h⁻¹ * g)
    refine ⟨z, hz, ?_⟩
    change g * z * g⁻¹ = h * (h⁻¹ * g * z * (h⁻¹ * g)⁻¹) * h⁻¹
    group⟩
  have hN₁_le_MG : N₁sub ≤ MG := fun y hy ↦ by
    simpa [MulAut.conj_apply] using Subgroup.mem_iInf.mp hy 1
  have hN₁_lt_N₀ : N₁sub < N₀.toSubgroup := lt_of_le_of_lt hN₁_le_MG hMG_lt
  have hUN₀_N₁ : UN₀ ≤ N₁sub.subgroupOf N₀.toSubgroup := fun a ha ↦
    Subgroup.mem_iInf.mpr fun g ↦
      ⟨g⁻¹ * a.1 * g,
        ⟨⟨g⁻¹ * a.1 * g, by simpa using hN₀_norm.conj_mem a.1 a.2 g⁻¹⟩,
          hUN₀_M (show g⁻¹ * a.1 * g ∈ U.toSubgroup by
            simpa using U.isNormal'.conj_mem a.1 ha g⁻¹), rfl⟩,
        by change g * (g⁻¹ * a.1 * g) * g⁻¹ = a.1; group⟩
  have hN₁sub_open : IsOpen ((N₁sub.subgroupOf N₀.toSubgroup : Subgroup N₀) : Set N₀) :=
    Subgroup.isOpen_mono hUN₀_N₁ hUN₀_open
  have hN₁sub_cl_N₀ : IsClosed ((N₁sub.subgroupOf N₀.toSubgroup : Subgroup N₀) : Set N₀) :=
    (⟨_, hN₁sub_open⟩ : OpenSubgroup N₀).isClosed
  have hN₁_cl : IsClosed (N₁sub : Set G) := by
    have himg : Subtype.val '' ((N₁sub.subgroupOf N₀.toSubgroup : Subgroup N₀) : Set N₀) =
        (N₁sub : Set G) := Set.ext fun y ↦
      ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ ha, fun hy ↦ ⟨⟨y, hN₁_lt_N₀.le hy⟩, hy, rfl⟩⟩
    rw [← himg]
    exact (hN₁sub_cl_N₀.isCompact.image continuous_subtype_val).isClosed
  let N₁ : ClosedSubgroup G := ⟨N₁sub, hN₁_cl⟩
  have : (N₁.toSubgroup.subgroupOf N₀.toSubgroup).Normal := hN₁_norm.subgroupOf N₀.toSubgroup
  have hN₁_fin : Finite (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) :=
    finite_quotient_open hN₁sub_open
  have hN₁_p : IsPGroup p (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) :=
    hN₀_proP (N₁.toSubgroup.subgroupOf N₀.toSubgroup) hN₁sub_open
  have hN₁_comm : IsMulCommutative (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) :=
    ⟨⟨fun q₁ q₂ ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      change (a * b)⁻¹ * (b * a) ∈ N₁sub.subgroupOf N₀.toSubgroup
      rw [Subgroup.mem_subgroupOf]
      refine Subgroup.mem_iInf.mpr fun g ↦ ?_
      let a' : N₀ := ⟨g⁻¹ * a.1 * g, show g⁻¹ * a.1 * g ∈ N₀.toSubgroup by
        simpa using hN₀_norm.conj_mem a.1 a.2 g⁻¹⟩
      let b' : N₀ := ⟨g⁻¹ * b.1 * g, show g⁻¹ * b.1 * g ∈ N₀.toSubgroup by
        simpa using hN₀_norm.conj_mem b.1 b.2 g⁻¹⟩
      have hcomm' : (a' * b')⁻¹ * (b' * a') ∈ M := by
        have h1 := hM_comm b'⁻¹ a'⁻¹
        simpa [mul_assoc] using h1
      refine ⟨((a' * b')⁻¹ * (b' * a') : N₀).1, ⟨_, hcomm', rfl⟩, ?_⟩
      change g * (((g⁻¹ * a.1 * g) * (g⁻¹ * b.1 * g))⁻¹ *
        ((g⁻¹ * b.1 * g) * (g⁻¹ * a.1 * g))) * g⁻¹ = (a.1 * b.1)⁻¹ * (b.1 * a.1)
      group⟩⟩
  exact ⟨N₁, hN₁_norm, hN₁_lt_N₀, hN₁_fin, hN₁_comm, hN₁_p⟩

end ElementaryAbelianQuotient

section Theorem1328

/-- **Kuhlmann, §13.7, Theorem 13.28**:
Let `G` be a profinite group and `N` a closed normal pro-`p`-subgroup of `G`. Suppose that every
profinite Sylow `p`-subgroup of `G ⧸ N` is a projective (`p`-free) pro-`p`-group. Then `N` admits
a closed complement in `G`. -/
theorem exists_closedComplement_of_isProPGroup_of_sylow_isProjectiveProP
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {p : ℕ} [Fact p.Prime]
    (N : ClosedSubgroup G) [hN_norm : N.toSubgroup.Normal]
    (hN : IsProPGroup p N)
    (hfree : ∀ P : ClosedSubgroup (G ⧸ N.toSubgroup),
      IsProfiniteSylow p P → IsProjectiveProP p P) :
    ∃ H : ClosedSubgroup G, Subgroup.IsComplement' N.toSubgroup H.toSubgroup := by
  have : CompactSpace N := isCompact_iff_compactSpace.mp N.isClosed'.isCompact
  have : T2Space (G ⧸ N.toSubgroup) := t2Space_quotient_closed N
  have : TotallyDisconnectedSpace (G ⧸ N.toSubgroup) :=
    totallyDisconnectedSpace_quotient_closed N
  let S : Set (ClosedSubgroup G) :=
    {H | H.toSubgroup ⊔ N.toSubgroup = ⊤ ∧ (H.toSubgroup ⊓ N.toSubgroup).Normal}
  let topC : ClosedSubgroup G := ⟨⊤, isClosed_univ⟩
  have htopS : topC ∈ S := ⟨top_sup_eq _, by simpa [topC] using hN_norm⟩
  have hzorn : ∀ c ⊆ S, IsChain (fun x₁ x₂ : ClosedSubgroup G ↦ x₂ ≤ x₁) c →
      ∀ y ∈ c, ∃ lb ∈ S, ∀ z ∈ c, lb ≤ z := by
    intro c hcS hchain y hyc
    let Lsub : Subgroup G := ⨅ H ∈ c, H.toSubgroup
    have hL_cl : IsClosed (Lsub : Set G) := by
      rw [Subgroup.coe_iInf]
      exact isClosed_iInter fun H ↦ by
        rw [Subgroup.coe_iInf]
        exact isClosed_iInter fun _ ↦ H.isClosed'
    let L : ClosedSubgroup G := ⟨Lsub, hL_cl⟩
    have hL_le : ∀ z ∈ c, L ≤ z := fun z hzc g hg ↦
      (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg z) hzc)
    have hLN_norm : (L.toSubgroup ⊓ N.toSubgroup).Normal := ⟨fun x ⟨hxL, hxN⟩ g ↦
      ⟨Subgroup.mem_iInf.mpr fun H ↦ Subgroup.mem_iInf.mpr fun hHc ↦
        ((hcS hHc).2.conj_mem x ⟨Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hxL H) hHc, hxN⟩ g).1,
      hN_norm.conj_mem x hxN g⟩⟩
    have hLN_sup : L.toSubgroup ⊔ N.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      let A : c → Set N := fun H ↦ {n : N | g * n.1⁻¹ ∈ H.1.toSubgroup}
      have : Nonempty c := ⟨⟨y, hyc⟩⟩
      have hA_cl : ∀ H : c, IsClosed (A H) := fun H ↦
        H.1.isClosed'.preimage (continuous_const.mul continuous_subtype_val.inv)
      have hA_ne : ∀ H : c, (A H).Nonempty := fun H ↦ by
        have hg : g ∈ H.1.toSubgroup ⊔ N.toSubgroup := by rw [(hcS H.2).1]; trivial
        rcases Subgroup.mem_sup_of_normal_right.mp hg with ⟨h, hh, n, hn, hhn⟩
        refine ⟨⟨n, hn⟩, ?_⟩
        change g * n⁻¹ ∈ H.1.toSubgroup
        rw [← hhn, mul_inv_cancel_right]
        exact hh
      have hA_dir : Directed (· ⊇ ·) A := fun H₁ H₂ ↦ by
        rcases hchain.total H₁.2 H₂.2 with h21 | h12
        · exact ⟨H₂, fun n hn ↦ h21 hn, fun _ hn ↦ hn⟩
        · exact ⟨H₁, fun _ hn ↦ hn, fun n hn ↦ h12 hn⟩
      obtain ⟨n, hn⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A
        hA_dir hA_ne (fun H ↦ (hA_cl H).isCompact) hA_cl
      rw [Set.mem_iInter] at hn
      have hgn : g * n.1⁻¹ ∈ L.toSubgroup :=
        Subgroup.mem_iInf.mpr fun H ↦ Subgroup.mem_iInf.mpr fun hHc ↦ hn ⟨H, hHc⟩
      simpa using (L.toSubgroup ⊔ N.toSubgroup).mul_mem
        (Subgroup.mem_sup_left hgn) (Subgroup.mem_sup_right n.2)
    exact ⟨L, ⟨hLN_sup, hLN_norm⟩, hL_le⟩
  obtain ⟨H₀, _, hH₀_min⟩ := zorn_ge_nonempty₀ S hzorn topC htopS
  have hH₀_S : H₀ ∈ S := hH₀_min.prop
  let N₀ : ClosedSubgroup G := ⟨H₀.toSubgroup ⊓ N.toSubgroup, H₀.isClosed'.inter N.isClosed'⟩
  have hN₀_norm : N₀.toSubgroup.Normal := hH₀_S.2
  have hN₀_proP : IsProPGroup p N₀ :=
    (isProPGroup_closedSubgroup_iff N₀).mpr fun U hU hUopen ↦
      ((isProPGroup_closedSubgroup_iff N).mp hN U hUopen).to_subgroup
        ((N₀.toSubgroup.map (QuotientGroup.mk' U)).subgroupOf _) |> fun h ↦
          h.of_equiv
            { toFun := fun x ↦ ⟨x.1.1, x.2⟩
              invFun := fun x ↦ ⟨⟨x.1, Subgroup.map_mono inf_le_right x.2⟩, x.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl }
  have hN₀_bot : N₀.toSubgroup = ⊥ := by
    by_contra hN₀_ne
    obtain ⟨N₁, hN₁_norm, hN₁_lt, hN₁_fin, hN₁_comm, hN₁_p⟩ :=
      exists_closedNormal_lt_finite_abelian_quotient N₀ hN₀_proP hN₀_ne
    have : (N₁.toSubgroup.subgroupOf N₀.toSubgroup).Normal := hN₁_norm.subgroupOf N₀.toSubgroup
    have hN₁H₀ : N₁.toSubgroup ≤ H₀.toSubgroup := hN₁_lt.le.trans inf_le_left
    have hN₁N : N₁.toSubgroup ≤ N.toSubgroup := hN₁_lt.le.trans inf_le_right
    have : IsTopologicalGroup H₀ := inferInstanceAs (IsTopologicalGroup H₀.toSubgroup)
    have : CompactSpace H₀ := isCompact_iff_compactSpace.mp H₀.isClosed'.isCompact
    let N₁H : ClosedSubgroup H₀ :=
      ⟨N₁.toSubgroup.subgroupOf H₀.toSubgroup, N₁.isClosed'.preimage continuous_subtype_val⟩
    have : N₁H.toSubgroup.Normal := hN₁_norm.subgroupOf H₀.toSubgroup
    let H := H₀ ⧸ N₁H.toSubgroup
    have : T2Space H := t2Space_quotient_closed N₁H
    have : TotallyDisconnectedSpace H := totallyDisconnectedSpace_quotient_closed N₁H
    let q₁ : H₀ →* H := QuotientGroup.mk' N₁H.toSubgroup
    let Nbar : Subgroup H := (N₀.toSubgroup.subgroupOf H₀.toSubgroup).map q₁
    have hNbar_norm : Nbar.Normal :=
      (hN₀_norm.subgroupOf H₀.toSubgroup).map q₁ (QuotientGroup.mk'_surjective _)
    let fN₀ : N₀ →* Nbar :=
      { toFun := fun x ↦ ⟨q₁ ⟨x.1, x.2.1⟩, ⟨⟨x.1, x.2.1⟩, x.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun x y ↦ Subtype.ext (map_mul q₁ ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩) }
    have hfN₀_ker : fN₀.ker = N₁.toSubgroup.subgroupOf N₀.toSubgroup := by
      ext ⟨x, hx⟩
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (⟨x, hx.1⟩ : H₀)
    have hfN₀_surj : Function.Surjective fN₀ :=
      fun ⟨_, ⟨x, hxH₀⟩, hxN₀, hqx⟩ ↦ ⟨⟨x, hxN₀⟩, Subtype.ext hqx⟩
    let eNbar : (N₀ ⧸ N₁.toSubgroup.subgroupOf N₀.toSubgroup) ≃* Nbar :=
      (QuotientGroup.quotientMulEquivOfEq hfN₀_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fN₀ hfN₀_surj)
    have : Finite Nbar := Finite.of_equiv _ eNbar.toEquiv
    have : IsMulCommutative Nbar := ⟨⟨fun a b ↦ by
      obtain ⟨x, rfl⟩ := eNbar.surjective a
      obtain ⟨y, rfl⟩ := eNbar.surjective b
      rw [← map_mul, ← map_mul, mul_comm]⟩⟩
    have hNbar_p : IsPGroup p Nbar := hN₁_p.of_equiv eNbar
    let φ₀ : H₀ →* G ⧸ N.toSubgroup := (QuotientGroup.mk' N.toSubgroup).comp H₀.toSubgroup.subtype
    have hφ₀_cont : Continuous φ₀ := QuotientGroup.continuous_mk.comp continuous_subtype_val
    have hφ₀_surj : Function.Surjective φ₀ := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
      have hg : g ∈ H₀.toSubgroup ⊔ N.toSubgroup := by rw [hH₀_S.1]; trivial
      rcases Subgroup.mem_sup_of_normal_right.mp hg with ⟨h, hh, n, hn, hhn⟩
      refine ⟨⟨h, hh⟩, ?_⟩
      change QuotientGroup.mk' N.toSubgroup h = QuotientGroup.mk' N.toSubgroup g
      have hqn : QuotientGroup.mk' N.toSubgroup n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      rw [← hhn, map_mul, hqn, mul_one]
    let φ₁ : H →* G ⧸ N.toSubgroup := QuotientGroup.lift N₁H.toSubgroup φ₀
      fun x hx ↦ (QuotientGroup.eq_one_iff x.1).mpr (hN₁N hx)
    have hφ₁_cont : Continuous φ₁ := continuous_coinduced_dom.mpr hφ₀_cont
    have hφ₁_ker : φ₁.ker = Nbar := by
      ext y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N₁H.toSubgroup y
      rw [MonoidHom.mem_ker]
      refine ⟨fun hx ↦ ⟨x, ⟨x.2, (QuotientGroup.eq_one_iff x.1).mp hx⟩, rfl⟩, ?_⟩
      rintro ⟨z, hzN₀, hqz⟩
      change φ₁ (q₁ x) = 1
      rw [← hqz]
      exact (QuotientGroup.eq_one_iff z.1).mpr hzN₀.2
    let φ₂ : H ⧸ Nbar →* G ⧸ N.toSubgroup :=
      QuotientGroup.lift Nbar φ₁ fun y hy ↦ hφ₁_ker.symm ▸ hy
    have hφ₂_cont : Continuous φ₂ := continuous_coinduced_dom.mpr hφ₁_cont
    have hφ₂_bij : Function.Bijective φ₂ := by
      refine ⟨?_, fun q ↦ let ⟨x, hx⟩ := hφ₀_surj q; ⟨QuotientGroup.mk (q₁ x), hx⟩⟩
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro z hz
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, ← hφ₁_ker]
      exact hz
    let eH : (H ⧸ Nbar) ≃ₜ* (G ⧸ N.toSubgroup) :=
      continuousMulEquiv_of_bijective φ₂ hφ₂_cont hφ₂_bij
    have hNbar_cl : IsClosed (Nbar : Set H) := (Set.toFinite (Nbar : Set H)).isClosed
    have : T2Space (H ⧸ Nbar) := t2Space_quotient_closed ⟨Nbar, hNbar_cl⟩
    have : TotallyDisconnectedSpace (H ⧸ Nbar) :=
      totallyDisconnectedSpace_quotient_closed ⟨Nbar, hNbar_cl⟩
    have hfreeH : ∀ S : ClosedSubgroup (H ⧸ Nbar),
        IsProfiniteSylow p S → IsProjectiveProP p S := fun S hS ↦ by
      let S' : ClosedSubgroup (G ⧸ N.toSubgroup) :=
        ⟨S.toSubgroup.map eH.toMonoidHom, (S.isClosed'.isCompact.image eH.continuous).isClosed⟩
      have hS'_proj : IsProjectiveProP p S' := hfree S' (hS.of_continuousMulEquiv eH)
      let fS : S →* S' := (eH.toMonoidHom.comp S.toSubgroup.subtype).codRestrict S'.toSubgroup
        fun x ↦ ⟨x.1, x.2, rfl⟩
      have hfS_cont : Continuous fS := (eH.continuous.comp continuous_subtype_val).subtype_mk _
      have hfS_bij : Function.Bijective fS :=
        ⟨fun _ _ h ↦ Subtype.ext (eH.injective (congrArg Subtype.val h)),
         fun y ↦ by rcases y with ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩⟩
      have : CompactSpace S := isCompact_iff_compactSpace.mp S.isClosed'.isCompact
      exact hS'_proj.of_continuousMulEquiv
        (continuousMulEquiv_of_bijective fS hfS_cont hfS_bij).symm
    obtain ⟨Kbar, hKbar, _⟩ :=
      exists_open_complement_of_finite_abelian_proP_of_sylow_isProjectiveProP Nbar hNbar_p hfreeH
    let K₀ : Subgroup H₀ := Kbar.toSubgroup.comap q₁
    have hK₀_cl : IsClosed (K₀ : Set H₀) := Kbar.isClosed'.preimage QuotientGroup.continuous_mk
    let H₁sub : Subgroup G := K₀.map H₀.toSubgroup.subtype
    have hH₁_cl : IsClosed (H₁sub : Set G) :=
      (hK₀_cl.isCompact.image continuous_subtype_val).isClosed
    let H₁ : ClosedSubgroup G := ⟨H₁sub, hH₁_cl⟩
    have hH₁_le : H₁ ≤ H₀ := fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2
    have hH₁N_eq : H₁.toSubgroup ⊓ N.toSubgroup = N₁.toSubgroup := by
      apply le_antisymm
      · rintro g ⟨⟨x, hxK₀, rfl⟩, hgN⟩
        have hq1 : q₁ x = 1 := eq_one_of_isComplement' hKbar ⟨x, ⟨x.2, hgN⟩, rfl⟩ hxK₀
        exact (QuotientGroup.eq_one_iff x).mp hq1
      · intro g hgN₁
        refine ⟨⟨⟨g, hN₁H₀ hgN₁⟩, ?_, rfl⟩, hN₁N hgN₁⟩
        change q₁ ⟨g, hN₁H₀ hgN₁⟩ ∈ Kbar.toSubgroup
        have hq1 : q₁ ⟨g, hN₁H₀ hgN₁⟩ = 1 :=
          (QuotientGroup.eq_one_iff (⟨g, hN₁H₀ hgN₁⟩ : H₀)).mpr
            (show (⟨g, hN₁H₀ hgN₁⟩ : H₀) ∈ N₁H.toSubgroup from hgN₁)
        rw [hq1]
        exact Kbar.one_mem
    have hH₁N_sup : H₁.toSubgroup ⊔ N.toSubgroup = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      have hg : g ∈ H₀.toSubgroup ⊔ N.toSubgroup := by rw [hH₀_S.1]; trivial
      rcases Subgroup.mem_sup_of_normal_right.mp hg with ⟨h, hh, n, hn, rfl⟩
      obtain ⟨⟨⟨_, ⟨n₀, hn₀H₀⟩, hn₀N₀, hqn₀⟩, ⟨k, hk⟩⟩, hmul⟩ := hKbar.2 (q₁ ⟨h, hh⟩)
      dsimp only at hmul
      obtain ⟨h₁, hh₁⟩ := QuotientGroup.mk'_surjective N₁H.toSubgroup k
      have hh₁_mem : h₁.1 ∈ H₁.toSubgroup := ⟨h₁, by change q₁ h₁ ∈ Kbar; rwa [hh₁], rfl⟩
      have hq_eq : q₁ ⟨h, hh⟩ = q₁ (⟨n₀, hn₀H₀⟩ * h₁) := by
        rw [map_mul, hqn₀, hh₁, hmul]
      have hdiff : (⟨h, hh⟩ : H₀) * (⟨n₀, hn₀H₀⟩ * h₁)⁻¹ ∈ N₁H.toSubgroup :=
        mul_inv_mem_of_mk'_eq hq_eq
      have hdiffN : h * (n₀ * h₁.1)⁻¹ ∈ N.toSubgroup := hN₁N hdiff
      have hh_mem : h ∈ H₁.toSubgroup ⊔ N.toSubgroup := by
        have h1 : h = (h * (n₀ * h₁.1)⁻¹) * n₀ * h₁.1 := by group
        rw [h1]
        exact (H₁.toSubgroup ⊔ N.toSubgroup).mul_mem
          ((H₁.toSubgroup ⊔ N.toSubgroup).mul_mem (Subgroup.mem_sup_right hdiffN)
            (Subgroup.mem_sup_right hn₀N₀.2))
          (Subgroup.mem_sup_left hh₁_mem)
      exact (H₁.toSubgroup ⊔ N.toSubgroup).mul_mem hh_mem (Subgroup.mem_sup_right hn)
    have hH₁_S : H₁ ∈ S := ⟨hH₁N_sup, hH₁N_eq ▸ hN₁_norm⟩
    have hH₁_eq : H₁ = H₀ := le_antisymm hH₁_le (hH₀_min.le_of_le hH₁_S hH₁_le)
    have hN₁_eq : N₁.toSubgroup = N₀.toSubgroup := by
      rw [← hH₁N_eq, hH₁_eq]
    exact hN₁_lt.ne (ClosedSubgroup.toSubgroup_injective hN₁_eq)
  refine ⟨H₀, isComplement'_of_inf_mul (by rw [inf_comm]; exact hN₀_bot) fun g ↦ ?_⟩
  have hg : g ∈ N.toSubgroup ⊔ H₀.toSubgroup := by rw [sup_comm, hH₀_S.1]; trivial
  exact Subgroup.mem_sup_of_normal_left.mp hg

end Theorem1328

end ValuativeRel
