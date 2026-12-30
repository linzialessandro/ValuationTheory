/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.ProPGroup
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Maximal closed subgroups and normal pro-`p` subgroups (Kuhlmann, §13.6, Lemma 13.23)

Finite-group Frattini helper and profinite group lemma on maximal closed subgroups
and normal pro-`p` subgroups, following Kuhlmann, §13.6, Lemma 13.23.
-/

@[expose] public section

open scoped Pointwise ValuativeRel
namespace ValuativeRel

section FiniteGroupHelper
variable {G : Type*} [Group G] {p : ℕ}

/-- If `H` is a maximal proper subgroup of `G` and `¬ N ≤ H`, then `H ⊔ N = ⊤`.
(Kuhlmann, Lemma 13.23) -/
theorem sup_eq_top_of_isCoatom_of_not_le {H N : Subgroup G}
    (hH : IsCoatom H) (hNH : ¬ N ≤ H) : H ⊔ N = ⊤ :=
  hH.2 (H ⊔ N) (lt_of_le_of_ne le_sup_left fun h ↦ hNH (h ▸ le_sup_right))

/-- If `H` is maximal proper in `G` and `E ≤ N` is `H`-invariant with `N ⊓ H ≤ E`,
then `E = N ⊓ H` or `E = N`. (Kuhlmann, Lemma 13.23) -/
theorem eq_inf_or_eq_of_isCoatom_of_conj_mem {H N E : Subgroup G}
    (hH : IsCoatom H) (hDE : N ⊓ H ≤ E) (hEN : E ≤ N)
    (hEconj : ∀ h ∈ H, ∀ e ∈ E, h * e * h⁻¹ ∈ E) : E = N ⊓ H ∨ E = N := by
  let HE : Subgroup G :=
    { carrier := {g | ∃ h ∈ H, ∃ e ∈ E, g = h * e}
      one_mem' := ⟨1, H.one_mem, 1, E.one_mem, by simp⟩
      mul_mem' := by rintro _ _ ⟨h₁, hh₁, e₁, he₁, rfl⟩ ⟨h₂, hh₂, e₂, he₂, rfl⟩; exact
        ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * e₁ * h₂) * e₂, E.mul_mem
          (by simpa [inv_inv] using hEconj h₂⁻¹ (H.inv_mem hh₂) e₁ he₁) he₂, by group⟩
      inv_mem' := fun ⟨h, hh, e, he, hEq⟩ ↦
        ⟨h⁻¹, H.inv_mem hh, h * e⁻¹ * h⁻¹, hEconj h hh e⁻¹ (E.inv_mem he), by subst hEq; group⟩ }
  rcases eq_or_lt_of_le (show H ≤ HE from fun h hh ↦ ⟨h, hh, 1, E.one_mem, by simp⟩) with h | h
  · exact Or.inl (le_antisymm (fun e he ↦ ⟨hEN he, h ▸ ⟨1, H.one_mem, e, he, by simp⟩⟩) hDE)
  · refine Or.inr (le_antisymm hEN fun n hn ↦ ?_)
    obtain ⟨h, hh, e, he, rfl⟩ : n ∈ HE := (hH.2 HE h) ▸ Subgroup.mem_top n
    exact E.mul_mem (hDE ⟨by simpa using N.mul_mem hn (N.inv_mem (hEN he)), hh⟩) he

/-- For a finite `p`-group `G`, commutators and `p`-th powers lie in `frattini G`.
(Kuhlmann, Lemma 13.23) -/
theorem commutator_and_pow_mem_frattini_of_isPGroup [Finite G] [hp : Fact p.Prime]
    (hG : IsPGroup p G) :
    (∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ frattini G) ∧ ∀ x : G, x ^ p ∈ frattini G := by
  have hco : ∀ M : Subgroup G, IsCoatom M →
      (∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ M) ∧ ∀ x : G, x ^ p ∈ M := fun M hM ↦ by
    have : M.Normal := (((Group.isNilpotent_of_finite_tfae (G := G)).out 1 3).mp hG.isNilpotent :
      ∀ H : Subgroup G, IsCoatom H → H.Normal) M hM
    obtain ⟨x₀, hx₀⟩ : ∃ x : G, x ∉ M := by
      by_contra h; push Not at h; exact hM.1 (eq_top_iff.mpr fun x _ ↦ h x)
    let q : G ⧸ M := QuotientGroup.mk x₀
    have hq1 : q ≠ 1 := fun h ↦ hx₀ ((QuotientGroup.eq_one_iff x₀).mp h)
    obtain ⟨k, hk⟩ := hG.to_quotient M q
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
    have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      subst h0; exact hq1 (orderOf_eq_one_iff.mp (by simpa using hj))
    let g : G ⧸ M := q ^ p ^ (j - 1)
    have hg_ord : orderOf g = p := by
      rw [orderOf_pow' q (pow_ne_zero _ hp.out.ne_zero), hj,
        Nat.gcd_eq_right (Nat.pow_dvd_pow p (Nat.sub_le j 1)),
        Nat.pow_div (Nat.sub_le j 1) hp.out.pos, Nat.sub_sub_self hj1, pow_one]
    have hgen_top : Subgroup.zpowers g = ⊤ := by
      let K : Subgroup G := (Subgroup.zpowers g).comap (QuotientGroup.mk' M)
      have hMK : M ≤ K := fun m hm ↦ by
        change QuotientGroup.mk m ∈ Subgroup.zpowers g
        rw [(QuotientGroup.eq_one_iff m).mpr hm]; exact Subgroup.one_mem _
      have hMK_ne : M ≠ K := fun heq ↦ by
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective g
        have hxM : x ∈ M := heq ▸
          (by change QuotientGroup.mk x ∈ Subgroup.zpowers g; rw [hx]; exact Subgroup.mem_zpowers g)
        rw [show g = 1 from hx ▸ (QuotientGroup.eq_one_iff x).mpr hxM, orderOf_one] at hg_ord
        exact hp.out.ne_one hg_ord.symm
      refine eq_top_iff.mpr fun y _ ↦ ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact (hM.2 K (lt_of_le_of_ne hMK hMK_ne) ▸ Subgroup.mem_top x : x ∈ K)
    have : IsCyclic (G ⧸ M) := ⟨g, fun y ↦ Subgroup.mem_zpowers_iff.mp (hgen_top ▸ trivial)⟩
    refine ⟨fun x y ↦ (QuotientGroup.eq_one_iff _).mp ?_,
      fun x ↦ (QuotientGroup.eq_one_iff _).mp ?_⟩
    · change (QuotientGroup.mk x : G ⧸ M) * QuotientGroup.mk y *
        (QuotientGroup.mk x)⁻¹ * (QuotientGroup.mk y)⁻¹ = 1
      rw [(IsCyclic.commGroup (α := G ⧸ M)).mul_comm (QuotientGroup.mk x) (QuotientGroup.mk y)]
      group
    · obtain ⟨n, hn⟩ :=
        Subgroup.mem_zpowers_iff.mp (hgen_top ▸ Subgroup.mem_top (QuotientGroup.mk x))
      change (QuotientGroup.mk x : G ⧸ M) ^ p = 1
      rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hg_ord, pow_orderOf_eq_one, one_zpow]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩ <;>
    simp only [frattini, Order.radical, Subgroup.mem_iInf] <;> intro M hM
  · exact (hco M hM).1 x y
  · exact (hco M hM).2 x

/-- In a finite group `G`, if `H` is maximal proper and `N ⊴ G` with `¬ N ≤ H`,
then `Φ(N) ≤ (N ⊓ H).subgroupOf N`. (Kuhlmann, Lemma 13.23) -/
theorem frattini_le_subgroupOf_inf_of_isCoatom [Finite G]
    {H N : Subgroup G} [hNnorm : N.Normal] (hH : IsCoatom H) (hNH : ¬ N ≤ H) :
    frattini N ≤ (N ⊓ H).subgroupOf N := by
  let Φ : Subgroup G := (frattini N).map N.subtype; let E : Subgroup G := (N ⊓ H) ⊔ Φ
  have hΦ_conj : ∀ g : G, ∀ x ∈ Φ, g * x * g⁻¹ ∈ Φ := by
    rintro g _ ⟨n, hn, rfl⟩
    let c : N ≃* N :=
      { toFun := fun y ↦ ⟨g * y.1 * g⁻¹, hNnorm.conj_mem y.1 y.2 g⟩
        invFun := fun y ↦ ⟨g⁻¹ * y.1 * g, by simpa using hNnorm.conj_mem y.1 y.2 g⁻¹⟩
        left_inv := fun _ ↦ Subtype.ext (by group), right_inv := fun _ ↦ Subtype.ext (by group)
        map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
    exact ⟨c n, ((Subgroup.characteristic_iff_map_eq.mp (frattini_characteristic (G := N))) c) ▸
      ⟨n, hn, rfl⟩, rfl⟩
  have hE_conj : ∀ h ∈ H, ∀ e ∈ E, h * e * h⁻¹ ∈ E := fun h hh e he ↦
    (sup_le (fun x hx ↦ (le_sup_left : N ⊓ H ≤ E)
        ⟨hNnorm.conj_mem x hx.1 h, H.mul_mem (H.mul_mem hh hx.2) (H.inv_mem hh)⟩)
      (fun x hx ↦ (le_sup_right : Φ ≤ E) (hΦ_conj h x hx)) :
      E ≤ E.comap (MulAut.conj h).toMonoidHom) he
  rcases eq_inf_or_eq_of_isCoatom_of_conj_mem hH le_sup_left
      (sup_le inf_le_left (Subgroup.map_subtype_le _)) hE_conj with hEq | hEq
  · exact fun n hn ↦ hEq ▸ le_sup_right (a := N ⊓ H) (b := Φ) ⟨n, hn, rfl⟩
  · exfalso
    have htop : (N ⊓ H).subgroupOf N ⊔ frattini N = ⊤ := eq_top_iff.mpr fun n _ ↦ by
      have hnE : (n : G) ∈ E := by dsimp only [E]; rw [hEq]; exact n.2
      have hmap : E = ((N ⊓ H).subgroupOf N ⊔ frattini N).map N.subtype := by
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le inf_le_left]
      obtain ⟨m, hm, hmn⟩ := hmap ▸ hnE; exact Subtype.ext hmn ▸ hm
    exact hNH fun n hn ↦ (frattini_nongenerating htop ▸ Subgroup.mem_top (⟨n, hn⟩ : N)).2

/-- Finite-group helper (for **Kuhlmann, §13.6, Lemma 13.23**): `N ⊓ H` is normal in `G`. -/
theorem normal_inf_of_isCoatom_of_isPGroup [Finite G] [Fact p.Prime]
    {H N : Subgroup G} [hNnorm : N.Normal] (hH : IsCoatom H) (hN : IsPGroup p N)
    (hNH : ¬ N ≤ H) : (N ⊓ H).Normal := by
  have hΦ := frattini_le_subgroupOf_inf_of_isCoatom hH hNH
  have hcomm := (commutator_and_pow_mem_frattini_of_isPGroup hN).1
  have hNconj : ∀ a b : N, b ∈ (N ⊓ H).subgroupOf N → a * b * a⁻¹ ∈ (N ⊓ H).subgroupOf N :=
    fun a b hb ↦ by simpa [mul_assoc] using ((N ⊓ H).subgroupOf N).mul_mem (hΦ (hcomm a b)) hb
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← sup_eq_top_of_isCoatom_of_not_le hH hNH]
  refine sup_le (fun h hh x ↦ ?_) (fun n hn x ↦ ?_)
  · change x ∈ N ⊓ H ↔ h * x * h⁻¹ ∈ N ⊓ H
    exact ⟨fun ⟨hxN, hxH⟩ ↦ ⟨hNnorm.conj_mem x hxN h, H.mul_mem (H.mul_mem hh hxH) (H.inv_mem hh)⟩,
      fun ⟨hxN, hxH⟩ ↦ ⟨by simpa [mul_assoc] using hNnorm.conj_mem _ hxN h⁻¹,
        by simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem hh) hxH) hh⟩⟩
  · change x ∈ N ⊓ H ↔ n * x * n⁻¹ ∈ N ⊓ H
    exact ⟨fun ⟨hxN, hxH⟩ ↦ hNconj ⟨n, hn⟩ ⟨x, hxN⟩ ⟨hxN, hxH⟩, fun ⟨hxN, hxH⟩ ↦ by
      have hxN' : x ∈ N := by simpa [mul_assoc] using hNnorm.conj_mem _ hxN n⁻¹
      have heq : (⟨n⁻¹, N.inv_mem hn⟩ : N) * ⟨n * x * n⁻¹, hxN⟩ * (⟨n⁻¹, N.inv_mem hn⟩ : N)⁻¹ =
          ⟨x, hxN'⟩ := Subtype.ext (by simp [mul_assoc])
      exact (heq ▸ hNconj ⟨n⁻¹, N.inv_mem hn⟩ ⟨n * x * n⁻¹, hxN⟩ ⟨hxN, hxH⟩ :
        (⟨x, hxN'⟩ : N) ∈ (N ⊓ H).subgroupOf N)⟩

/-- Finite-group helper (for **Kuhlmann, §13.6, Lemma 13.23**): `N ⧸ (N ⊓ H).subgroupOf N` is
elementary abelian of exponent `p`. -/
theorem isMulCommutative_and_pow_quotient_inf_of_isCoatom_of_isPGroup [Finite G] [Fact p.Prime]
    {H N : Subgroup G} [N.Normal] [(N ⊓ H).Normal] (hH : IsCoatom H) (hN : IsPGroup p N)
    (hNH : ¬ N ≤ H) :
    IsMulCommutative (N ⧸ (N ⊓ H).subgroupOf N) ∧
      ∀ x : N ⧸ (N ⊓ H).subgroupOf N, x ^ p = 1 := by
  have hΦ := frattini_le_subgroupOf_inf_of_isCoatom hH hNH
  obtain ⟨hcomm, hpow⟩ := commutator_and_pow_mem_frattini_of_isPGroup hN
  refine ⟨⟨⟨fun a b ↦ ?_⟩⟩, fun q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    simpa [mul_assoc] using hΦ (hcomm y⁻¹ x⁻¹)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hΦ (hpow x)

/-- Helper for Kuhlmann Lemma 13.23. -/
theorem not_exists_normal_between_inf_of_isCoatom {H N : Subgroup G} (hH : IsCoatom H) :
    ¬ ∃ E : Subgroup G, E.Normal ∧ N ⊓ H < E ∧ E < N := by
  rintro ⟨E, hEnorm, hDE, hEN⟩
  rcases eq_inf_or_eq_of_isCoatom_of_conj_mem hH hDE.le hEN.le
    (fun h _ e he ↦ hEnorm.conj_mem e he h) with rfl | rfl <;> simp_all

end FiniteGroupHelper

section Lemma1323

instance {G : Type*} [Group G] [TopologicalSpace G] : Top (ClosedSubgroup G) :=
  ⟨⟨⊤, isClosed_univ⟩⟩

instance {G : Type*} [Group G] [TopologicalSpace G] : OrderTop (ClosedSubgroup G) where
  le_top _ _ _ := trivial

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {p : ℕ}

private theorem exists_openNormalSubgroup_not_mem_sup (E : ClosedSubgroup G) {x : G} (hx : x ∉ E) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ x ∉ E.toSubgroup ⊔ U := by
  let O : Set G := (fun g ↦ x * g) ⁻¹' (E : Set G)ᶜ
  have hO : IsOpen O := E.isClosed'.isOpen_compl.preimage (continuous_const_mul x)
  have h1 : (1 : G) ∈ O := by change x * 1 ∉ (E : Set G); rwa [mul_one]
  choose W hWclop h1W hyW using fun y (hy : y ∈ Oᶜ) ↦
    exists_isClopen_of_totally_separated (fun (h : (1 : G) = y) ↦ hy (h ▸ h1))
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover
    (fun y : {x // x ∈ Oᶜ} ↦ (W y.1 y.2)ᶜ) (fun y ↦ (hWclop y.1 y.2).isClosed.isOpen_compl)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW y hy⟩)
  have hW₀_sub : (⋂ y ∈ t, W y.1 y.2) ⊆ O := fun g hg ↦ by
    by_contra hgO
    obtain ⟨y, hy, hgy⟩ := by simpa only [Set.mem_iUnion, Set.mem_compl_iff] using ht hgO
    exact hgy (Set.mem_iInter₂.mp hg y hy)
  obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one
    (isClopen_biInter_finset fun (y : {x // x ∈ Oᶜ}) _ ↦ hWclop y.1 y.2)
    (Set.mem_iInter₂.mpr fun (y : {x // x ∈ Oᶜ}) _ ↦ h1W y.1 y.2)
  have : DiscreteTopology (G ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
  have : Finite (G ⧸ V.toSubgroup) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : V.toSubgroup.normalCore.FiniteIndex := V.toSubgroup.finiteIndex_normalCore
  refine ⟨V.toSubgroup.normalCore, Subgroup.normalCore_normal _,
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (Subgroup.normalCore_isClosed _ V.isClosed),
    fun hxsup ↦ ?_⟩
  obtain ⟨e, he, u, hu, hxu⟩ := Set.mem_mul.mp (by
    rwa [← Subgroup.mul_normal E.toSubgroup V.toSubgroup.normalCore] :
      x ∈ (E.toSubgroup : Set G) * _)
  have : x * u⁻¹ = e := by rw [← hxu, mul_inv_cancel_right]
  exact hW₀_sub (hV (Subgroup.normalCore_le V.toSubgroup (V.toSubgroup.normalCore.inv_mem hu)))
    (by change x * u⁻¹ ∈ (E : Set G); rw [this]; exact he)

/-- **Kuhlmann, §13.6, Lemma 13.23** (openness): every maximal proper closed subgroup `H` of a
profinite group `G` contains an open normal subgroup `U`, and in particular is open in `G`. -/
theorem exists_openNormalSubgroup_le_of_isCoatom {H : ClosedSubgroup G} (hH : IsCoatom H) :
    ∃ U : Subgroup G, U.Normal ∧ IsOpen (U : Set G) ∧ U ≤ H.toSubgroup := by
  obtain ⟨x, hx⟩ : ∃ x : G, x ∉ H := by
    by_contra h; push Not at h
    exact hH.1 (ClosedSubgroup.toSubgroup_injective (eq_top_iff.mpr fun g _ ↦ h g))
  obtain ⟨U, hUnorm, hUopen, hxHU⟩ := exists_openNormalSubgroup_not_mem_sup H hx
  let HU : ClosedSubgroup G :=
    ⟨H.toSubgroup ⊔ U, OpenSubgroup.isClosed ⟨_, Subgroup.isOpen_mono le_sup_right hUopen⟩⟩
  have hEq : H = HU :=
    (eq_or_lt_of_le (fun h hh ↦ (le_sup_left : H.toSubgroup ≤ _) hh)).resolve_right
      fun hlt ↦ hxHU (by change x ∈ HU.toSubgroup; rw [hH.2 HU hlt]; trivial)
  exact ⟨U, hUnorm, hUopen, (congrArg ClosedSubgroup.toSubgroup hEq) ▸ le_sup_right⟩

/-- Helper for Kuhlmann Lemma 13.23. -/
theorem isOpen_of_isCoatom_closedSubgroup {H : ClosedSubgroup G} (hH : IsCoatom H) :
    IsOpen (H : Set G) :=
  let ⟨_, _, hUopen, hUH⟩ := exists_openNormalSubgroup_le_of_isCoatom hH
  Subgroup.isOpen_mono hUH hUopen

omit [TotallyDisconnectedSpace G] in
private theorem finite_quotient_setup [Fact p.Prime] {H N : ClosedSubgroup G}
    [hNnorm : N.toSubgroup.Normal] (hH : IsCoatom H) (hN : IsProPGroup p N) (hNH : ¬ N ≤ H)
    {U : Subgroup G} [U.Normal] (hUopen : IsOpen (U : Set G)) (hUH : U ≤ H.toSubgroup) :
    let π := QuotientGroup.mk' U
    Finite (G ⧸ U) ∧ IsCoatom (H.toSubgroup.map π) ∧ (N.toSubgroup.map π).Normal ∧
      IsPGroup p (N.toSubgroup.map π) ∧ ¬ N.toSubgroup.map π ≤ H.toSubgroup.map π := by
  let π := QuotientGroup.mk' U; have hπ : Function.Surjective π := QuotientGroup.mk'_surjective U
  have hfin : Finite (G ⧸ U) := by
    have : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology hUopen
    exact Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have hHcomap : (H.toSubgroup.map π).comap π = H.toSubgroup := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hUH]
  have hHbar : IsCoatom (H.toSubgroup.map π) := by
    refine ⟨fun htop ↦ hH.1 (ClosedSubgroup.toSubgroup_injective ?_), fun K hK ↦ ?_⟩
    · change H.toSubgroup = ⊤; rw [← hHcomap, htop, Subgroup.comap_top]
    · have hUKc : U ≤ K.comap π := fun u hu ↦ by
        change QuotientGroup.mk u ∈ K; rw [(QuotientGroup.eq_one_iff u).mpr hu]; exact K.one_mem
      let Kcl : ClosedSubgroup G :=
        ⟨K.comap π, OpenSubgroup.isClosed ⟨_, Subgroup.isOpen_mono hUKc hUopen⟩⟩
      have hHKcl : H < Kcl := lt_of_le_of_ne (fun h hh ↦ hK.le ⟨h, hh, rfl⟩) fun heq ↦ hK.ne <| by
        have hEq : H.toSubgroup = K.comap π := congrArg ClosedSubgroup.toSubgroup heq
        rw [← Subgroup.map_comap_eq_self_of_surjective hπ K, ← hEq]
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ K]
      change Kcl.toSubgroup.map π = ⊤
      rw [hH.2 Kcl hHKcl]; exact Subgroup.map_top_of_surjective π hπ
  have hNbar_p : IsPGroup p (N.toSubgroup.map π) := by
    let UN : Subgroup N := U.subgroupOf N.toSubgroup
    have : UN.Normal := Subgroup.Normal.subgroupOf (inferInstance : U.Normal) N.toSubgroup
    let φ : N ⧸ UN →* N.toSubgroup.map π := QuotientGroup.lift UN
      ((π.comp N.toSubgroup.subtype).codRestrict _ fun n ↦ ⟨n.1, n.2, rfl⟩)
      fun n hn ↦ Subtype.ext ((QuotientGroup.eq_one_iff n.1).mpr hn)
    exact (hN UN (hUopen.preimage continuous_subtype_val)).of_surjective φ
      fun ⟨_, n, hn, hy⟩ ↦ ⟨QuotientGroup.mk ⟨n, hn⟩, Subtype.ext hy⟩
  exact ⟨hfin, hHbar, Subgroup.Normal.map hNnorm π hπ, hNbar_p, fun hle ↦ hNH fun n hn ↦ by
    have : n ∈ (H.toSubgroup.map π).comap π := hle ⟨n, hn, rfl⟩; rwa [hHcomap] at this⟩

/-- **Kuhlmann, §13.6, Lemma 13.23** (normality of `D = N ⊓ H`): `N ⊓ H` is normal in `G`. -/
theorem normal_inf_of_isCoatom_of_isProPGroup [Fact p.Prime] {H N : ClosedSubgroup G}
    [hNnorm : N.toSubgroup.Normal] (hH : IsCoatom H) (hN : IsProPGroup p N) (hNH : ¬ N ≤ H) :
    (N ⊓ H).toSubgroup.Normal := by
  obtain ⟨U, _, hUopen, hUH⟩ := exists_openNormalSubgroup_le_of_isCoatom hH
  obtain ⟨_, hHbar, _, hNbar_p, hNbar_not_le⟩ := finite_quotient_setup hH hN hNH hUopen hUH
  let π := QuotientGroup.mk' U
  have hDbar := normal_inf_of_isCoatom_of_isPGroup hHbar hNbar_p hNbar_not_le
  have hHcomap : (H.toSubgroup.map π).comap π = H.toSubgroup := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hUH]
  refine ⟨fun d hd g ↦ ⟨hNnorm.conj_mem d hd.1 g, hHcomap ▸ ?_⟩⟩
  change π (g * d * g⁻¹) ∈ H.toSubgroup.map π; rw [map_mul, map_mul, map_inv]
  exact (hDbar.conj_mem (π d) ⟨⟨d, hd.1, rfl⟩, ⟨d, hd.2, rfl⟩⟩ (π g)).2

/-- **Kuhlmann, §13.6, Lemma 13.23** (structure of `N / (N ⊓ H)`): `N ⊓ H` is open in `N`, and
`N ⧸ (N ⊓ H).subgroupOf N` is a finite elementary abelian `p`-group. -/
theorem structure_quotient_inf_of_isCoatom_of_isProPGroup [Fact p.Prime] {H N : ClosedSubgroup G}
    [N.toSubgroup.Normal] [(N ⊓ H).toSubgroup.Normal]
    (hH : IsCoatom H) (hN : IsProPGroup p N) (hNH : ¬ N ≤ H) :
    IsOpen ((N ⊓ H).toSubgroup.subgroupOf N.toSubgroup : Set N.toSubgroup) ∧
      Finite (N.toSubgroup ⧸ (N ⊓ H).toSubgroup.subgroupOf N.toSubgroup) ∧
      IsMulCommutative (N.toSubgroup ⧸ (N ⊓ H).toSubgroup.subgroupOf N.toSubgroup) ∧
      ∀ x : N.toSubgroup ⧸ (N ⊓ H).toSubgroup.subgroupOf N.toSubgroup, x ^ p = 1 := by
  obtain ⟨U, _, hUopen, hUH⟩ := exists_openNormalSubgroup_le_of_isCoatom hH
  obtain ⟨_, hHbar, _, hNbar_p, hNbar_not_le⟩ := finite_quotient_setup hH hN hNH hUopen hUH
  let π := QuotientGroup.mk' U; let Nbar := N.toSubgroup.map π; let Hbar := H.toSubgroup.map π
  have : (Nbar ⊓ Hbar).Normal := normal_inf_of_isCoatom_of_isPGroup hHbar hNbar_p hNbar_not_le
  have hHcomap : Hbar.comap π = H.toSubgroup := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hUH]
  let ψ : N.toSubgroup →* Nbar ⧸ (Nbar ⊓ Hbar).subgroupOf Nbar :=
    (QuotientGroup.mk' _).comp
      ((π.comp N.toSubgroup.subtype).codRestrict Nbar fun n ↦ ⟨n.1, n.2, rfl⟩)
  have hψ_ker : ψ.ker = (N ⊓ H).toSubgroup.subgroupOf N.toSubgroup := by
    ext n; simp only [MonoidHom.mem_ker, ψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    change (π n.1 ∈ Nbar ∧ π n.1 ∈ Hbar) ↔ n.1 ∈ N.toSubgroup ∧ n.1 ∈ H.toSubgroup
    have h1 : π n.1 ∈ Hbar ↔ n.1 ∈ H.toSubgroup := by change n.1 ∈ Hbar.comap π ↔ _; rw [hHcomap]
    simp [h1, show π n.1 ∈ Nbar from ⟨n.1, n.2, rfl⟩]
  let e := (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ fun q ↦ by
      obtain ⟨⟨_, n, hn, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨⟨n, hn⟩, rfl⟩)
  obtain ⟨hcomm, hpow⟩ :=
    isMulCommutative_and_pow_quotient_inf_of_isCoatom_of_isPGroup hHbar hNbar_p hNbar_not_le
  exact ⟨Subgroup.isOpen_mono (H₁ := U.subgroupOf N.toSubgroup) (fun n hn ↦ ⟨n.2, hUH hn⟩)
      (hUopen.preimage continuous_subtype_val), Finite.of_equiv _ e.symm.toEquiv,
    ⟨⟨fun a b ↦ e.injective (by rw [map_mul, map_mul, hcomm.is_comm.comm])⟩⟩,
    fun x ↦ e.injective (by rw [map_pow, map_one, hpow])⟩

/-- **Kuhlmann, §13.6, Lemma 13.23** (irreducibility): no closed normal subgroup lies strictly
between `N ⊓ H` and `N`. -/
theorem not_exists_closedNormal_between_inf_of_isCoatom [Fact p.Prime] {H N : ClosedSubgroup G}
    [N.toSubgroup.Normal] (hH : IsCoatom H) (hN : IsProPGroup p N) (hNH : ¬ N ≤ H) :
    ¬ ∃ E : ClosedSubgroup G, E.toSubgroup.Normal ∧ N ⊓ H < E ∧ E < N := by
  rintro ⟨E, hEnorm, hDE, hEN⟩
  obtain ⟨U, _, hUopen, hUH⟩ := exists_openNormalSubgroup_le_of_isCoatom hH
  obtain ⟨x, hxN, hxE⟩ : ∃ x ∈ N, x ∉ E := by
    by_contra h; push Not at h; exact hEN.ne (le_antisymm hEN.le h)
  obtain ⟨U', _, hU'open, hxEU'⟩ := exists_openNormalSubgroup_not_mem_sup E hxE
  let U₁ : Subgroup G := U ⊓ U'; have : U₁.Normal := Subgroup.normal_inf_normal U U'
  have hU₁H : U₁ ≤ H.toSubgroup := inf_le_left.trans hUH
  obtain ⟨_, hHbar, _, _, _⟩ := finite_quotient_setup hH hN hNH (hUopen.inter hU'open) hU₁H
  let π := QuotientGroup.mk' U₁; let Ebar := E.toSubgroup.map π
  have hHcomap : (H.toSubgroup.map π).comap π = H.toSubgroup := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hU₁H]
  refine not_exists_normal_between_inf_of_isCoatom hHbar
    ⟨Ebar, Subgroup.Normal.map hEnorm π (QuotientGroup.mk'_surjective U₁),
      lt_of_le_of_ne (by rintro _ ⟨⟨n, hn, rfl⟩, hyH⟩; exact ⟨n, hDE.le ⟨hn, hHcomap ▸ hyH⟩, rfl⟩)
        (fun heq ↦ by
          obtain ⟨e, heE, heD⟩ : ∃ e ∈ E, e ∉ N ⊓ H := by
            by_contra h; push Not at h; exact hDE.ne (le_antisymm hDE.le h)
          have heEbar : π e ∈ Ebar := ⟨e, heE, rfl⟩
          exact heD ⟨hEN.le heE, hHcomap ▸ (heq ▸ heEbar).2⟩),
      lt_of_le_of_ne (Subgroup.map_mono hEN.le) (fun heq ↦ by
        obtain ⟨e, heE, hxe⟩ : π x ∈ Ebar := heq ▸ ⟨x, hxN, rfl⟩
        have hmem : e⁻¹ * x ∈ U₁ := (QuotientGroup.eq).mp hxe
        exact hxEU' (by
          rw [show x = e * (e⁻¹ * x) by group]
          exact (E.toSubgroup ⊔ U').mul_mem
            ((le_sup_left : E.toSubgroup ≤ _) heE) ((le_sup_right : U' ≤ _) hmem.2)))⟩

end Lemma1323

end ValuativeRel
