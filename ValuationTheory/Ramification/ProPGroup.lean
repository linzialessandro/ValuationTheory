/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.PGroup

/-!
# `p'`-groups, relative `p'`-divisible closures, and pro-`p` / pro-`p'` Galois groups

This file introduces the group-theoretic predicates used throughout ramification theory
(**Kuhlmann, §7.5 and §7.7**):

* `ValuativeRel.IsPPrimeGroup p G` : every element of `G` has finite order coprime to `p`
  (equivalently `Nat.Coprime (Nat.card G) p` when `G` is finite; when `p = 1` this is torsion).
* `ValuativeRel.pPrimeDivisibleClosure p H` : for a subgroup `H` of a commutative group `G`, the
  relative `p'`-divisible closure `{g : G | ∃ n > 0, Nat.Coprime n p ∧ g ^ n ∈ H}`
  (**Kuhlmann, §7.5, p. 181**).
* `ValuativeRel.IsProPGroup p G` : every quotient of a topological group `G` by an open normal
  subgroup is a `p`-group (`IsPGroup p (G ⧸ N)`).
* `ValuativeRel.IsProPPrimeGroup p G` : every quotient of a topological group `G` by an open normal
  subgroup is a `p'`-group (`IsPPrimeGroup p (G ⧸ N)`).
* Characterizations for Galois groups with the Krull topology:
  `ValuativeRel.isProPGroup_gal_iff_forall_finiteGalois` and
  `ValuativeRel.isProPPrimeGroup_gal_iff_forall_finiteGalois`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5 (p. 180–181).
-/

@[expose] public section

open scoped Pointwise

namespace ValuativeRel

section PPrimeGroup

/-- A group `G` is a `p'`-group if every element has a positive power coprime to `p` equal to `1`
(equivalently, every element has finite order coprime to `p`; for `p = 1`, this means torsion). -/
def IsPPrimeGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ g ^ n = 1

theorem isPPrimeGroup_iff_isOfFinOrder_and_coprime {p : ℕ} {G : Type*} [Group G] :
    IsPPrimeGroup p G ↔ ∀ g : G, IsOfFinOrder g ∧ Nat.Coprime (orderOf g) p := by
  constructor
  · intro h g
    obtain ⟨n, hn_pos, hcop, hpow⟩ := h g
    have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hpow⟩
    have hdvd : orderOf g ∣ n := orderOf_dvd_of_pow_eq_one hpow
    exact ⟨hfin, hcop.coprime_dvd_left hdvd⟩
  · intro h g
    obtain ⟨hfin, hcop⟩ := h g
    exact ⟨orderOf g, hfin.orderOf_pos, hcop, pow_orderOf_eq_one g⟩

theorem IsPPrimeGroup.of_subsingleton {p : ℕ} {G : Type*} [Group G] [Subsingleton G] :
    IsPPrimeGroup p G :=
  fun _ ↦ ⟨1, Nat.one_pos, Nat.coprime_one_left p, Subsingleton.elim _ _⟩

theorem isPPrimeGroup_one_iff {G : Type*} [Group G] :
    IsPPrimeGroup 1 G ↔ ∀ g : G, IsOfFinOrder g := by
  rw [isPPrimeGroup_iff_isOfFinOrder_and_coprime]
  simp

theorem IsPPrimeGroup.of_injective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hH : IsPPrimeGroup p H) {φ : G →* H} (hφ : Function.Injective φ) :
    IsPPrimeGroup p G := fun g ↦ by
  obtain ⟨n, hn, hcop, hpow⟩ := hH (φ g)
  refine ⟨n, hn, hcop, hφ ?_⟩
  rw [map_pow, map_one, hpow]

theorem IsPPrimeGroup.to_subgroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsPPrimeGroup p G) (H : Subgroup G) : IsPPrimeGroup p H :=
  hG.of_injective H.subtype_injective

theorem IsPPrimeGroup.of_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPPrimeGroup p G) {φ : G →* H} (hφ : Function.Surjective φ) :
    IsPPrimeGroup p H := fun y ↦ by
  obtain ⟨x, rfl⟩ := hφ y
  obtain ⟨n, hn, hcop, hpow⟩ := hG x
  exact ⟨n, hn, hcop, by rw [← map_pow, hpow, map_one]⟩

theorem IsPPrimeGroup.to_quotient {p : ℕ} {G : Type*} [Group G]
    (hG : IsPPrimeGroup p G) (N : Subgroup G) [N.Normal] : IsPPrimeGroup p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk'_surjective N)

theorem IsPPrimeGroup.of_equiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPPrimeGroup p G) (e : G ≃* H) : IsPPrimeGroup p H :=
  hG.of_surjective (φ := e.toMonoidHom) e.surjective

theorem isPPrimeGroup_iff_coprime_card {p : ℕ} {G : Type*} [Group G] [Finite G] :
    IsPPrimeGroup p G ↔ Nat.Coprime (Nat.card G) p := by
  constructor
  · intro h
    by_contra hncop
    have hgcd_gt : 1 < Nat.gcd (Nat.card G) p := by
      have hne : Nat.gcd (Nat.card G) p ≠ 1 := hncop
      have hpos : 0 < Nat.gcd (Nat.card G) p := by
        refine Nat.gcd_pos_of_pos_left p ?_
        have := Fintype.ofFinite G
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos
      omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hgcd_gt.ne'
    have hq_G : q ∣ Nat.card G := hq_dvd.trans (Nat.gcd_dvd_left _ _)
    have hq_p : q ∣ p := hq_dvd.trans (Nat.gcd_dvd_right _ _)
    have := Fintype.ofFinite G
    have : Fact q.Prime := ⟨hq_prime⟩
    rw [Nat.card_eq_fintype_card] at hq_G
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card q hq_G
    have hcop := (isPPrimeGroup_iff_isOfFinOrder_and_coprime.mp h g).2
    rw [hg] at hcop
    exact hq_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq_p)
  · intro hcop g
    have := Fintype.ofFinite G
    refine ⟨Nat.card G, ?_, hcop, ?_⟩
    · rw [Nat.card_eq_fintype_card]
      exact Fintype.card_pos
    · rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one

theorem subsingleton_of_isPGroup_of_isPPrimeGroup {p : ℕ} {G : Type*} [Group G]
    (hp : IsPGroup p G) (hp' : IsPPrimeGroup p G) : Subsingleton G := by
  refine ⟨fun a b ↦ ?_⟩
  suffices h : a * b⁻¹ = 1 from mul_inv_eq_one.mp h
  obtain ⟨k, hk⟩ := hp (a * b⁻¹)
  obtain ⟨n, _, hcop, hn⟩ := hp' (a * b⁻¹)
  have hcop_pow : Nat.Coprime (p ^ k) n := hcop.symm.pow_left k
  have hdvd1 : orderOf (a * b⁻¹) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  have hdvd2 : orderOf (a * b⁻¹) ∣ n := orderOf_dvd_of_pow_eq_one hn
  have hord : orderOf (a * b⁻¹) = 1 :=
    Nat.eq_one_of_dvd_one (hcop_pow.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)
  exact orderOf_eq_one_iff.mp hord

theorem isPGroup_quotient_of_tower {p : ℕ} {G : Type*} [CommGroup G]
    {H K : Subgroup G}
    (h1 : IsPGroup p (K ⧸ H.subgroupOf K)) (h2 : IsPGroup p (G ⧸ K)) :
    IsPGroup p (G ⧸ H) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨k₂, hk₂⟩ := h2 (QuotientGroup.mk g)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk₂
  obtain ⟨k₁, hk₁⟩ := h1 (QuotientGroup.mk ⟨g ^ p ^ k₂, hk₂⟩)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hk₁
  refine ⟨k₂ + k₁, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
  exact hk₁

end PPrimeGroup

section DivisibleClosure

/-- The relative `p'`-divisible closure of a subgroup `H` in a commutative group `G`:
`{g : G | ∃ n > 0, Nat.Coprime n p ∧ g ^ n ∈ H}`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, p. 181). -/
def pPrimeDivisibleClosure (p : ℕ) {G : Type*} [CommGroup G] (H : Subgroup G) : Subgroup G where
  carrier := {g | ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ g ^ n ∈ H}
  one_mem' := ⟨1, Nat.one_pos, Nat.coprime_one_left p, by simp⟩
  mul_mem' := by
    rintro a b ⟨n, hn_pos, hn_cop, ha⟩ ⟨m, hm_pos, hm_cop, hb⟩
    refine ⟨n * m, Nat.mul_pos hn_pos hm_pos, hn_cop.mul_left hm_cop, ?_⟩
    rw [mul_pow, pow_mul, mul_comm n m, pow_mul]
    exact H.mul_mem (H.pow_mem ha m) (H.pow_mem hb n)
  inv_mem' := by
    rintro a ⟨n, hn_pos, hn_cop, ha⟩
    exact ⟨n, hn_pos, hn_cop, by rw [inv_pow]; exact H.inv_mem ha⟩

theorem mem_pPrimeDivisibleClosure {p : ℕ} {G : Type*} [CommGroup G] {H : Subgroup G} {g : G} :
    g ∈ pPrimeDivisibleClosure p H ↔ ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ g ^ n ∈ H :=
  Iff.rfl

theorem le_pPrimeDivisibleClosure (p : ℕ) {G : Type*} [CommGroup G] (H : Subgroup G) :
    H ≤ pPrimeDivisibleClosure p H :=
  fun g hg ↦ ⟨1, Nat.one_pos, Nat.coprime_one_left p, by simpa using hg⟩

theorem isPPrimeGroup_pPrimeDivisibleClosure_quotient (p : ℕ) {G : Type*} [CommGroup G]
    (H : Subgroup G) :
    IsPPrimeGroup p (pPrimeDivisibleClosure p H ⧸ H.subgroupOf (pPrimeDivisibleClosure p H)) := by
  intro q
  obtain ⟨⟨g, n, hn_pos, hn_cop, hgn⟩, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨n, hn_pos, hn_cop, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact hgn

theorem pPrimeDivisibleClosure_le_of_isPGroup_quotient {p : ℕ} {G : Type*} [CommGroup G]
    {H K : Subgroup G} (hHK : H ≤ K) (hGK : IsPGroup p (G ⧸ K)) :
    pPrimeDivisibleClosure p H ≤ K := by
  rintro g ⟨n, _, hn_cop, hgn⟩
  obtain ⟨k, hk⟩ := hGK (QuotientGroup.mk g)
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
  have hgnK : g ^ n ∈ K := hHK hgn
  have hcop : Nat.Coprime (p ^ k) n := hn_cop.symm.pow_left k
  let q : G ⧸ K := QuotientGroup.mk g
  have hq1 : q ^ p ^ k = 1 := by
    change QuotientGroup.mk g ^ p ^ k = 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hk
  have hq2 : q ^ n = 1 := by
    change QuotientGroup.mk g ^ n = 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hgnK
  have hord : orderOf q = 1 :=
    Nat.eq_one_of_dvd_one
      (hcop.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hq1) (orderOf_dvd_of_pow_eq_one hq2))
  exact (QuotientGroup.eq_one_iff g).mp (orderOf_eq_one_iff.mp hord)

theorem eq_pPrimeDivisibleClosure_of_isPPrimeGroup_of_isPGroup {p : ℕ} {G : Type*} [CommGroup G]
    {H K : Subgroup G} (hHK : H ≤ K)
    (hK : IsPPrimeGroup p (K ⧸ H.subgroupOf K)) (hGK : IsPGroup p (G ⧸ K)) :
    K = pPrimeDivisibleClosure p H := by
  apply le_antisymm
  · intro g hg
    obtain ⟨n, hn_pos, hn_cop, hpow⟩ := hK (QuotientGroup.mk ⟨g, hg⟩)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hpow
    exact ⟨n, hn_pos, hn_cop, hpow⟩
  · exact pPrimeDivisibleClosure_le_of_isPGroup_quotient hHK hGK

end DivisibleClosure

section ProPGroup

/-- A topological group `G` is a pro-`p`-group if every quotient by an open normal subgroup is a
`p`-group (`IsPGroup p (G ⧸ N)`). For finite discrete groups this coincides with `IsPGroup p G`;
for Galois groups with the Krull topology it means every finite Galois quotient is a `p`-group. -/
def IsProPGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPGroup p (G ⧸ N)

/-- A topological group `G` is a pro-`p'`-group if every quotient by an open normal subgroup is a
`p'`-group (`IsPPrimeGroup p (G ⧸ N)`). For finite discrete groups this coincides with
`Nat.Coprime (Nat.card G) p`. -/
def IsProPPrimeGroup (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], IsOpen (N : Set G) → IsPPrimeGroup p (G ⧸ N)

theorem IsProPGroup.of_isPGroup {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsPGroup p G) : IsProPGroup p G :=
  fun N _ _ ↦ hG.to_quotient N

theorem isProPGroup_iff_isPGroup {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProPGroup p G ↔ IsPGroup p G := by
  refine ⟨fun h ↦ ?_, IsProPGroup.of_isPGroup⟩
  have hbot : IsPGroup p (G ⧸ (⊥ : Subgroup G)) := h ⊥ (isOpen_discrete _)
  exact hbot.of_equiv QuotientGroup.quotientBot

theorem IsProPPrimeGroup.of_isPPrimeGroup {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsPPrimeGroup p G) : IsProPPrimeGroup p G :=
  fun N _ _ ↦ hG.to_quotient N

theorem isProPPrimeGroup_iff_isPPrimeGroup {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsProPPrimeGroup p G ↔ IsPPrimeGroup p G := by
  refine ⟨fun h ↦ ?_, IsProPPrimeGroup.of_isPPrimeGroup⟩
  have hbot : IsPPrimeGroup p (G ⧸ (⊥ : Subgroup G)) := h ⊥ (isOpen_discrete _)
  exact hbot.of_equiv QuotientGroup.quotientBot

theorem isProPPrimeGroup_iff_coprime_card {p : ℕ} {G : Type*} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] :
    IsProPPrimeGroup p G ↔ Nat.Coprime (Nat.card G) p :=
  isProPPrimeGroup_iff_isPPrimeGroup.trans isPPrimeGroup_iff_coprime_card

theorem IsProPGroup.of_continuousMulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hG : IsProPGroup p G) (e : G ≃ₜ* H) : IsProPGroup p H := by
  intro N hN hNopen
  let M : Subgroup G := N.comap e.toMonoidHom
  have : M.Normal := hN.comap e.toMonoidHom
  have hMopen : IsOpen (M : Set G) := hNopen.preimage e.continuous
  have hGM : IsPGroup p (G ⧸ M) := hG M hMopen
  let φ : G ⧸ M →* H ⧸ N :=
    QuotientGroup.lift M ((QuotientGroup.mk' N).comp e.toMonoidHom) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientGroup.mk (e.symm y), ?_⟩
    change QuotientGroup.mk (e (e.symm y)) = QuotientGroup.mk y
    rw [e.apply_symm_apply]
  exact hGM.of_surjective φ hφ_surj

theorem IsProPPrimeGroup.of_continuousMulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hG : IsProPPrimeGroup p G) (e : G ≃ₜ* H) : IsProPPrimeGroup p H := by
  intro N hN hNopen
  let M : Subgroup G := N.comap e.toMonoidHom
  have : M.Normal := hN.comap e.toMonoidHom
  have hMopen : IsOpen (M : Set G) := hNopen.preimage e.continuous
  have hGM : IsPPrimeGroup p (G ⧸ M) := hG M hMopen
  let φ : G ⧸ M →* H ⧸ N :=
    QuotientGroup.lift M ((QuotientGroup.mk' N).comp e.toMonoidHom) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨QuotientGroup.mk (e.symm y), ?_⟩
    change QuotientGroup.mk (e (e.symm y)) = QuotientGroup.mk y
    rw [e.apply_symm_apply]
  exact hGM.of_surjective hφ_surj

theorem IsProPGroup.of_continuous_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hG : IsProPGroup p G) (φ : G →* H) (hcont : Continuous φ) (hsurj : Function.Surjective φ) :
    IsProPGroup p H := by
  intro N hN hNopen
  let M : Subgroup G := N.comap φ
  have : M.Normal := hN.comap φ
  have hMopen : IsOpen (M : Set G) := hNopen.preimage hcont
  have hGM : IsPGroup p (G ⧸ M) := hG M hMopen
  let ψ : G ⧸ M →* H ⧸ N :=
    QuotientGroup.lift M ((QuotientGroup.mk' N).comp φ) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact hGM.of_surjective ψ hψ_surj

theorem IsProPPrimeGroup.of_continuous_surjective {p : ℕ} {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (hG : IsProPPrimeGroup p G) (φ : G →* H) (hcont : Continuous φ)
    (hsurj : Function.Surjective φ) :
    IsProPPrimeGroup p H := by
  intro N hN hNopen
  let M : Subgroup G := N.comap φ
  have : M.Normal := hN.comap φ
  have hMopen : IsOpen (M : Set G) := hNopen.preimage hcont
  have hGM : IsPPrimeGroup p (G ⧸ M) := hG M hMopen
  let ψ : G ⧸ M →* H ⧸ N :=
    QuotientGroup.lift M ((QuotientGroup.mk' N).comp φ) fun x hx ↦
      (QuotientGroup.eq_one_iff _).mpr hx
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact hGM.of_surjective hψ_surj

private theorem isClosed_of_isOpen_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) (hopen : IsOpen (N : Set G)) :
    IsClosed (N : Set G) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨g • (N : Set G), fun x hx hxN ↦ ?_, hopen.smul g, ⟨1, N.one_mem, mul_one g⟩⟩
  obtain ⟨n, hn, rfl⟩ := hx
  exact hg ((N.mul_mem_cancel_right hn).mp hxN)

/-- For a Galois extension `L/K`, `Gal(L/K)` is a pro-`p`-group iff `Gal(E/K)` is a `p`-group for
every finite Galois intermediate field `E` of `L/K`. -/
theorem isProPGroup_gal_iff_forall_finiteGalois {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] {p : ℕ} :
    IsProPGroup p (L ≃ₐ[K] L) ↔
      ∀ E : IntermediateField K L, FiniteDimensional K E → IsGalois K E →
        IsPGroup p (E ≃ₐ[K] E) := by
  constructor
  · intro h E hfin hgal
    have hopen : IsOpen (E.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
      (InfiniteGalois.isOpen_iff_finite E).mpr hfin
    have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).mpr hgal
    have hq : IsPGroup p ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) := h E.fixingSubgroup hopen
    let N : ClosedSubgroup (L ≃ₐ[K] L) :=
      ⟨E.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed E⟩
    have e1 : ((L ≃ₐ[K] L) ⧸ N.1) ≃* (IntermediateField.fixedField N.1 ≃ₐ[K]
        IntermediateField.fixedField N.1) := InfiniteGalois.normalAutEquivQuotient N
    have hfix : IntermediateField.fixedField N.1 = E := InfiniteGalois.fixedField_fixingSubgroup E
    let e2 : (IntermediateField.fixedField N.1 ≃ₐ[K] IntermediateField.fixedField N.1) ≃*
        (E ≃ₐ[K] E) :=
      AlgEquiv.autCongr (IntermediateField.equivOfEq hfix)
    exact (hq.of_equiv e1).of_equiv e2
  · intro h N hnorm hopen
    have hclosed : IsClosed (N : Set (L ≃ₐ[K] L)) := isClosed_of_isOpen_subgroup N hopen
    let Nc : ClosedSubgroup (L ≃ₐ[K] L) := ⟨N, hclosed⟩
    let E := IntermediateField.fixedField N
    have hfix : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField Nc
    have hfin : FiniteDimensional K E :=
      (InfiniteGalois.isOpen_iff_finite E).mp (hfix.symm ▸ hopen)
    have hgal : IsGalois K E :=
      (InfiniteGalois.normal_iff_isGalois E).mp (hfix.symm ▸ hnorm)
    have hpE : IsPGroup p (E ≃ₐ[K] E) := h E hfin hgal
    exact hpE.of_equiv (InfiniteGalois.normalAutEquivQuotient Nc).symm

/-- For a Galois extension `L/K`, `Gal(L/K)` is a pro-`p'`-group iff `Gal(E/K)` is a `p'`-group
(equivalently `Nat.Coprime [E : K] p`) for every finite Galois intermediate field `E` of `L/K`. -/
theorem isProPPrimeGroup_gal_iff_forall_finiteGalois {K L : Type*} [Field K] [Field L]
    [Algebra K L] [IsGalois K L] {p : ℕ} :
    IsProPPrimeGroup p (L ≃ₐ[K] L) ↔
      ∀ E : IntermediateField K L, FiniteDimensional K E → IsGalois K E →
        IsPPrimeGroup p (E ≃ₐ[K] E) := by
  constructor
  · intro h E hfin hgal
    have hopen : IsOpen (E.fixingSubgroup : Set (L ≃ₐ[K] L)) :=
      (InfiniteGalois.isOpen_iff_finite E).mpr hfin
    have : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).mpr hgal
    have hq : IsPPrimeGroup p ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) := h E.fixingSubgroup hopen
    let N : ClosedSubgroup (L ≃ₐ[K] L) :=
      ⟨E.fixingSubgroup, InfiniteGalois.fixingSubgroup_isClosed E⟩
    have e1 : ((L ≃ₐ[K] L) ⧸ N.1) ≃* (IntermediateField.fixedField N.1 ≃ₐ[K]
        IntermediateField.fixedField N.1) := InfiniteGalois.normalAutEquivQuotient N
    have hfix : IntermediateField.fixedField N.1 = E := InfiniteGalois.fixedField_fixingSubgroup E
    let e2 : (IntermediateField.fixedField N.1 ≃ₐ[K] IntermediateField.fixedField N.1) ≃*
        (E ≃ₐ[K] E) :=
      AlgEquiv.autCongr (IntermediateField.equivOfEq hfix)
    exact (hq.of_equiv e1).of_equiv e2
  · intro h N hnorm hopen
    have hclosed : IsClosed (N : Set (L ≃ₐ[K] L)) := isClosed_of_isOpen_subgroup N hopen
    let Nc : ClosedSubgroup (L ≃ₐ[K] L) := ⟨N, hclosed⟩
    let E := IntermediateField.fixedField N
    have hfix : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField Nc
    have hfin : FiniteDimensional K E :=
      (InfiniteGalois.isOpen_iff_finite E).mp (hfix.symm ▸ hopen)
    have hgal : IsGalois K E :=
      (InfiniteGalois.normal_iff_isGalois E).mp (hfix.symm ▸ hnorm)
    have hpE : IsPPrimeGroup p (E ≃ₐ[K] E) := h E hfin hgal
    exact hpE.of_equiv (InfiniteGalois.normalAutEquivQuotient Nc).symm

end ProPGroup

end ValuativeRel
