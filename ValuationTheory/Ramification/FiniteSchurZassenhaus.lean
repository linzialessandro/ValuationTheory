/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.Gaschutz

/-!
# Finite Schur–Zassenhaus conjugacy and Corollary 13.27 (Kuhlmann, §13.7)

Formalizes finite Schur–Zassenhaus conjugacy for solvable normal subgroups (Theorem 13.26, finite
case) and Corollary 13.27 (finite `p`-group normal subgroup with `p'`-quotient).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.7, Theorem 13.26 and Corollary 13.27
  (pp. 335–336).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative commutatorElement

namespace ValuativeRel

section FiniteSchurZassenhaus

private theorem exists_conj_complement_of_finite_abelian {G : Type*} [Group G] [Finite G]
    {N H₁ H₂ : Subgroup G} [hN : N.Normal] [IsMulCommutative N]
    (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH₁ : Subgroup.IsComplement' N H₁) (hH₂ : Subgroup.IsComplement' N H₂) :
    ∃ n ∈ N, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ := by
  classical
  have : Fintype H₂ := Fintype.ofFinite H₂
  let f : H₂ → N := fun h ↦ (hH₁.equiv h.1).1; let k : H₂ → H₁ := fun h ↦ (hH₁.equiv h.1).2
  have hfk : ∀ h : H₂, (f h : G) * (k h : G) = h.1 := fun h ↦ hH₁.equiv_fst_mul_equiv_snd h.1
  have hf_mul : ∀ a b : H₂, f (a * b) = f a * conjSub a.1 (f b) := fun a b ↦ by
    have hconj : conjSub (k a).1 (f b) = conjSub a.1 (f b) := by
      rw [← hfk a, conjSub_mul, conjSub_of_comm]
    have hab : (a * b : H₂).1 = (f a * conjSub a.1 (f b) : N).1 * (k a * k b : H₁).1 := by
      rw [← hconj]
      change a.1 * b.1 = (f a).1 * ((k a).1 * (f b).1 * (k a).1⁻¹) * ((k a).1 * (k b).1)
      calc a.1 * b.1 = ((f a).1 * (k a).1) * ((f b).1 * (k b).1) := by rw [hfk a, hfk b]
        _ = _ := by group
    have h1 : hH₁.equiv (a * b : H₂).1 = (f a * conjSub a.1 (f b), k a * k b) := by
      rw [hab]; exact hH₁.equiv.apply_symm_apply (f a * conjSub a.1 (f b), k a * k b)
    exact congrArg Prod.fst h1
  let c : N := ∏ b : H₂, f b
  have hcard : Fintype.card H₂ = N.index := by rw [← Nat.card_eq_fintype_card]; exact hH₂.card_right
  have hc_eq : ∀ a : H₂, c = f a ^ N.index * conjSub a.1 c := fun a ↦ by
    calc c = ∏ b : H₂, f (a * b) := (Fintype.prod_equiv (Equiv.mulLeft a) _ _ fun _ ↦ rfl).symm
      _ = (∏ _b : H₂, f a) * (∏ b : H₂, conjSub a.1 (f b)) := by
          simp_rw [hf_mul, Finset.prod_mul_distrib]
      _ = f a ^ N.index * conjSub a.1 c := by
          rw [Finset.prod_const, Finset.card_univ, hcard, ← map_prod]
  have hpow : Function.Bijective (fun n : N ↦ n ^ N.index) := (powCoprime hcop).bijective
  obtain ⟨n, hn⟩ := hpow.2 c; dsimp only at hn
  have hf_eq : ∀ a : H₂, f a = n * conjSub a.1 n⁻¹ := fun a ↦ hpow.1 <| by
    dsimp only; rw [mul_pow, hn, ← map_pow, inv_pow, hn, map_inv]
    exact eq_mul_inv_of_mul_eq (hc_eq a).symm
  have hsub : ∀ h ∈ H₂, n.1⁻¹ * h * n.1 ∈ H₁ := fun h hh ↦ by
    have hcomm : (f ⟨h, hh⟩ : G) = (h * n.1⁻¹ * h⁻¹) * n.1 := by
      simpa [conjSub] using congrArg Subtype.val ((hf_eq ⟨h, hh⟩).trans (mul_comm n _))
    have hfk' := hfk ⟨h, hh⟩; rw [hcomm] at hfk'
    have heq : n.1⁻¹ * h * n.1 = (k ⟨h, hh⟩ : G) := by
      calc n.1⁻¹ * h * n.1 = (n.1⁻¹ * h * n.1 * h⁻¹) * h := by group
        _ = ((h * n.1⁻¹ * h⁻¹) * n.1)⁻¹ * (((h * n.1⁻¹ * h⁻¹) * n.1) * (k ⟨h, hh⟩ : G)) := by
          rw [hfk']; group
        _ = (k ⟨h, hh⟩ : G) := inv_mul_cancel_left _ _
    rw [heq]; exact (k ⟨h, hh⟩).2
  refine ⟨n.1, n.2, fun g ↦ ⟨hsub g, fun hg ↦ ?_⟩⟩
  obtain ⟨⟨⟨x, hx⟩, ⟨h₂, hh₂⟩⟩, hxh₂⟩ := hH₂.2 g; dsimp only at hxh₂
  have hxH₁ := eq_one_of_isComplement' hH₁ (by simpa using hN.conj_mem x hx n.1⁻¹) (by
    have h1 : n.1⁻¹ * x * n.1 * (n.1⁻¹ * h₂ * n.1) ∈ H₁ := by
      convert hg using 1; rw [← hxh₂]; group
    have h2 := H₁.mul_mem h1 (H₁.inv_mem (hsub h₂ hh₂)); rwa [mul_inv_cancel_right] at h2)
  have hx1 : x = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ n.1 * z * n.1⁻¹) hxH₁
  rwa [← hxh₂, hx1, one_mul]

/-- **Kuhlmann, §13.7, Theorem 13.26 (Finite Schur–Zassenhaus conjugacy for solvable `N`)**:
In a finite group `G`, if `N ◁ G` is solvable with `Nat.Coprime (Nat.card N) N.index`, then any
two complements `H₁, H₂` of `N` in `G` are conjugate by an element of `N`. -/
theorem exists_conj_complement_of_finite_solvable.{u} {G : Type u} [Group G] [Finite G]
    {N H₁ H₂ : Subgroup G} [hN : N.Normal] [Group.IsSolvable N]
    (hcop : Nat.Coprime (Nat.card N) N.index)
    (hH₁ : Subgroup.IsComplement' N H₁) (hH₂ : Subgroup.IsComplement' N H₂) :
    ∃ n ∈ N, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ := by
  suffices h : ∀ m : ℕ, ∀ {G : Type u} [Group G] [Finite G]
      {N H₁ H₂ : Subgroup G} [N.Normal] [Group.IsSolvable N],
      Nat.card N = m → Nat.Coprime (Nat.card N) N.index →
      Subgroup.IsComplement' N H₁ → Subgroup.IsComplement' N H₂ →
      ∃ n ∈ N, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ from h _ rfl hcop hH₁ hH₂
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G _ _ N H₁ H₂ hN _ hcard hcop hH₁ hH₂
    by_cases hNbot : N = ⊥
    · subst hNbot; exact ⟨1, Subgroup.one_mem _, fun g ↦ by
        simp [Subgroup.isComplement'_bot_left.mp hH₁, Subgroup.isComplement'_bot_left.mp hH₂]⟩
    have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hNbot
    let K : Subgroup G := (commutator N).map N.subtype
    have hKN : K ≤ N := Subgroup.map_subtype_le _
    have hK_lt_N : K < N := by
      rw [← N.range_subtype, MonoidHom.range_eq_map]
      exact Subgroup.map_subtype_lt_map_subtype.mpr
        (Group.IsSolvable.commutator_lt_top_of_nontrivial N)
    have hK_norm : K.Normal := ⟨fun _ ⟨x, hx, hxk⟩ g ↦ by
      subst hxk
      let e : N ≃* N := ⟨⟨conjSub g, conjSub g⁻¹,
        fun _ ↦ by rw [← conjSub_mul, inv_mul_cancel]; ext; simp [conjSub],
        fun _ ↦ by rw [← conjSub_mul, mul_inv_cancel]; ext; simp [conjSub]⟩, map_mul (conjSub g)⟩
      have hfix : (commutator N).comap e.symm.toMonoidHom = commutator N :=
        Subgroup.Characteristic.fixed inferInstance e.symm
      exact ⟨e x, by rw [← hfix]; simpa using hx, rfl⟩⟩
    let q := QuotientGroup.mk' K; let N' := N.map q; let H₁' := H₁.map q; let H₂' := H₂.map q
    have : N'.Normal := hN.map q (QuotientGroup.mk'_surjective K)
    have : IsMulCommutative N' := ⟨⟨fun ⟨_, x, hx, hx'⟩ ⟨_, y, hy, hy'⟩ ↦ by
      subst hx' hy'; ext; change q x * q y = q y * q x
      rw [← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
      refine (QuotientGroup.eq_one_iff _).mpr ⟨⁅(⟨x, hx⟩ : N), (⟨y, hy⟩ : N)⁆,
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), ?_⟩
      change x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹; group⟩⟩
    have hH₁' := isComplement'_map_quotient hKN hH₁; have hH₂' := isComplement'_map_quotient hKN hH₂
    have hcop' : Nat.Coprime (Nat.card N') N'.index := by
      rw [N.index_map_eq (QuotientGroup.mk'_surjective K) (by rwa [QuotientGroup.ker_mk'])]
      let f : N →* N' := (q.comp N.subtype).codRestrict N' fun x ↦ ⟨x.1, x.2, rfl⟩
      refine hcop.coprime_dvd_left ?_
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f
        fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩).toEquiv]
      exact f.ker.card_quotient_dvd_card
    obtain ⟨_, ⟨n₁, hn₁, rfl⟩, hconj₁⟩ :=
      exists_conj_complement_of_finite_abelian hcop' hH₁' hH₂'
    let H₂c : Subgroup G := H₂.map (MulAut.conj n₁⁻¹).toMonoidHom
    have hmem_H₂c : ∀ g : G, g ∈ H₂c ↔ n₁ * g * n₁⁻¹ ∈ H₂ := fun g ↦
      ⟨by rintro ⟨x, hx, rfl⟩; simpa [mul_assoc] using hx,
       fun hg ↦ ⟨n₁ * g * n₁⁻¹, hg, by change n₁⁻¹ * (n₁ * g * n₁⁻¹) * n₁⁻¹⁻¹ = g; group⟩⟩
    let G₁ : Subgroup G := K ⊔ H₁
    have hH₂cG₁ : H₂c ≤ G₁ := fun g hg ↦ by
      have h1 := (hconj₁ (q (n₁ * g * n₁⁻¹))).mp ⟨_, (hmem_H₂c g).mp hg, rfl⟩
      have hqmem : q g ∈ H₁' := by convert h1 using 1; simp [map_mul, map_inv, mul_assoc]
      rcases hqmem with ⟨h₁, hh₁, hqeq⟩
      simpa using G₁.mul_mem (Subgroup.mem_sup_left (mul_inv_mem_of_mk'_eq hqeq.symm))
        (Subgroup.mem_sup_right hh₁)
    have hcomp1 : Subgroup.IsComplement' (K.subgroupOf G₁) (H₁.subgroupOf G₁) :=
      isComplement'_of_inf_mul (eq_bot_iff.mpr fun ⟨_, _⟩ ⟨hxK, hxH₁⟩ ↦ Subgroup.mem_bot.mpr <|
        Subtype.ext (eq_one_of_isComplement' hH₁ (hKN hxK) hxH₁)) fun ⟨_, hx⟩ ↦
        let ⟨k, hk, h₁, hh₁, h⟩ := Subgroup.mem_sup_of_normal_left.mp hx
        ⟨⟨k, Subgroup.mem_sup_left hk⟩, hk, ⟨h₁, Subgroup.mem_sup_right hh₁⟩, hh₁, Subtype.ext h⟩
    have hcomp2 : Subgroup.IsComplement' (K.subgroupOf G₁) (H₂c.subgroupOf G₁) :=
      isComplement'_of_inf_mul (eq_bot_iff.mpr fun ⟨x, _⟩ ⟨hxK, hxH₂c⟩ ↦ by
        have h1 := eq_one_of_isComplement' hH₂ (hN.conj_mem x (hKN hxK) n₁) ((hmem_H₂c x).mp hxH₂c)
        exact Subgroup.mem_bot.mpr <| Subtype.ext (by
          simpa [mul_assoc] using congrArg (fun z ↦ n₁⁻¹ * z * n₁) h1)) fun ⟨x, hx⟩ ↦ by
          obtain ⟨⟨⟨y, hy⟩, ⟨h₂, hh₂⟩⟩, hyh₂⟩ := hH₂.2 (n₁ * x * n₁⁻¹); dsimp only at hyh₂
          let h₂c := n₁⁻¹ * h₂ * n₁
          have hh₂c : h₂c ∈ H₂c := (hmem_H₂c h₂c).mpr (by simpa [h₂c, mul_assoc] using hh₂)
          have hqx : q x ∈ H₁' := by
            rcases Subgroup.mem_sup_of_normal_left.mp hx with ⟨k, hk, h₁, hh₁, rfl⟩
            have hqk : q k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
            rw [map_mul, hqk, one_mul]; exact ⟨h₁, hh₁, rfl⟩
          have hq2 : q h₂c ∈ H₁' := by
            have h1 := (hconj₁ (q h₂)).mp ⟨h₂, hh₂, rfl⟩
            convert h1 using 1; simp [h₂c, map_mul, map_inv, mul_assoc]
          have hxN : x * h₂c⁻¹ ∈ N := by
            have heq : x * h₂c⁻¹ = n₁⁻¹ * y * n₁ := by
              calc x * h₂c⁻¹ = n₁⁻¹ * (n₁ * x * n₁⁻¹) * h₂⁻¹ * n₁ := by simp [h₂c, mul_assoc]
                _ = n₁⁻¹ * (y * h₂) * h₂⁻¹ * n₁ := by rw [← hyh₂]
                _ = n₁⁻¹ * y * n₁ := by group
            rw [heq]; simpa using hN.conj_mem y hy n₁⁻¹
          have hk : x * h₂c⁻¹ ∈ K := (QuotientGroup.eq_one_iff _).mp <|
            eq_one_of_isComplement' hH₁' ⟨_, hxN, rfl⟩ (H₁'.mul_mem hqx (H₁'.inv_mem hq2))
          exact ⟨⟨x * h₂c⁻¹, Subgroup.mem_sup_left hk⟩, hk, ⟨h₂c, hH₂cG₁ hh₂c⟩, hh₂c, by ext; simp⟩
    have hcardK : Nat.card (K.subgroupOf G₁) = Nat.card K := Nat.card_congr
      ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hK_lt_m : Nat.card (K.subgroupOf G₁) < m := by
      rw [← hcard, hcardK]; change Nat.card (K : Set G) < Nat.card (N : Set G)
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard hK_lt_N (Set.toFinite _)
    have : Group.IsSolvable (K.subgroupOf G₁) :=
      Group.isSolvable_of_isSolvable_injective
        (f := ⟨⟨fun x ↦ ⟨x.1.1, hKN x.2⟩, rfl⟩, fun _ _ ↦ rfl⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : N → G) h))
    have hcopK : Nat.Coprime (Nat.card (K.subgroupOf G₁)) (K.subgroupOf G₁).index := by
      have hidxK : (K.subgroupOf G₁).index = N.index := by
        rw [← hcomp1.card_right, ← hH₁.card_right]
        exact Nat.card_congr
          ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [hidxK, hcardK]; exact hcop.coprime_dvd_left (Subgroup.card_dvd_of_le hKN)
    obtain ⟨⟨n₂, _⟩, hn₂, hconj₂⟩ := ih _ hK_lt_m rfl hcopK hcomp1 hcomp2
    refine ⟨n₁ * n₂, N.mul_mem hn₁ (hKN hn₂), fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩⟩
    · have hgc : n₁⁻¹ * g * n₁ ∈ H₂c := (hmem_H₂c _).mpr (by simpa [mul_assoc] using hg)
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using (hconj₂ ⟨_, hH₂cG₁ hgc⟩).mp hgc
    · have h1 : n₂⁻¹ * (n₁⁻¹ * g * n₁) * n₂ ∈ H₁ := by simpa [mul_assoc] using hg
      have hG₁ : n₁⁻¹ * g * n₁ ∈ G₁ := by
        rw [show n₁⁻¹ * g * n₁ = n₂ * (n₂⁻¹ * (n₁⁻¹ * g * n₁) * n₂) * n₂⁻¹ by group]
        exact G₁.mul_mem (G₁.mul_mem (Subgroup.mem_sup_left hn₂) (Subgroup.mem_sup_right h1))
          (G₁.inv_mem (Subgroup.mem_sup_left hn₂))
      have hgc := (hconj₂ ⟨_, hG₁⟩).mpr (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using hg)
      simpa [mul_assoc] using (hmem_H₂c _).mp hgc

/-- **Kuhlmann, §13.7, Corollary 13.27**:
In a finite group `G`, if `N ◁ G` is a `p`-group and `G ⧸ N` is a `p'`-group (`p` prime), then `N`
admits a complement in `G` and any two complements of `N` in `G` are conjugate by an element of
`N`. -/
theorem exists_and_conj_complement_of_finite_pGroup_pPrimeQuotient
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal] (hN : IsPGroup p N) (hQ : IsPPrimeGroup p (G ⧸ N)) :
    (∃ H : Subgroup G, Subgroup.IsComplement' N H) ∧
      ∀ H₁ H₂ : Subgroup G, Subgroup.IsComplement' N H₁ → Subgroup.IsComplement' N H₂ →
        ∃ n ∈ N, ∀ g : G, g ∈ H₂ ↔ n⁻¹ * g * n ∈ H₁ := by
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := N)).mp hN
  have hcop : Nat.Coprime (Nat.card N) N.index := by
    rw [hk, Subgroup.index_eq_card]
    exact (isPPrimeGroup_iff_coprime_card.mp hQ).symm.pow_left k
  have : Group.IsNilpotent N := hN.isNilpotent
  exact ⟨Subgroup.exists_right_complement'_of_coprime hcop,
    fun _ _ hH₁ hH₂ ↦ exists_conj_complement_of_finite_solvable hcop hH₁ hH₂⟩

end FiniteSchurZassenhaus

end ValuativeRel
