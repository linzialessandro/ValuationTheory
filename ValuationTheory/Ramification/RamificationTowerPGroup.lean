/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.GroupTheory.Sylow

/-!
# Index-`p` normal subgroups of finite `p`-groups

The group-theoretic step used to build the tower in Kuhlmann, Corollary 7.17.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.5, Corollary 7.17.
-/

@[expose] public section

namespace ValuativeExtension

/-- In a finite `p`-group `G` (`p` prime), every proper subgroup `H < ⊤` is contained in a normal
subgroup `Q` of index `p`. This is the group-theoretic step in the proof of Kuhlmann,
Corollary 7.17. -/
theorem exists_normal_subgroup_index_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ Q : Subgroup G, Q.Normal ∧ H ≤ Q ∧ Q.index = p := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p)).mp hG
  have hHP : IsPGroup p H := hG.to_subgroup H
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p)).mp hHP
  have hk_lt : k < n := by
    by_contra hge
    push Not at hge
    have hcard_le : Nat.card H ≤ Nat.card G :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
    have hle : p ^ n ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hge
    have heq : Nat.card H = Nat.card G := le_antisymm hcard_le (by rw [hk, hn]; exact hle)
    have hidx : H.index = 1 := by
      have hmul := Subgroup.card_mul_index H
      rw [heq] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
    exact hH (Subgroup.index_eq_one.mp hidx)
  have hkn1 : k ≤ n - 1 := Nat.le_sub_one_of_lt hk_lt
  have hdvd : p ^ (n - 1) ∣ Nat.card G := by
    rw [hn]
    exact Nat.pow_dvd_pow p (Nat.sub_le n 1)
  obtain ⟨Q, hQcard, hHQ⟩ := Sylow.exists_subgroup_card_pow_prime_ge p hdvd H hk hkn1
  have hQidx : Q.index = p := by
    have hmul := Subgroup.card_mul_index Q
    rw [hQcard, hn] at hmul
    have hpow : p ^ (n - 1) * p = p ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt)]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (n - 1)) (hmul.trans hpow.symm)
  have hQnorm : Q.Normal := by
    have hdiv : p ^ (n - 1 + 1) ∣ Nat.card G := by
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt), hn]
    have hcardN : p ^ n ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
      have h1 := Sylow.prime_pow_dvd_card_normalizer hdiv hQcard
      rwa [Nat.sub_add_cancel (Nat.one_le_of_lt hk_lt)] at h1
    have hNtop : Subgroup.normalizer (Q : Set G) = ⊤ := by
      have hge : Nat.card G ≤ Nat.card (Subgroup.normalizer (Q : Set G)) := by
        rw [hn]
        exact Nat.le_of_dvd Nat.card_pos hcardN
      have heq : Nat.card (Subgroup.normalizer (Q : Set G)) = Nat.card G :=
        le_antisymm (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)) hge
      have hidx : (Subgroup.normalizer (Q : Set G)).index = 1 := by
        have hmul := Subgroup.card_mul_index (Subgroup.normalizer (Q : Set G))
        rw [heq] at hmul
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
      exact Subgroup.index_eq_one.mp hidx
    exact Subgroup.normalizer_eq_top_iff.mp hNtop
  exact ⟨Q, hQnorm, hHQ, hQidx⟩

end ValuativeExtension
