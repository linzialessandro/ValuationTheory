/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CoarseningBasic
public import ValuationTheory.Tame.CoarseningImmediate
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

import Mathlib.Data.Int.GCD

/-!
# Finite-rank convex subgroup decompositions and henselianity of coarsenings

Supporting infrastructure for the `K`-extremal half of Kuhlmann, *Valuation Theory*, §14.11,
Proposition 14.41:
- valuations on fields algebraic over a finitely generated subfield have finitely many convex
  subgroups;
- henselianity of a valuation follows from henselianity of a coarsening and of the induced
  valuation on its residue field (Warner, Theorem 32.15, composition direction);
- any non-henselian finite-rank valued field admits a coarsening whose induced residue valuation
  is non-henselian and rank-one (archimedean).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

private lemma frc_isConvexSubgroup_total {K : Type u} [Field K] [ValuativeRel K]
    {H₁ H₂ : Subgroup (ValueGroupWithZero K)ˣ}
    (h₁ : IsConvexSubgroup H₁) (h₂ : IsConvexSubgroup H₂) : H₁ ≤ H₂ ∨ H₂ ≤ H₁ := by
  by_cases hle : H₁ ≤ H₂; · exact Or.inl hle
  right; obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  have haux : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → ∀ x ∈ H₂, 1 ≤ x → x ∈ H₁ := fun a ha1 ha2 ha x hx2 hx ↦
    (le_total x a).elim (h₁ a ha1 x hx) fun hax ↦ (ha2 (h₂ x hx2 a ha hax)).elim
  have hmem : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → H₂ ≤ H₁ := fun a ha1 ha2 ha x hx2 ↦
    (le_total 1 x).elim (haux a ha1 ha2 ha x hx2) fun hx ↦
      H₁.inv_mem_iff.mp (haux a ha1 ha2 ha x⁻¹ (H₂.inv_mem hx2) (Left.one_le_inv_iff.mpr hx))
  exact (le_total 1 g).elim (hmem g hg1 hg2) fun hg ↦
    hmem g⁻¹ (H₁.inv_mem hg1) (fun h ↦ hg2 (H₂.inv_mem_iff.mp h)) (Left.one_le_inv_iff.mpr hg)

private lemma frc_mem_of_zpow_mem {K : Type u} [Field K] [ValuativeRel K]
    {H : Subgroup (ValueGroupWithZero K)ˣ} (hH : IsConvexSubgroup H)
    {g : (ValueGroupWithZero K)ˣ} {n : ℤ} (hn : n ≠ 0) (hg : g ^ n ∈ H) : g ∈ H := by
  have hpos : ∀ (u : (ValueGroupWithZero K)ˣ) (m : ℕ), m ≠ 0 → 1 ≤ u → u ^ m ∈ H → u ∈ H := by
    intro u m hm hu1 hum; obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have huk : ∀ t : ℕ, 1 ≤ u ^ t := fun t ↦ by
      induction t with | zero => simp | succ t ih => rw [pow_succ]; exact one_le_mul ih hu1
    exact hH (u ^ (k + 1)) hum u hu1 (by rw [pow_succ]; exact le_mul_of_one_le_left' (huk k))
  have hnat : ∀ (m : ℕ), m ≠ 0 → g ^ m ∈ H → g ∈ H := fun m hm hgm ↦
    (le_total 1 g).elim (fun h ↦ hpos g m hm h hgm) fun h ↦
      H.inv_mem_iff.mp (hpos g⁻¹ m hm (Left.one_le_inv_iff.mpr h) (by simpa using H.inv_mem hgm))
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m (by exact_mod_cast hn) (by simpa [zpow_natCast] using hg)
  · exact hnat m (fun h ↦ hn (by simp [h]))
      (H.inv_mem_iff.mp (by simpa [zpow_neg, zpow_natCast] using hg))

private lemma frc_primeSubfield_archimedean {K : Type u} [Field K] [ValuativeRel K]
    {a b : (⊥ : Subfield K)} (ha0 : 0 < valuation K a.1) (ha1 : valuation K a.1 < 1)
    (hb0 : 0 < valuation K b.1) (_hb1 : valuation K b.1 < 1) :
    ∃ k : ℕ, (valuation K a.1) ^ k ≤ valuation K b.1 := by
  have hnat : ∀ n : ℕ, valuation K (n : K) ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))
  have hint : ∀ z : ℤ, valuation K (z : K) ≤ 1 := fun z ↦ by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hnat n
  have hv_abs : ∀ z : ℤ, valuation K (z : K) = valuation K (z.natAbs : K) := fun z ↦ by
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simp
  have hbot : ∀ x : (⊥ : Subfield K), ∃ m n : ℤ, (m : K) / (n : K) = x.1 := fun x ↦ by
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.mp
      (by simp [Subfield.closure_empty] : x.1 ∈ Subfield.closure (∅ : Set K))
    have hsub : ∀ w ∈ Subring.closure (∅ : Set K), ∃ c : ℤ, (c : K) = w := fun w hw ↦
      Subring.closure_induction (fun _ h ↦ h.elim) ⟨0, by simp⟩ ⟨1, by simp⟩
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by push_cast; rw [h₁, h₂]⟩)
        (fun _ _ ⟨c, h⟩ ↦ ⟨-c, by push_cast; rw [h]⟩)
        (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, by push_cast; rw [h₁, h₂]⟩) hw
    obtain ⟨m, hm⟩ := hsub y hy; obtain ⟨n, hn⟩ := hsub z hz; exact ⟨m, n, by rw [hm, hn, hyz]⟩
  obtain ⟨m₁, n₁, hmn₁⟩ := hbot a; obtain ⟨m₂, n₂, hmn₂⟩ := hbot b
  obtain ⟨p, hp⟩ := CharP.exists K; have : CharP K p := hp
  rcases eq_or_ne p 0 with rfl | hp0
  · have : CharZero K := CharP.charP_to_charZero K
    have hnz : ∀ {x : K} {m n : ℤ}, (m : K) / (n : K) = x → 0 < valuation K x →
        m.natAbs ≠ 0 ∧ n.natAbs ≠ 0 := fun h h0 ↦
      ⟨fun h1 ↦ h0.ne' (by rw [← h, Int.natAbs_eq_zero.mp h1]; simp),
       fun h1 ↦ h0.ne' (by rw [← h, Int.natAbs_eq_zero.mp h1]; simp)⟩
    obtain ⟨hm₁0, hn₁0⟩ := hnz hmn₁ ha0; obtain ⟨hm₂0, hn₂0⟩ := hnz hmn₂ hb0
    have hexp : ∃ q : ℕ, q.Prime ∧ valuation K (q : K) < 1 := by
      by_contra hall; push Not at hall
      have h1 : ∀ N : ℕ, N ≠ 0 → valuation K (N : K) = 1 := fun N ↦
        Nat.strongRecOn N fun N ih hN ↦ by
          rcases eq_or_ne N 1 with rfl | hN1; · simp
          obtain ⟨q, hq, M, rfl⟩ := Nat.exists_prime_and_dvd hN1
          have hM0 : M ≠ 0 := right_ne_zero_of_mul hN
          simp [Nat.cast_mul, le_antisymm (hnat q) (hall q hq),
            ih M (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hM0) hq.one_lt) hM0]
      exact ha1.ne (by rw [← hmn₁, map_div₀, hv_abs m₁, hv_abs n₁, h1 _ hm₁0, h1 _ hn₁0, div_one])
    obtain ⟨q, hq, hqv⟩ := hexp
    have hq_uniq : ∀ r : ℕ, r.Prime → r ≠ q → valuation K (r : K) = 1 := fun r hr hrq ↦
      le_antisymm (hnat r) (le_of_not_gt fun hrv ↦ by
        have hcop : Nat.gcd q r = 1 :=
          (hq.coprime_iff_not_dvd.mpr fun h ↦ hrq ((hr.dvd_iff_eq hq.ne_one).mp h)).gcd_eq_one
        have hbez : (1 : K) = (q : K) * (q.gcdA r : K) + (r : K) * (q.gcdB r : K) := by
          have h := Nat.gcd_eq_gcd_ab q r; rw [hcop] at h; exact_mod_cast h
        have hlt : valuation K (1 : K) < 1 := by
          rw [hbez]; refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
          · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hint _)).trans_lt hqv
          · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (hint _)).trans_lt hrv
        simp at hlt)
    have hpow : ∀ N : ℕ, N ≠ 0 → ∃ k : ℕ, valuation K (N : K) = (valuation K (q : K)) ^ k :=
      fun N ↦ Nat.strongRecOn N fun N ih hN ↦ by
        rcases eq_or_ne N 1 with rfl | hN1; · exact ⟨0, by simp⟩
        obtain ⟨r, hr, M, rfl⟩ := Nat.exists_prime_and_dvd hN1
        have hM0 : M ≠ 0 := right_ne_zero_of_mul hN
        obtain ⟨k, hk⟩ := ih M (lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hM0) hr.one_lt) hM0
        rcases eq_or_ne r q with rfl | hrq
        · exact ⟨k + 1, by rw [Nat.cast_mul, map_mul, hk, pow_succ']⟩
        · exact ⟨k, by rw [Nat.cast_mul, map_mul, hq_uniq r hr hrq, one_mul, hk]⟩
    set π := valuation K (q : K)
    have hπ0 : 0 < π :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq.ne_zero))
    obtain ⟨k₁, hk₁⟩ := hpow _ hm₁0; obtain ⟨l₁, hl₁⟩ := hpow _ hn₁0
    obtain ⟨k₂, hk₂⟩ := hpow _ hm₂0; obtain ⟨l₂, hl₂⟩ := hpow _ hn₂0
    have hva : valuation K a.1 = π ^ k₁ / π ^ l₁ := by
      rw [← hmn₁, map_div₀, hv_abs m₁, hv_abs n₁, hk₁, hl₁]
    have hkl : l₁ < k₁ := by
      by_contra hle; push Not at hle
      exact (not_le_of_gt ha1) (by
        rw [hva, le_div_iff₀ (pow_pos hπ0 l₁)]; simpa using pow_le_pow_of_le_one hπ0.le hqv.le hle)
    have ha_le : valuation K a.1 ≤ π := by
      rw [hva, div_le_iff₀ (pow_pos hπ0 l₁)]
      simpa [pow_succ'] using pow_le_pow_of_le_one hπ0.le hqv.le hkl
    have hb_ge : π ^ k₂ ≤ valuation K b.1 := by
      rw [← hmn₂, map_div₀, hv_abs m₂, hv_abs n₂, hk₂, hl₂, le_div_iff₀ (pow_pos hπ0 l₂)]
      exact mul_le_of_le_one_right zero_le (pow_le_one₀ hπ0.le hqv.le)
    exact ⟨k₂, (pow_le_pow_left₀ zero_le ha_le k₂).trans hb_ge⟩
  · exfalso; have hp' : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
    have h1 : ∀ z : ℤ, (z : K) ≠ 0 → valuation K (z : K) = 1 := fun z hz ↦ by
      have hnz : (z.natAbs : K) ≠ 0 := by
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hz
      have hcop : Nat.gcd p z.natAbs = 1 :=
        (hp'.coprime_iff_not_dvd.mpr ((CharP.cast_eq_zero_iff K p z.natAbs).not.mp hnz)).gcd_eq_one
      have hbez : (1 : K) = (z.natAbs : K) * (p.gcdB z.natAbs : K) := by
        have h := Nat.gcd_eq_gcd_ab p z.natAbs; rw [hcop] at h
        have hK : (1 : K) = (p : K) * (p.gcdA z.natAbs : K) +
            (z.natAbs : K) * (p.gcdB z.natAbs : K) := by
          have h' := congr_arg (Int.cast (R := K)) h
          simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using h'
        simpa [CharP.cast_eq_zero K p] using hK
      have hge : 1 ≤ valuation K (z.natAbs : K) := by
        have := congr_arg (valuation K) hbez; rw [map_one, map_mul] at this
        exact this.le.trans (mul_le_of_le_one_right zero_le (hint _))
      rw [hv_abs z]; exact le_antisymm (hnat _) hge
    exact ha1.ne (by
      rw [← hmn₁, map_div₀, h1 m₁ fun h ↦ ha0.ne' (by rw [← hmn₁, h, zero_div, map_zero]),
        h1 n₁ fun h ↦ ha0.ne' (by rw [← hmn₁, h, div_zero, map_zero]), div_one])

private lemma frc_algIndep_of_convexChain {K : Type u} [Field K] [ValuativeRel K]
    {m : ℕ} (C : Fin (m + 1) → Subgroup (ValueGroupWithZero K)ˣ)
    (hmono : StrictMono C) (hconv : ∀ i, IsConvexSubgroup (C i)) :
    ∃ (r : ℕ) (y : Fin r → K), m ≤ r + 1 ∧ AlgebraicIndependent (⊥ : Subfield K) y := by
  let P : Fin m → Prop := fun i ↦ ∃ (q : (⊥ : Subfield K)) (hq : valuation K q.1 ≠ 0),
    Units.mk0 (valuation K q.1) hq ∈ C i.succ ∧ Units.mk0 (valuation K q.1) hq ∉ C i.castSucc
  have hP_uniq : ∀ i j : Fin m, P i → P j → i = j := by
    have hnorm : ∀ {i : Fin m}, P i → ∃ (q : (⊥ : Subfield K)) (hq : valuation K q.1 ≠ 0),
        valuation K q.1 < 1 ∧ Units.mk0 (valuation K q.1) hq ∈ C i.succ ∧
        Units.mk0 (valuation K q.1) hq ∉ C i.castSucc := by
      rintro i ⟨q, hq, h1, h2⟩
      rcases lt_trichotomy (valuation K q.1) 1 with hlt | heq | hgt
      · exact ⟨q, hq, hlt, h1, h2⟩
      · exact (h2 ((Units.ext heq : Units.mk0 _ hq = 1) ▸ (C i.castSucc).one_mem)).elim
      · have hq' : valuation K (q⁻¹ : (⊥ : Subfield K)).1 ≠ 0 := by simpa using inv_ne_zero hq
        have hu : Units.mk0 (valuation K (q⁻¹ : (⊥ : Subfield K)).1) hq' =
            (Units.mk0 (valuation K q.1) hq)⁻¹ := by apply Units.ext; simp
        refine ⟨q⁻¹, hq', (Valuation.one_lt_val_iff _ ((Valuation.ne_zero_iff _).mp hq)).mp hgt,
          hu.symm ▸ (C i.succ).inv_mem h1, hu.symm ▸ fun h ↦ h2 ((C i.castSucc).inv_mem_iff.mp h)⟩
    have hlt_absurd : ∀ {i j : Fin m}, i < j → P i → P j → False := fun {i j} hij hPi hPj ↦ by
      obtain ⟨q₁, hq₁, hlt₁, h1, _⟩ := hnorm hPi; obtain ⟨q₂, hq₂, hlt₂, _, h2⟩ := hnorm hPj
      obtain ⟨k, hk⟩ := frc_primeSubfield_archimedean
        (zero_lt_iff.mpr hq₁) hlt₁ (zero_lt_iff.mpr hq₂) hlt₂
      let u₁ := Units.mk0 (valuation K q₁.1) hq₁; let u₂ := Units.mk0 (valuation K q₂.1) hq₂
      have hle_inv : u₂⁻¹ ≤ (u₁ ^ k)⁻¹ := by
        rw [← mul_le_mul_iff_left u₂, mul_inv_cancel, ← mul_le_mul_iff_right (u₁ ^ k),
          one_mul, mul_assoc, inv_mul_cancel, mul_one]
        change (u₁ ^ k : ValueGroupWithZero K) ≤ u₂
        simpa [u₁, u₂] using hk
      have hu₁ : u₁ ∈ C j.castSucc := hmono.monotone (by simp [Fin.le_def]; omega) h1
      exact h2 ((C j.castSucc).inv_mem_iff.mp (hconv j.castSucc _
        ((C j.castSucc).inv_mem ((C j.castSucc).pow_mem hu₁ k)) u₂⁻¹
        (Left.one_le_inv_iff.mpr hlt₂.le) hle_inv))
    intro i j hPi hPj; rcases lt_trichotomy i j with h | rfl | h
    · exact (hlt_absurd h hPi hPj).elim
    · rfl
    · exact (hlt_absurd h hPj hPi).elim
  obtain ⟨r, e, hmr, he_mono, he_notP⟩ :
      ∃ (r : ℕ) (e : Fin r → Fin m), m ≤ r + 1 ∧ StrictMono e ∧ ∀ k, ¬ P (e k) := by
    by_cases hP : ∃ i₀, P i₀
    · obtain ⟨i₀, hi₀⟩ := hP
      have hm0 : m ≠ 0 := by rintro rfl; exact i₀.elim0
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      exact ⟨r, i₀.succAbove, le_rfl, Fin.strictMono_succAbove i₀,
        fun k hk ↦ Fin.succAbove_ne i₀ k (hP_uniq _ _ hk hi₀)⟩
    · push Not at hP; exact ⟨m, id, Nat.le_succ m, strictMono_id, hP⟩
  choose g hg_mem hg_nmem using fun k : Fin r ↦
    IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt (hmono (Fin.castSucc_lt_succ (i := e k))))
  choose y hy using fun k ↦ valuation_surjective (K := K) (g k : ValueGroupWithZero K)
  refine ⟨r, y, hmr, algebraicIndependent_iff.mpr fun F hF ↦ ?_⟩
  by_contra hF0; classical
  let term : (Fin r →₀ ℕ) → K := fun d ↦ (F.coeff d : K) * ∏ j : Fin r, y j ^ d j
  have hdist : ∀ d₁ ∈ F.support, ∀ d₂ ∈ F.support, d₁ ≠ d₂ →
      valuation K (term d₁) ≠ valuation K (term d₂) := fun d₁ hd₁ d₂ hd₂ hdne hval ↦ by
    have hc₁ := MvPolynomial.mem_support_iff.mp hd₁; have hc₂ := MvPolynomial.mem_support_iff.mp hd₂
    let q : (⊥ : Subfield K) := F.coeff d₂ * (F.coeff d₁)⁻¹
    have hqv : valuation K q.1 ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (by simpa [q] using mul_ne_zero hc₂ (inv_ne_zero hc₁))
    let u_q := Units.mk0 (valuation K q.1) hqv
    let u₁ := Units.mk0 (valuation K (F.coeff d₁ : K))
      ((Valuation.ne_zero_iff _).mpr (by simpa using hc₁))
    let u₂ := Units.mk0 (valuation K (F.coeff d₂ : K))
      ((Valuation.ne_zero_iff _).mpr (by simpa using hc₂))
    let f : Fin r → (ValueGroupWithZero K)ˣ := fun j ↦ g j ^ ((d₁ j : ℤ) - (d₂ j : ℤ))
    have hprod : ∏ j : Fin r, f j = u_q := by
      have h1 : u₁ * ∏ j, g j ^ d₁ j = u₂ * ∏ j, g j ^ d₂ j := by
        apply Units.ext; simpa [u₁, u₂, term, map_mul, map_prod, map_pow, hy] using hval
      have h2 : u_q = u₂ * u₁⁻¹ := by apply Units.ext; simp [u_q, u₁, u₂, q, map_mul, map_inv₀]
      have h3 : (∏ j, g j ^ d₁ j) * (∏ j, g j ^ d₂ j)⁻¹ = u₂ * u₁⁻¹ := by
        apply mul_left_cancel (a := u₁)
        rw [← mul_assoc, h1, mul_inv_cancel_right, mul_comm u₂, mul_inv_cancel_left]
      rw [h2, ← h3, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by
        dsimp only [f]; rw [zpow_sub, zpow_natCast, zpow_natCast]
    let Sdiff := Finset.univ.filter fun j : Fin r ↦ d₁ j ≠ d₂ j
    have hSdiff : Sdiff.Nonempty := by
      obtain ⟨j, hj⟩ := DFunLike.ne_iff.mp hdne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j₀ := Sdiff.max' hSdiff
    have hj₀ : d₁ j₀ ≠ d₂ j₀ := (Finset.mem_filter.mp (Finset.max'_mem Sdiff hSdiff)).2
    have hmax : ∀ j : Fin r, j₀ < j → d₁ j = d₂ j := fun j hj ↦ by
      by_contra hne
      exact (not_le_of_gt hj)
        (Finset.le_max' Sdiff j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
    have hsplit : ∏ j : Fin r, f j = f j₀ * ∏ j ∈ Finset.univ.filter (· < j₀), f j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]; congr 1; symm
      refine Finset.prod_subset (fun j hj ↦ Finset.mem_erase.mpr
        ⟨(Finset.mem_filter.mp hj).2.ne, Finset.mem_univ j⟩) fun j hj hnot ↦ ?_
      simp [f, hmax j (lt_of_le_of_ne (not_lt.mp (by simpa using hnot))
        (Ne.symm (Finset.mem_erase.mp hj).1))]
    let P_lt := ∏ j ∈ Finset.univ.filter (· < j₀), f j
    have hPlt : P_lt ∈ C (e j₀).castSucc := Subgroup.prod_mem _ fun j hj ↦
      (C _).zpow_mem (hmono.monotone
        (by have := he_mono (Finset.mem_filter.mp hj).2; simp [Fin.le_def]; omega)
        (hg_mem j)) _
    refine he_notP j₀ ⟨q, hqv, ?_, fun h ↦ hg_nmem j₀ (frc_mem_of_zpow_mem (hconv _)
      (sub_ne_zero.mpr (show (d₁ j₀ : ℤ) ≠ (d₂ j₀ : ℤ) by exact_mod_cast hj₀)) ?_)⟩
    · change u_q ∈ C (e j₀).succ; rw [← hprod, hsplit]
      exact (C _).mul_mem ((C _).zpow_mem (hg_mem j₀) _)
        (hmono.monotone (Fin.castSucc_lt_succ (i := e j₀)).le hPlt)
    · have hfj : g j₀ ^ ((d₁ j₀ : ℤ) - (d₂ j₀ : ℤ)) = u_q * P_lt⁻¹ := by
        change f j₀ = u_q * P_lt⁻¹; rw [← hprod, hsplit, mul_inv_cancel_right]
      rw [hfj]; exact (C _).mul_mem h ((C _).inv_mem hPlt)
  obtain ⟨d₀, hd₀, hd₀_max⟩ := Finset.exists_max_image F.support (fun d ↦ valuation K (term d))
    (MvPolynomial.support_nonempty.mpr hF0)
  have hval_eq : valuation K (MvPolynomial.aeval y F) = valuation K (term d₀) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Valuation.map_sum_eq_of_lt _ hd₀ fun d hd ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd
    exact lt_of_le_of_ne (hd₀_max d hd.1) (hdist d hd.1 d₀ hd₀ hd.2)
  have hterm0 : valuation K (term d₀) ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr (by simpa using MvPolynomial.mem_support_iff.mp hd₀))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        rw [map_pow, hy]; exact pow_ne_zero _ (g j).ne_zero)
  exact hterm0 (by rw [← hval_eq, hF, map_zero])

private lemma frc_card_le_of_algIndep {K : Type u} [Field K]
    {S : Finset K} (halg : ∀ x : K, IsAlgebraic (Subfield.closure (S : Set K)) x)
    {r : ℕ} {y : Fin r → K} (hy : AlgebraicIndependent (⊥ : Subfield K) y) : r ≤ S.card := by
  let L := Subfield.closure (S : Set K); let R := Algebra.adjoin (⊥ : Subfield K) (S : Set K)
  have hRL : ∀ x ∈ R, x ∈ L := fun x hx ↦ Algebra.adjoin_induction
    (fun _ h ↦ Subfield.subset_closure h) (fun c ↦ (bot_le : (⊥ : Subfield K) ≤ L) c.2)
    (fun _ _ _ _ ↦ L.add_mem) (fun _ _ _ _ ↦ L.mul_mem) hx
  let : Algebra R L := RingHom.toAlgebra
    { toFun := fun x ↦ ⟨x.1, hRL x.1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have : IsScalarTower R L K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic R L := ⟨fun x ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.mp x.2
    have hsub : Subring.closure (S : Set K) ≤ R.toSubring :=
      Subring.closure_le.mpr Algebra.subset_adjoin
    by_cases hb0 : b = 0
    · rw [show x = 0 from Subtype.ext (by rw [← hab, hb0, div_zero]; rfl)]; exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨b, hsub hb⟩ * Polynomial.X - Polynomial.C ⟨a, hsub ha⟩, fun h0 ↦ ?_, ?_⟩
      · have := congr_arg (fun p : Polynomial R ↦ p.coeff 1) h0; simp [Subtype.ext_iff, hb0] at this
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        apply Subtype.ext; change b * x.1 - a = 0; rw [← hab, mul_div_cancel₀ _ hb0, sub_self]⟩
  have : Algebra.IsAlgebraic L K := ⟨halg⟩
  have : Algebra.IsAlgebraic R K := Algebra.IsAlgebraic.trans R L K
  obtain ⟨t, hyt, ht⟩ := exists_isTranscendenceBasis_superset hy.to_subtype_range
  exact Nat.cast_le.mp (show (r : Cardinal.{u}) ≤ (S.card : Cardinal.{u}) from calc
    (r : Cardinal.{u}) = Cardinal.lift.{u} (Cardinal.mk (Fin r)) := by simp
    _ = Cardinal.mk (Set.range y) := by
      simpa [Cardinal.lift_id] using (Cardinal.mk_range_eq_of_injective hy.injective).symm
    _ ≤ Cardinal.mk t := Cardinal.mk_le_mk_of_subset hyt
    _ = Algebra.trdeg (⊥ : Subfield K) K := ht.cardinalMk_eq_trdeg
    _ ≤ Cardinal.mk (S : Set K) :=
      Algebra.IsAlgebraic.trdeg_le_cardinalMk (⊥ : Subfield K) (S : Set K)
    _ = (S.card : Cardinal.{u}) := by simp)

/-- A valued field algebraic over a finitely generated subfield has finitely many convex
subgroups of its value group. (Kuhlmann, Proposition 14.41) -/
theorem isFinite_convexSubgroups_of_algebraic_over_finset
    {K : Type u} [Field K] [ValuativeRel K]
    (S : Finset K) (halg : ∀ x : K, IsAlgebraic (Subfield.closure (S : Set K)) x) :
    { H : Subgroup (ValueGroupWithZero K)ˣ | IsConvexSubgroup H }.Finite := by
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (S.card + 3)
  have hmax : ∀ (G : Finset (Subgroup (ValueGroupWithZero K)ˣ)), G.Nonempty →
      (∀ H ∈ G, IsConvexSubgroup H) → ∃ M ∈ G, ∀ H ∈ G, H ≤ M := fun G ↦ by
    classical
    refine Finset.induction_on G (fun h ↦ (Finset.not_nonempty_empty h).elim) fun A G _ ih _ hG ↦ ?_
    rcases G.eq_empty_or_nonempty with rfl | hGne
    · exact ⟨A, Finset.mem_singleton_self A, fun H hH ↦ le_of_eq (Finset.mem_singleton.mp hH)⟩
    · obtain ⟨M, hMG, hMmax⟩ := ih hGne fun H hH ↦ hG H (Finset.mem_insert_of_mem hH)
      rcases frc_isConvexSubgroup_total (hG A (Finset.mem_insert_self A G))
          (hG M (Finset.mem_insert_of_mem hMG)) with hAM | hMA
      · exact ⟨M, Finset.mem_insert_of_mem hMG, fun H hH ↦
          (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hAM) (hMmax H)⟩
      · exact ⟨A, Finset.mem_insert_self A G, fun H hH ↦
          (Finset.mem_insert.mp hH).elim (fun h ↦ le_of_eq h) fun h ↦ (hMmax H h).trans hMA⟩
  have hchain : ∀ (n : ℕ) (G : Finset (Subgroup (ValueGroupWithZero K)ˣ)), G.card = n →
      (∀ H ∈ G, IsConvexSubgroup H) →
      ∃ C : Fin n → Subgroup (ValueGroupWithZero K)ˣ, StrictMono C ∧ ∀ i, C i ∈ G := by
    intro n; induction n with
    | zero => intro G _ _; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ n ih =>
      intro G hGcard hGconv; classical
      obtain ⟨M, hMG, hMmax⟩ := hmax G (Finset.card_pos.mp (by omega)) hGconv
      obtain ⟨C', hC'mono, hC'mem⟩ := ih (G.erase M)
        (by rw [Finset.card_erase_of_mem hMG, hGcard]; simp)
        fun H hH ↦ hGconv H (Finset.mem_of_mem_erase hH)
      refine ⟨fun i ↦ if h : i.1 < n then C' ⟨i.1, h⟩ else M, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have hi : i.1 < n := by omega
        by_cases hj : j.1 < n
        · simp only [hi, hj, ↓reduceDIte]; exact hC'mono (Fin.mk_lt_mk.mpr hij)
        · simp only [hi, hj, ↓reduceDIte]; have hm := hC'mem ⟨i.1, hi⟩
          exact lt_of_le_of_ne (hMmax _ (Finset.mem_of_mem_erase hm)) (Finset.ne_of_mem_erase hm)
      · by_cases hi : i.1 < n
        · simp only [hi, ↓reduceDIte]; exact Finset.mem_of_mem_erase (hC'mem ⟨i.1, hi⟩)
        · simp only [hi, ↓reduceDIte]; exact hMG
  obtain ⟨C, hCmono, hCmem⟩ := hchain (S.card + 3) F hFcard fun H hH ↦ hFsub hH
  obtain ⟨r, y, hmr, hy⟩ := frc_algIndep_of_convexChain C hCmono fun i ↦ hFsub (hCmem i)
  have hr : r ≤ S.card := frc_card_le_of_algIndep halg hy
  omega

end ValuativeRel
