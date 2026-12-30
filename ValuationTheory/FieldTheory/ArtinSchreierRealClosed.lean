/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ValuationTheory.FieldTheory.ArtinSchreierCyclic

/-!
# The Artin–Schreier Theorem on Real Closed Fields

This file proves the classical Artin–Schreier theorem (1927): if `L / K` is a finite nontrivial
field extension with `L` algebraically closed (or more generally `L` separably closed and `K` not
separably closed), then `CharZero K`, `IsRealClosed K`, `IsAlgClosed L`, `[L : K] = 2`, and
`L = K(i)` for some `i ∈ L` with `i ^ 2 = -1`.

These are general field-theoretic results (Mathlib-upstream candidates), developed here as a
prerequisite for Kuhlmann's Theorem 14.47 and Theorem 14.51 (§14.13–14.14).
-/

@[expose] public section

noncomputable section

open scoped Polynomial

namespace ArtinSchreierRealClosed

/-! ### Part 1: Finite nontrivial Galois extension `S / K` with `IsSepClosed S` -/

private lemma asRC_eq_two_of_prime_dvd_finrank {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ Module.finrank K S) : q = 2 ∧ NeZero (q : K) := by
  have hne : NeZero (q : K) := ⟨fun h0 => by
    have : Fact q.Prime := ⟨hq⟩
    have : CharP K q := (CharP.charP_iff_prime_eq_zero hq).mpr h0
    exact not_charP_dvd_finrank_of_isSepClosed q hdvd⟩
  refine ⟨by_contra fun hq2 => ?_, hne⟩
  exact not_odd_prime_dvd_finrank_of_isSepClosed hq (hq.odd_of_ne_two hq2) hdvd

private lemma asRC_neZero_two {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S]
    (h1 : 1 < Module.finrank K S) : NeZero (2 : K) := by
  obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd h1.ne'
  obtain ⟨rfl, hne⟩ := asRC_eq_two_of_prime_dvd_finrank hq hdvd
  exact ⟨by simpa using hne.out⟩

private lemma asRC_neZero_two_top {K S : Type*} [Field K] [Field S] [Algebra K S]
    [NeZero (2 : K)] : NeZero (2 : S) :=
  ⟨fun h => NeZero.ne (2 : K) ((algebraMap K S).injective (by rw [map_ofNat, map_zero]; exact h))⟩

/-- If `S / K` is a finite nontrivial Galois extension with `S` separably closed, then
`[S : K] = 2`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem finrank_eq_two_of_isGalois_of_isSepClosed {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] (h1 : 1 < Module.finrank K S) :
    Module.finrank K S = 2 := by
  have : NeZero (2 : K) := asRC_neZero_two h1
  have : NeZero (2 : S) := asRC_neZero_two_top (K := K)
  obtain ⟨i, hi⟩ := IsSepClosed.isSquare (-1 : S)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  let H0 : Subgroup (S ≃ₐ[K] S) :=
    { carrier := {τ | τ i = i}
      mul_mem' := fun {τ₁ τ₂} h₁ h₂ => by change (τ₁ * τ₂) i = i; rw [AlgEquiv.mul_apply, h₂, h₁]
      one_mem' := rfl
      inv_mem' := fun {τ} hτ => by
        change τ⁻¹ i = i
        calc τ⁻¹ i = τ⁻¹ (τ i) := by rw [hτ]
          _ = (τ⁻¹ * τ) i := rfl
          _ = i := by rw [inv_mul_cancel, AlgEquiv.one_apply] }
  have hH0 : H0 = ⊥ := by
    by_contra hne
    have hcard_gt : 1 < Nat.card H0 := by
      have hpos : 0 < Nat.card H0 := Nat.card_pos
      by_contra hle
      have h1H : Nat.card H0 = 1 := by omega
      have : Subsingleton H0 := (Nat.card_eq_one_iff_unique.mp h1H).1
      apply hne; ext τ; simp only [Subgroup.mem_bot]
      exact ⟨fun hτ => congrArg Subtype.val (Subsingleton.elim (⟨τ, hτ⟩ : H0) 1),
        fun hτ => hτ ▸ H0.one_mem⟩
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hcard_gt.ne'
    have hH0_dvd : Nat.card H0 ∣ Module.finrank K S := by
      rw [← IsGalois.card_aut_eq_finrank K S]
      exact ⟨H0.index, H0.card_mul_index.symm⟩
    obtain ⟨rfl, _⟩ := asRC_eq_two_of_prime_dvd_finrank hq (hqdvd.trans hH0_dvd)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨⟨σ, hσH0⟩, hσord⟩ := exists_prime_orderOf_dvd_card' 2 hqdvd
    have hσ2 : σ ^ 2 = 1 := by
      have h : ((⟨σ, hσH0⟩ : H0) ^ 2 : H0) = 1 := hσord ▸ pow_orderOf_eq_one (⟨σ, hσH0⟩ : H0)
      exact (SubmonoidClass.coe_pow (⟨σ, hσH0⟩ : H0) 2).symm.trans (congrArg Subtype.val h)
    have hσ_ne : σ ≠ 1 := fun h => by
      have h1' : (⟨σ, hσH0⟩ : H0) = 1 := Subtype.ext h
      rw [h1', orderOf_one] at hσord; omega
    have hσ_ord : orderOf σ = 2 := orderOf_eq_prime hσ2 hσ_ne
    let E : IntermediateField K S := IntermediateField.fixedField (Subgroup.zpowers σ)
    have : FiniteDimensional E S := FiniteDimensional.right K E S
    have hE2 : Module.finrank E S = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ_ord]
    have : NeZero (2 : E) := asRC_neZero_two_top (K := K)
    have hnot : ¬ IsSquare (-1 : E) := not_isSquare_neg_one_of_finrank_two_of_isSepClosed hE2
    have hiE : i ∈ E := (IntermediateField.mem_fixedField_iff (Subgroup.zpowers σ) i).mpr
      fun τ hτ => (Subgroup.zpowers_le.mpr hσH0) hτ
    exact hnot ⟨⟨i, hiE⟩, Subtype.ext hi⟩
  have hτ_pm : ∀ τ : S ≃ₐ[K] S, τ i = i ∨ τ i = -i := fun τ => by
    have hsq : (τ i) ^ 2 = i ^ 2 := by rw [← map_pow, hi2, map_neg, map_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hcard_gt : 1 < Nat.card (S ≃ₐ[K] S) := by rwa [IsGalois.card_aut_eq_finrank K S]
  obtain ⟨σ, hσ_ne⟩ : ∃ σ : S ≃ₐ[K] S, σ ≠ 1 := by
    by_contra! hall
    have : Subsingleton (S ≃ₐ[K] S) := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have := Nat.card_eq_one_iff_unique.mpr ⟨this, ⟨1⟩⟩
    omega
  have hall : ∀ τ : S ≃ₐ[K] S, τ = 1 ∨ τ = σ := fun τ => by
    by_cases hτ1 : τ = 1
    · exact Or.inl hτ1
    · right
      have hσi : σ i = -i := (hτ_pm σ).resolve_left fun h =>
        hσ_ne ((Subgroup.mem_bot (G := S ≃ₐ[K] S)).mp (hH0 ▸ h))
      have hτi : τ i = -i := (hτ_pm τ).resolve_left fun h =>
        hτ1 ((Subgroup.mem_bot (G := S ≃ₐ[K] S)).mp (hH0 ▸ h))
      have hmem : σ⁻¹ * τ ∈ H0 := by
        change (σ⁻¹ * τ) i = i
        rw [AlgEquiv.mul_apply, hτi, map_neg, show σ⁻¹ i = -i from by
          calc σ⁻¹ i = -σ⁻¹ (-i) := by rw [map_neg, neg_neg]
            _ = -σ⁻¹ (σ i) := by rw [hσi]
            _ = -((σ⁻¹ * σ) i) := rfl
            _ = -i := by rw [inv_mul_cancel, AlgEquiv.one_apply], neg_neg]
      have h1' : σ⁻¹ * τ = 1 := (Subgroup.mem_bot (G := S ≃ₐ[K] S)).mp (hH0 ▸ hmem)
      exact (inv_mul_eq_one.mp h1').symm
  classical
  have huniv : (Finset.univ : Finset (S ≃ₐ[K] S)) = {1, σ} := by ext τ; simp [hall τ]
  rw [← IsGalois.card_aut_eq_finrank K S, Nat.card_eq_fintype_card, ← Finset.card_univ,
    huniv, Finset.card_pair hσ_ne.symm]

private lemma asRC_quadratic_setup {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] (h1 : 1 < Module.finrank K S) :
    ∃ (i : S) (σ : S ≃ₐ[K] S),
      i ^ 2 = -1 ∧ (∀ c : K, algebraMap K S c ≠ i) ∧
      σ ≠ 1 ∧ σ ^ 2 = 1 ∧ σ i = -i ∧ (∀ τ : S ≃ₐ[K] S, τ = 1 ∨ τ = σ) := by
  have h2 : Module.finrank K S = 2 := finrank_eq_two_of_isGalois_of_isSepClosed h1
  have : NeZero (2 : K) := asRC_neZero_two h1
  have : NeZero (2 : S) := asRC_neZero_two_top (K := K)
  have hnot : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_finrank_two_of_isSepClosed h2
  obtain ⟨i, hi⟩ := IsSepClosed.isSquare (-1 : S)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have hi_not : ∀ c : K, algebraMap K S c ≠ i := fun c hc =>
    hnot ⟨c, (algebraMap K S).injective (by rw [map_neg, map_one, map_mul, hc, ← hi])⟩
  have hcard : Nat.card (S ≃ₐ[K] S) = 2 := by rw [IsGalois.card_aut_eq_finrank K S, h2]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hcard])
  have hσ2 : σ ^ 2 = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hσ_ne : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hσ; omega
  classical
  have huniv : (Finset.univ : Finset (S ≃ₐ[K] S)) = {1, σ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, Finset.card_pair hσ_ne.symm, ← Nat.card_eq_fintype_card, hcard])).symm
  have hall : ∀ τ : S ≃ₐ[K] S, τ = 1 ∨ τ = σ := fun τ => by
    simpa [huniv] using Finset.mem_univ τ
  have hσi : σ i = -i := by
    have hsq : (σ i) ^ 2 = i ^ 2 := by rw [← map_pow, hi2, map_neg, map_one]
    refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left fun hfix => ?_
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed i).mpr fun τ =>
      (hall τ).elim (fun h => h ▸ rfl) (fun h => h ▸ hfix)
    exact hi_not c hc
  exact ⟨i, σ, hi2, hi_not, hσ_ne, hσ2, hσi, hall⟩

/-- If `S / K` is a finite nontrivial Galois extension with `S` separably closed, then `K` is
semireal (i.e. `-1` is not a sum of squares in `K`).
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem isSemireal_of_isGalois_of_isSepClosed {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] (h1 : 1 < Module.finrank K S) :
    IsSemireal K := by
  have h2 : Module.finrank K S = 2 := finrank_eq_two_of_isGalois_of_isSepClosed h1
  have : NeZero (2 : K) := asRC_neZero_two h1
  have : NeZero (2 : S) := asRC_neZero_two_top (K := K)
  have hnot : ¬ IsSquare (-1 : K) := not_isSquare_neg_one_of_finrank_two_of_isSepClosed h2
  obtain ⟨i, σ, hi2, _, hσ_ne, _, hσi, hall⟩ := asRC_quadratic_setup h1
  classical
  have huniv : (Finset.univ : Finset (S ≃ₐ[K] S)) = {1, σ} := by ext τ; simp [hall τ]
  have hsum2 : ∀ u v : K, IsSquare (u ^ 2 + v ^ 2) := fun u v => by
    let z : S := algebraMap K S u + algebraMap K S v * i
    obtain ⟨w, hw⟩ := IsSepClosed.isSquare z
    have hnorm : Algebra.norm K z = u ^ 2 + v ^ 2 := by
      apply (algebraMap K S).injective
      rw [Algebra.norm_eq_prod_automorphisms K z, huniv, Finset.prod_pair hσ_ne.symm,
        AlgEquiv.one_apply]
      have hσz : σ z = algebraMap K S u - algebraMap K S v * i := by
        simp only [z, map_add, map_mul, AlgEquiv.commutes, hσi, mul_neg, sub_eq_add_neg]
      rw [hσz, map_add, map_pow, map_pow]
      calc (algebraMap K S u + algebraMap K S v * i) *
            (algebraMap K S u - algebraMap K S v * i)
          = algebraMap K S u ^ 2 - algebraMap K S v ^ 2 * i ^ 2 := by ring
        _ = algebraMap K S u ^ 2 + algebraMap K S v ^ 2 := by rw [hi2]; ring
    exact ⟨Algebra.norm K w, by rw [← hnorm, hw, map_mul]⟩
  have hsq_of_sumSq : ∀ {x : K}, IsSumSq x → IsSquare x := by
    intro x hx
    induction hx using IsSumSq.rec' with
    | zero => exact ⟨0, by ring⟩
    | sq_add hx _ ih =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := ih
      simpa only [sq] using hsum2 u v
  exact IsSemireal.of_not_isSumSq_neg_one fun h => hnot (hsq_of_sumSq h)

/-- If `S / K` is a finite nontrivial Galois extension with `S` separably closed, then `K` is
real closed.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem isRealClosed_of_isGalois_of_isSepClosed {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] (h1 : 1 < Module.finrank K S) :
    IsRealClosed K := by
  have h2 : Module.finrank K S = 2 := finrank_eq_two_of_isGalois_of_isSepClosed h1
  have hsemi : IsSemireal K := isSemireal_of_isGalois_of_isSepClosed h1
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have : IsAlgClosed S := IsSepClosed.isAlgClosed_of_perfectField S
  obtain ⟨i, σ, hi2, hi_not, _, hσ2, hσi, hall⟩ := asRC_quadratic_setup h1
  have hi_ne : i ≠ 0 := fun h0 => by
    rw [h0, zero_pow two_ne_zero] at hi2; exact one_ne_zero (neg_eq_zero.mp hi2.symm)
  refine
    { toIsSemireal := hsemi
      isSquare_or_isSquare_neg := fun x => ?_
      exists_isRoot_of_odd_natDegree := ?_ }
  · obtain ⟨w, hw⟩ := IsAlgClosed.isSquare (algebraMap K S x)
    have hσσ : σ (σ w) = w := by
      rw [← AlgEquiv.mul_apply, ← pow_two, hσ2, AlgEquiv.one_apply]
    let uS : S := (w + σ w) / 2
    let vS : S := (w - σ w) / (2 * i)
    have hσu : σ uS = uS := by simp only [uS, map_div₀, map_add, map_ofNat, hσσ, add_comm]
    have hσv : σ vS = vS := by
      simp only [vS, map_div₀, map_sub, map_mul, map_ofNat, hσσ, hσi, mul_neg]
      rw [div_neg, ← neg_div, neg_sub]
    obtain ⟨u, hu⟩ := (IsGalois.mem_range_algebraMap_iff_fixed uS).mpr fun τ =>
      (hall τ).elim (fun h => h ▸ rfl) (fun h => h ▸ hσu)
    obtain ⟨v, hv⟩ := (IsGalois.mem_range_algebraMap_iff_fixed vS).mpr fun τ =>
      (hall τ).elim (fun h => h ▸ rfl) (fun h => h ▸ hσv)
    have hw_eq : w = algebraMap K S u + algebraMap K S v * i := by
      rw [hu, hv]; dsimp only [uS, vS]; field_simp; ring
    have hx_eq : algebraMap K S (x - (u ^ 2 - v ^ 2)) = algebraMap K S (2 * u * v) * i := by
      rw [map_sub, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat, hw, hw_eq]
      linear_combination (algebraMap K S v) ^ 2 * hi2
    have huv : 2 * u * v = 0 := by
      by_contra hne
      refine hi_not ((x - (u ^ 2 - v ^ 2)) / (2 * u * v)) ?_
      rw [map_div₀, hx_eq,
        mul_div_cancel_left₀ i ((map_ne_zero_iff _ (algebraMap K S).injective).mpr hne)]
    have huv' : u = 0 ∨ v = 0 := by
      rcases mul_eq_zero.mp huv with h2u | hv0
      · exact Or.inl ((mul_eq_zero.mp h2u).resolve_left two_ne_zero)
      · exact Or.inr hv0
    rcases huv' with hu0 | hv0
    · right
      have h0 : x - (u ^ 2 - v ^ 2) = 0 := (algebraMap K S).injective (by
        rw [hx_eq, hu0, mul_zero, zero_mul, map_zero, zero_mul])
      exact ⟨v, by rw [hu0] at h0; linear_combination -h0⟩
    · left
      have h0 : x - (u ^ 2 - v ^ 2) = 0 := (algebraMap K S).injective (by
        rw [hx_eq, hv0, mul_zero, map_zero, zero_mul])
      exact ⟨u, by rw [hv0] at h0; linear_combination h0⟩
  · intro f hf
    generalize hn : f.natDegree = n
    induction n using Nat.strong_induction_on generalizing f with
    | h n ih =>
      subst hn
      have hf_ne : f ≠ 0 := fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hf; exact Nat.not_odd_zero hf
      have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 => by
        rw [h0] at hf; exact Nat.not_odd_zero hf
      by_cases hirr : Irreducible f
      · obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero S f
          (Polynomial.degree_pos_of_irreducible hirr).ne'
        have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
        obtain ⟨q, hq⟩ := minpoly.dvd K α hα
        have hq_unit : IsUnit q :=
          (hirr.isUnit_or_isUnit hq).resolve_left (minpoly.irreducible hint).not_isUnit
        have hdeg_eq : f.natDegree = (minpoly K α).natDegree := by
          rw [hq, Polynomial.natDegree_mul (minpoly.ne_zero hint) hq_unit.ne_zero,
            Polynomial.natDegree_eq_zero_of_isUnit hq_unit, add_zero]
        have hdvd2 : f.natDegree ∣ 2 := by
          rw [hdeg_eq, ← h2]; exact minpoly.degree_dvd hint
        have hdeg1 : f.natDegree = 1 :=
          (Nat.prime_two.eq_one_or_self_of_dvd _ hdvd2).resolve_right fun h => by
            rw [h] at hf; exact (by decide : ¬ Odd 2) hf
        have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1.le
        have hlc : f.coeff 1 ≠ 0 := by
          rw [← hdeg1]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
        have hr : (Polynomial.C (f.coeff 1) * Polynomial.X +
            Polynomial.C (f.coeff 0)).eval (-f.coeff 0 / f.coeff 1) = 0 := by
          rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_C, mul_div_cancel₀ _ hlc, neg_add_cancel]
        exact ⟨-f.coeff 0 / f.coeff 1, by rwa [← hlin] at hr⟩
      · have hnu : ¬ IsUnit f := fun hu =>
          hf_pos.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu)
        rw [irreducible_iff] at hirr; push Not at hirr
        obtain ⟨g, h, hgh, hgnu, hhnu⟩ := hirr hnu
        have hg_ne : g ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, zero_mul])
        have hh_ne : h ≠ 0 := fun h0 => hf_ne (by rw [hgh, h0, mul_zero])
        have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 => by
          have hgc := Polynomial.eq_C_of_natDegree_eq_zero h0
          have hc0 : g.coeff 0 ≠ 0 := fun hc => hg_ne (by rw [hgc, hc, map_zero])
          exact hgnu (hgc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
        have hh_pos : 0 < h.natDegree := Nat.pos_of_ne_zero fun h0 => by
          have hhc := Polynomial.eq_C_of_natDegree_eq_zero h0
          have hc0 : h.coeff 0 ≠ 0 := fun hc => hh_ne (by rw [hhc, hc, map_zero])
          exact hhnu (hhc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
        have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
          rw [hgh, Polynomial.natDegree_mul hg_ne hh_ne]
        have hodd_or : Odd g.natDegree ∨ Odd h.natDegree := by
          rcases Nat.even_or_odd g.natDegree with ⟨k, hk⟩ | hg_odd
          · right
            rcases Nat.even_or_odd h.natDegree with ⟨m, hm⟩ | hh_odd
            · exfalso; obtain ⟨r, hr⟩ := hf; omega
            · exact hh_odd
          · exact Or.inl hg_odd
        rcases hodd_or with hg_odd | hh_odd
        · obtain ⟨x, hx⟩ := ih g.natDegree (by omega) hg_odd rfl
          exact ⟨x, by rw [Polynomial.IsRoot.def, hgh, Polynomial.eval_mul, hx, zero_mul]⟩
        · obtain ⟨x, hx⟩ := ih h.natDegree (by omega) hh_odd rfl
          exact ⟨x, by rw [Polynomial.IsRoot.def, hgh, Polynomial.eval_mul, hx, mul_zero]⟩

/-! ### Part 2: General finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` -/

private lemma asRC_artinSchreier_of_isSepClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) :
    CharZero K ∧ IsRealClosed K ∧ IsAlgClosed L ∧ Module.finrank K L = 2 ∧
      ∃ i : L, i ^ 2 = -1 ∧ IntermediateField.adjoin K {i} = ⊤ := by
  let S : IntermediateField K L := separableClosure K L
  have : IsSepClosure K S := separableClosure.isSepClosure K L
  have : IsSepClosed S := IsSepClosure.sep_closed K
  have : IsGalois K S := IsSepClosure.isGalois
  have : FiniteDimensional K S := Module.Finite.of_injective S.val.toLinearMap S.val.injective
  have hS_ne_bot : S ≠ ⊥ := fun h => hK ((IsSepClosed.separableClosure_eq_bot_iff K L).mp h)
  have hS_ne_one : Module.finrank K S ≠ 1 := fun h =>
    hS_ne_bot (IntermediateField.finrank_eq_one_iff.mp h)
  have hS_gt : 1 < Module.finrank K S := lt_of_le_of_ne Module.finrank_pos hS_ne_one.symm
  have hrc : IsRealClosed K := isRealClosed_of_isGalois_of_isSepClosed hS_gt
  have hcz : CharZero K := inferInstance
  have hS2 : Module.finrank K S = 2 := finrank_eq_two_of_isGalois_of_isSepClosed hS_gt
  have : Algebra.IsSeparable K L := (Algebra.IsAlgebraic.of_finite K L).isSeparable_of_perfectField
  have hStop : S = ⊤ := (separableClosure.eq_top_iff K L).mpr inferInstance
  have hL2 : Module.finrank K L = 2 := by
    rw [← IntermediateField.finrank_top' (F := K) (E := L), ← hStop, hS2]
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have halgL : IsAlgClosed L := IsSepClosed.isAlgClosed_of_perfectField L
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : L)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have hi_not : i ∉ (⊥ : IntermediateField K L) := fun hmem => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hmem
    exact IsSemireal.not_isSumSq_neg_one K (IsSquare.isSumSq ⟨c, (algebraMap K L).injective
      (by rw [map_neg, map_one, map_mul, hc, ← hi])⟩)
  let M : IntermediateField K L := IntermediateField.adjoin K {i}
  have hM_ne_bot : M ≠ ⊥ := fun h => hi_not (h ▸ IntermediateField.mem_adjoin_simple_self K i)
  have hM_ne_one : Module.finrank K M ≠ 1 := fun h =>
    hM_ne_bot (IntermediateField.finrank_eq_one_iff.mp h)
  have hM_dvd : Module.finrank K M ∣ 2 := by
    rw [← hL2]; exact ⟨Module.finrank M L, (Module.finrank_mul_finrank K M L).symm⟩
  have hM2 : Module.finrank K M = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ hM_dvd).resolve_left hM_ne_one
  have hML : Module.finrank M L = 1 := by
    have hmul := Module.finrank_mul_finrank K M L
    rw [hM2, hL2] at hmul
    omega
  exact ⟨hcz, hrc, halgL, hL2, i, hi2, IntermediateField.finrank_eq_one_iff_eq_top.mp hML⟩

/-- A finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` has `CharZero K`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem charZero_of_isSepClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) : CharZero K :=
  (asRC_artinSchreier_of_isSepClosed (L := L) hK).1

/-- A finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` has `IsRealClosed K`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem isRealClosed_of_isSepClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) : IsRealClosed K :=
  (asRC_artinSchreier_of_isSepClosed (L := L) hK).2.1

/-- A finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` has `IsAlgClosed L`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem isAlgClosed_of_isSepClosed_of_finiteDimensional {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) :
    IsAlgClosed L := (asRC_artinSchreier_of_isSepClosed hK).2.2.1

/-- A finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` has `[L : K] = 2`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem finrank_eq_two_of_isSepClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) : Module.finrank K L = 2 :=
  (asRC_artinSchreier_of_isSepClosed hK).2.2.2.1

/-- A finite extension `L / K` with `IsSepClosed L` and `¬ IsSepClosed K` is `K(i)` (`i^2 = -1`).
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem exists_sq_eq_neg_one_adjoin_eq_top_of_isSepClosed {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) :
    ∃ i : L, i ^ 2 = -1 ∧ IntermediateField.adjoin K {i} = ⊤ :=
  (asRC_artinSchreier_of_isSepClosed hK).2.2.2.2

/-- The Artin–Schreier theorem for finite extensions into a separably closed field `L` over a
non-separably-closed base field `K`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem artinSchreier_of_isSepClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsSepClosed L] (hK : ¬ IsSepClosed K) :
    CharZero K ∧ IsRealClosed K ∧ IsAlgClosed L ∧ Module.finrank K L = 2 ∧
      ∃ i : L, i ^ 2 = -1 ∧ IntermediateField.adjoin K {i} = ⊤ :=
  asRC_artinSchreier_of_isSepClosed hK

/-! ### Part 3: Classical `IsAlgClosed L` and `AlgebraicClosure K` forms -/

/-- A finite nontrivial extension `L / K` with `L` algebraically closed cannot have `K` separably
closed.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem not_isSepClosed_of_isAlgClosed_of_one_lt_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsAlgClosed L] (h : 1 < Module.finrank K L) :
    ¬ IsSepClosed K := by
  intro hsepK
  rcases CharP.exists' K with _ | ⟨p, hp_fact, _⟩
  · have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
    have htop : (⊤ : IntermediateField K L) = ⊥ :=
      IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic ⊤
    have h1 : Module.finrank K L = 1 := by
      rw [← IntermediateField.finrank_top' (F := K) (E := L), htop, IntermediateField.finrank_bot]
    omega
  · have hp : p.Prime := hp_fact.out
    have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have : IsPurelyInseparable K L := inferInstance
    have hnot_surj : ¬ Function.Surjective (algebraMap K L) := fun hsurj => by
      have htop : (⊤ : IntermediateField K L) = ⊥ :=
        bot_unique fun x _ => IntermediateField.mem_bot.mpr (hsurj x)
      have h1 : Module.finrank K L = 1 := by
        rw [← IntermediateField.finrank_top' (F := K) (E := L), htop, IntermediateField.finrank_bot]
      omega
    obtain ⟨x, hx⟩ : ∃ x : L, x ∉ (algebraMap K L).range := by
      by_contra! hall; exact hnot_surj fun y => hall y
    classical
    have hex : ∃ m : ℕ, x ^ p ^ m ∈ (algebraMap K L).range :=
      IsPurelyInseparable.pow_mem K p x
    let m := Nat.find hex
    have hm : x ^ p ^ m ∈ (algebraMap K L).range := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 =>
      hx (by simpa [h0] using hm)
    let y : L := x ^ p ^ (m - 1)
    have hy_not : y ∉ (algebraMap K L).range :=
      Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
    have hyp : y ^ p ∈ (algebraMap K L).range := by
      simpa only [y, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos] using hm
    obtain ⟨a, ha⟩ := hyp
    have hno : ∀ c : K, c ^ p ≠ a := fun c hc => by
      have hsub : (y - algebraMap K L c) ^ p = 0 := by
        rw [sub_pow_char, ← map_pow, hc, ha, sub_self]
      have hyc : y = algebraMap K L c := sub_eq_zero.mp ((pow_eq_zero_iff hp.ne_zero).mp hsub)
      exact hy_not ⟨c, hyc.symm⟩
    have hpow_gt : ∀ k : ℕ, k < p ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        calc k + 1 ≤ p ^ k := ih
          _ < p ^ k * p := lt_mul_of_one_lt_right (pow_pos hp.pos k) hp.one_lt
          _ = p ^ (k + 1) := (pow_succ p k).symm
    let n := Module.finrank K L
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) (pow_pos hp.pos n)
    obtain ⟨r, b, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C K p z
    have hdeg_r : (minpoly K z).natDegree = p ^ r := by
      rw [hmin, Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    have hr_le : p ^ r ≤ n := Nat.le_of_dvd Module.finrank_pos
      (hdeg_r ▸ minpoly.degree_dvd (Algebra.IsIntegral.isIntegral z))
    have hr_lt : r < n := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hr_le.trans_lt (hpow_gt n))
    have hz_pow : z ^ p ^ r = algebraMap K L b := by
      have h0 := minpoly.aeval K z
      rw [hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at h0
      exact h0
    have ha_eq : a = b ^ p ^ (n - r) := by
      apply (algebraMap K L).injective
      rw [map_pow, ← hz_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hr_lt.le, hz]
    have hnr : 1 ≤ n - r := by omega
    refine hno (b ^ p ^ (n - r - 1)) ?_
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hnr, ← ha_eq]

/-- The classical Artin–Schreier theorem: if `L / K` is a finite nontrivial extension with `L`
algebraically closed, then `CharZero K`, `IsRealClosed K`, `[L : K] = 2`, and `L = K(i)` for some
`i ∈ L` with `i ^ 2 = -1`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem artinSchreier_of_isAlgClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAlgClosed L] (h : 1 < Module.finrank K L) :
    CharZero K ∧ IsRealClosed K ∧ Module.finrank K L = 2 ∧
      ∃ i : L, i ^ 2 = -1 ∧ IntermediateField.adjoin K {i} = ⊤ := by
  obtain ⟨h1, h2, _, h4, h5⟩ := artinSchreier_of_isSepClosed (L := L)
    (not_isSepClosed_of_isAlgClosed_of_one_lt_finrank h)
  exact ⟨h1, h2, h4, h5⟩

/-- A finite nontrivial extension `L / K` with `IsAlgClosed L` has `IsRealClosed K`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem isRealClosed_of_isAlgClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAlgClosed L] (h : 1 < Module.finrank K L) :
    IsRealClosed K := (artinSchreier_of_isAlgClosed (L := L) h).2.1

/-- A finite nontrivial extension `L / K` with `IsAlgClosed L` has `[L : K] = 2`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem finrank_eq_two_of_isAlgClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAlgClosed L] (h : 1 < Module.finrank K L) :
    Module.finrank K L = 2 := (artinSchreier_of_isAlgClosed h).2.2.1

/-- The Artin–Schreier theorem for `AlgebraicClosure K`: if `[AlgebraicClosure K : K]` is finite
and greater than `1`, then `CharZero K`, `IsRealClosed K`, `[AlgebraicClosure K : K] = 2`, and
`AlgebraicClosure K = K(i)` for some `i` with `i ^ 2 = -1`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem artinSchreier_algebraicClosure {K : Type*} [Field K]
    [FiniteDimensional K (AlgebraicClosure K)] (h : 1 < Module.finrank K (AlgebraicClosure K)) :
    CharZero K ∧ IsRealClosed K ∧ Module.finrank K (AlgebraicClosure K) = 2 ∧
      ∃ i : AlgebraicClosure K, i ^ 2 = -1 ∧ IntermediateField.adjoin K {i} = ⊤ :=
  artinSchreier_of_isAlgClosed h

end ArtinSchreierRealClosed

end
