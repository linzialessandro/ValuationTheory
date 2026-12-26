/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Trace.Basic
public import ValuationTheory.Tame.AdditivePolynomial

/-!
# Kaplansky's characterization of `p`-closed fields (Kuhlmann, §13.11, Theorem 13.51)

For a field `K` of prime characteristic `p`, `K` is `p`-closed (additively closed) if and only if
`K` admits no finite extension of degree divisible by `p`.

## Main results

* `ValuativeRel.exists_root_of_forall_not_dvd_finrank`: if `K` admits no finite extension of
  degree divisible by `p`, then `K` is `p`-closed (the "⇐" direction).
* `ValuativeRel.not_dvd_finrank_of_isPClosed`: if `K` is `p`-closed, then `K` admits no finite
  extension of degree divisible by `p` (the "⇒" direction, due to David Leep).
* `ValuativeRel.isPClosed_iff_forall_not_dvd_finrank`: Kuhlmann, Theorem 13.51.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11, Theorem 13.51.
-/

@[expose] public section

open Polynomial

universe u

namespace ValuativeRel

/-- **Kuhlmann, Theorem 13.51 ("⇐")**: if a field `K` of prime characteristic `p` admits no
finite extension of degree divisible by `p`, then `K` is `p`-closed. -/
theorem exists_root_of_forall_not_dvd_finrank (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K]
    [CharP K p]
    (hK : ∀ (L : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K L → ¬ p ∣ Module.finrank K L) :
    IsPClosed p K := by
  intro A hA hA0 c
  set f : K[X] := A - C c
  have hf_deg : f.natDegree = A.natDegree := by
    have hlt : (-C c).natDegree < A.natDegree := by
      rw [natDegree_neg, natDegree_C]
      exact hA.1.natDegree_pos hp.out.pos hA0
    dsimp only [f]
    rw [sub_eq_add_neg]
    exact natDegree_add_eq_left_of_natDegree_lt hlt
  have hf_pos : 0 < f.natDegree := hf_deg ▸ hA.1.natDegree_pos hp.out.pos hA0
  have hf0 : f ≠ 0 := hA.1.sub_C_ne_zero hp.out.pos hA0 c
  have hfnunit : ¬ IsUnit f := fun hu ↦ hf_pos.ne' (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨h₀, hh₀_irr, hh₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hfnunit hf0
  set h : K[X] := h₀ * C h₀.leadingCoeff⁻¹
  have hh_monic : h.Monic := monic_mul_leadingCoeff_inv hh₀_irr.ne_zero
  have hh_irr : Irreducible h := irreducible_mul_leadingCoeff_inv.mpr hh₀_irr
  have hh_dvd : h ∣ f := by
    obtain ⟨q, hq⟩ := hh₀_dvd
    refine ⟨C h₀.leadingCoeff * q, ?_⟩
    dsimp only [h]
    calc f = h₀ * q := hq
      _ = h₀ * (C (h₀.leadingCoeff⁻¹ * h₀.leadingCoeff) * q) := by
          rw [inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hh₀_irr.ne_zero), C_1, one_mul]
      _ = h₀ * C h₀.leadingCoeff⁻¹ * (C h₀.leadingCoeff * q) := by rw [C_mul]; ring
  let Kbar := AlgebraicClosure K
  let i : K →+* Kbar := algebraMap K Kbar
  have hh_deg_ne : h.degree ≠ 0 := ne_of_gt (degree_pos_of_irreducible hh_irr)
  obtain ⟨b, hb_eval₂⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective i i.injective h hh_deg_ne
  have hb_aeval : aeval b h = 0 := hb_eval₂
  have hb_int : IsIntegral K b := ⟨h, hh_monic, hb_aeval⟩
  have hmin : h = minpoly K b := minpoly.eq_of_irreducible_of_monic hh_irr hb_aeval hh_monic
  have hd_ndvd : ¬ p ∣ h.natDegree := by
    have hfin := IntermediateField.adjoin.finiteDimensional hb_int
    have hfr := IntermediateField.adjoin.finrank hb_int
    rw [hmin, ← hfr]
    exact hK (IntermediateField.adjoin K {b}) hfin
  set d : ℕ := h.natDegree
  set hbar : Kbar[X] := h.map i
  have hcard : hbar.roots.card = d :=
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective h i.injective
  have hnext : hbar.nextCoeff = -hbar.roots.sum :=
    (IsAlgClosed.splits hbar).nextCoeff_eq_neg_sum_roots_of_monic (hh_monic.map i)
  have hnext_map : hbar.nextCoeff = i h.nextCoeff := by
    simp only [nextCoeff, hbar, natDegree_map_eq_of_injective i.injective, coeff_map]
    split_ifs <;> simp
  have hsum_eq : hbar.roots.sum = i (-h.nextCoeff) := by
    rw [map_neg, ← hnext_map, hnext, neg_neg]
  have hb_f : f.eval₂ i b = 0 := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero i b hh_dvd hb_eval₂
  have hb_A : A.eval₂ i b = i c := by
    have : A.eval₂ i b - i c = 0 := by simpa only [f, eval₂_sub, eval₂_C] using hb_f
    exact sub_eq_zero.mp this
  have hr_sub : ∀ r ∈ hbar.roots, A.eval₂ i (r - b) = 0 := by
    intro r hr
    have hr_h : h.eval₂ i r = 0 := by
      rw [eval₂_eq_eval_map]
      exact (mem_roots (hh_monic.map i).ne_zero).mp hr
    have hr_f : f.eval₂ i r = 0 := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero i r hh_dvd hr_h
    have hr_A : A.eval₂ i r = i c := by
      have : A.eval₂ i r - i c = 0 := by simpa only [f, eval₂_sub, eval₂_C] using hr_f
      exact sub_eq_zero.mp this
    rw [hA.eval₂_sub, hr_A, hb_A, sub_self]
  set s : Kbar := (hbar.roots.map (· - b)).sum
  have hs_root : A.eval₂ i s = 0 := by
    have hsum_root : ∀ m : Multiset Kbar,
        (∀ y ∈ m, A.eval₂ i y = 0) → A.eval₂ i m.sum = 0 := by
      intro m
      induction m using Multiset.induction_on with
      | empty => intro _; simpa using hA.eval₂_zero i
      | cons y m ih =>
        intro hm
        rw [Multiset.sum_cons, hA.eval₂_add, hm y (Multiset.mem_cons_self y m), zero_add]
        exact ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
    refine hsum_root _ fun y hy ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact hr_sub r hr
  have hdecomp : hbar.roots.sum = s + (d : Kbar) * b := by
    have hsum_decomp : ∀ m : Multiset Kbar,
        m.sum = (m.map (· - b)).sum + (m.card : Kbar) * b := by
      intro m
      induction m using Multiset.induction_on with
      | empty => simp
      | cons r m ih =>
        rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          Multiset.card_cons, Nat.cast_succ, ih]
        ring
    simpa only [s, hcard] using hsum_decomp hbar.roots
  have hd_ne : (d : K) ≠ 0 := fun h0 ↦ hd_ndvd ((CharP.cast_eq_zero_iff K p d).mp h0)
  have hd_ne' : (d : Kbar) ≠ 0 := fun h0 ↦
    hd_ne (i.injective (by simpa only [map_natCast, map_zero] using h0))
  set x : K := (d : K)⁻¹ * (-h.nextCoeff)
  have hix : i x = b + (d : Kbar)⁻¹ * s := by
    dsimp only [x]
    rw [map_mul, map_inv₀, map_natCast, ← hsum_eq, hdecomp, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hd_ne', one_mul, add_comm]
  have hinv_cast : (d : Kbar)⁻¹ = ZMod.castHom (dvd_refl p) Kbar (d : ZMod p)⁻¹ := by
    rw [map_inv₀, map_natCast]
  have hds_root : A.eval₂ i ((d : Kbar)⁻¹ * s) = 0 := by
    rw [hinv_cast, hA.eval₂_zmod_mul i (d : ZMod p)⁻¹ s, hs_root, mul_zero]
  have hAx : A.eval₂ i (i x) = i c := by
    rw [hix, hA.eval₂_add, hds_root, add_zero, hb_A]
  rw [eval₂_at_apply] at hAx
  refine ⟨x, ?_⟩
  dsimp only [f]
  rw [eval_sub, eval_C, sub_eq_zero]
  exact i.injective hAx

/-- David Leep's argument for a finite Galois extension `M / K`: if `K` is `p`-closed of
characteristic `p`, then `p ∤ [M : K]`. -/
private theorem not_dvd_finrank_of_isGalois (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K]
    [CharP K p] (hK : IsPClosed p K) (M : Type*) [Field M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] :
    ¬ p ∣ Module.finrank K M := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K M).injective p
  set n : ℕ := Module.finrank K M
  have hcard_gal : Fintype.card (M ≃ₐ[K] M) = n :=
    Fintype.card_eq_nat_card.trans (IsGalois.card_aut_eq_finrank K M)
  let b := IsGalois.normalBasis K M
  set b₁ : M := b 1
  have hb_apply : ∀ σ : M ≃ₐ[K] M, b σ = σ b₁ := fun σ ↦ IsGalois.normalBasis_apply σ
  have htr_ne : Algebra.trace K M b₁ ≠ 0 := by
    intro h0
    have hsum : ∑ σ : M ≃ₐ[K] M, (1 : K) • b σ = 0 := by
      simp_rw [one_smul, hb_apply]
      rw [← trace_eq_sum_automorphisms b₁, h0, map_zero]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp b.linearIndependent (fun _ ↦ (1 : K))
      hsum 1)
  let v : Option (Fin n) → M
    | none => 1
    | some i => b₁ ^ (p ^ (i : ℕ))
  have hnot_li : ¬ LinearIndependent K v := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_option, Fintype.card_fin] at hle
    omega
  obtain ⟨g, hg_sum, x₀, hx₀⟩ := Fintype.not_linearIndependent_iff.mp hnot_li
  rw [Fintype.sum_option] at hg_sum
  let e : K := -g none
  let A : K[X] := ∑ i : Fin n, C (g (some i)) * X ^ (p ^ (i : ℕ))
  have hA_add : IsAdditivePolynomial p A := by
    suffices ∀ t : Finset (Fin n),
        IsAdditivePolynomial p (∑ i ∈ t, C (g (some i)) * X ^ (p ^ (i : ℕ))) from
      this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using isAdditivePolynomial_zero
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (isAdditivePolynomial_C_mul_X_pow_pow hp.out.pos (g (some a)) a).add ih
  have hA_supp : ∀ m ∈ A.support, ∃ i ≤ n - 1, m = p ^ i := by
    intro m hm
    rw [mem_support_iff, finsetSum_coeff] at hm
    by_contra! hall
    apply hm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_contra hi
    exact hall i (Nat.le_sub_one_of_lt i.isLt) (mem_support_C_mul_X_pow (mem_support_iff.mpr hi))
  have hA_coeff : ∀ j : Fin n, A.coeff (p ^ (j : ℕ)) = g (some j) := by
    intro j
    rw [finsetSum_coeff, Finset.sum_eq_single j]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro i _ hij
      have hne : p ^ (j : ℕ) ≠ p ^ (i : ℕ) := by
        intro heq
        rcases lt_trichotomy (j : ℕ) (i : ℕ) with hlt | hjeq | hlt
        · exact (Nat.pow_lt_pow_right hp.out.one_lt hlt).ne heq
        · exact hij (Fin.ext hjeq.symm)
        · exact (Nat.pow_lt_pow_right hp.out.one_lt hlt).ne heq.symm
      simp [coeff_C_mul, coeff_X_pow, hne]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hA0 : A ≠ 0 := by
    intro hA_eq
    have hgs : ∀ j : Fin n, g (some j) = 0 := fun j ↦ by
      rw [← hA_coeff j, hA_eq, coeff_zero]
    have hgn : g none = 0 := by
      have hsum0 : ∑ i : Fin n, g (some i) • v (some i) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hgs i, zero_smul]
      have h0 : g none • (1 : M) = 0 := by
        have h := hg_sum
        rw [hsum0, add_zero] at h
        exact h
      rw [Algebra.smul_def, mul_one] at h0
      exact (algebraMap K M).injective (by rw [h0, map_zero])
    cases x₀ with
    | none => exact hx₀ hgn
    | some j => exact hx₀ (hgs j)
  have hAb₁ : aeval b₁ (A - C e) = 0 := by
    have hsum_aeval : aeval b₁ A = ∑ i : Fin n, g (some i) • b₁ ^ (p ^ (i : ℕ)) := by
      dsimp only [A]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def]
    have h1 : algebraMap K M e = -(g none • (1 : M)) := by
      dsimp only [e]
      rw [map_neg, Algebra.smul_def, mul_one]
    rw [map_sub, aeval_C, hsum_aeval, h1, sub_neg_eq_add, add_comm]
    exact hg_sum
  have hconj : ∀ σ : M ≃ₐ[K] M, aeval (σ b₁) (A - C e) = 0 := fun σ ↦ by
    change aeval (σ.toAlgHom b₁) (A - C e) = 0
    rw [aeval_algHom_apply, hAb₁, map_zero]
  let AM : M[X] := A.map (algebraMap K M)
  have hAM_add : IsAdditivePolynomial p AM := hA_add.map (algebraMap K M)
  have hAM0 : AM ≠ 0 := Polynomial.map_ne_zero hA0
  have hAM_supp : ∀ m ∈ AM.support, ∃ i ≤ n - 1, m = p ^ i := by
    intro m hm
    rw [mem_support_iff, coeff_map] at hm
    exact hA_supp m (mem_support_iff.mpr fun h0 ↦ hm (by rw [h0, map_zero]))
  have hAb₁_eval : (AM - C (algebraMap K M e)).eval b₁ = 0 := by
    dsimp only [AM]
    rw [← map_C, ← Polynomial.map_sub, eval_map_algebraMap]
    exact hAb₁
  have hdiff_root : ∀ σ : M ≃ₐ[K] M, AM.eval (σ b₁ - b₁) = 0 := fun σ ↦ by
    have hσ : (AM - C (algebraMap K M e)).eval (σ b₁) = 0 := by
      dsimp only [AM]
      rw [← map_C, ← Polynomial.map_sub, eval_map_algebraMap]
      exact hconj σ
    exact hAM_add.eval_sub_eq_zero_of_eval_sub_C_eq_zero hAb₁_eval hσ
  let S : Finset (M ≃ₐ[K] M) := Finset.univ.erase 1
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_gal]
  have hS_li : ∀ c : S → K, (∑ τ : S, c τ • (τ.1 b₁ - b₁)) = 0 → ∀ τ : S, c τ = 0 := by
    intro c hc τ
    let c' : (M ≃ₐ[K] M) → K := fun σ ↦ if h : σ ∈ S then c ⟨σ, h⟩ else -(∑ σ' : S, c σ')
    have hsum' : ∑ σ : M ≃ₐ[K] M, c' σ • b σ = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : M ≃ₐ[K] M))]
      have hnot : (1 : M ≃ₐ[K] M) ∉ S := Finset.notMem_erase _ _
      have h1 : c' 1 • b 1 = -(∑ σ' : S, c σ') • b₁ := by simp [c', hnot, b₁]
      have h2 : ∑ σ ∈ S, c' σ • b σ = ∑ σ' : S, c σ' • σ'.1 b₁ := by
        rw [← Finset.sum_coe_sort S (fun σ ↦ c' σ • b σ)]
        refine Finset.sum_congr rfl fun σ' _ ↦ ?_
        simp [c', σ'.2, hb_apply]
      change c' 1 • b 1 + ∑ σ ∈ S, c' σ • b σ = 0
      rw [h1, h2]
      calc -(∑ σ' : S, c σ') • b₁ + ∑ σ' : S, c σ' • σ'.1 b₁
          = ∑ σ' : S, c σ' • σ'.1 b₁ - ∑ σ' : S, c σ' • b₁ := by
              rw [neg_smul, Finset.sum_smul, ← sub_eq_neg_add]
        _ = ∑ σ' : S, c σ' • (σ'.1 b₁ - b₁) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun σ' _ ↦ (smul_sub _ _ _).symm
        _ = 0 := hc
    have hzero := Fintype.linearIndependent_iff.mp b.linearIndependent c' hsum' τ.1
    simpa [c', τ.2] using hzero
  let φ : (S → ZMod p) → M :=
    fun m ↦ ∑ τ : S, (ZMod.castHom (dvd_refl p) K (m τ)) • (τ.1 b₁ - b₁)
  have hφ_inj : Function.Injective φ := by
    intro m₁ m₂ hm
    have hsub : ∑ τ : S,
        (ZMod.castHom (dvd_refl p) K (m₁ τ - m₂ τ)) • (τ.1 b₁ - b₁) = 0 := by
      have : φ m₁ - φ m₂ = 0 := sub_eq_zero.mpr hm
      dsimp only [φ] at this
      rw [← Finset.sum_sub_distrib] at this
      refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans this
      rw [map_sub, sub_smul]
    funext τ
    have h0 := hS_li (fun τ ↦ ZMod.castHom (dvd_refl p) K (m₁ τ - m₂ τ)) hsub τ
    exact sub_eq_zero.mp ((ZMod.castHom (dvd_refl p) K).injective (by rwa [map_zero]))
  have hφ_root : ∀ m : S → ZMod p, AM.eval (φ m) = 0 := by
    intro m
    dsimp only [φ]
    suffices ∀ t : Finset S,
        AM.eval (∑ τ ∈ t, (ZMod.castHom (dvd_refl p) K (m τ)) • (τ.1 b₁ - b₁)) = 0 from
      this Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hAM_add.eval_zero
    | insert τ t hτ ih =>
      rw [Finset.sum_insert hτ]
      refine hAM_add.eval_add_eq_zero ?_ ih
      have hcast : (ZMod.castHom (dvd_refl p) K (m τ)) • (τ.1 b₁ - b₁) =
          ZMod.castHom (dvd_refl p) M (m τ) * (τ.1 b₁ - b₁) := by
        rw [Algebra.smul_def, ← ZMod.natCast_zmod_val (m τ), map_natCast, map_natCast,
          map_natCast]
      rw [hcast, hAM_add.eval_zmod_mul, hdiff_root τ.1, mul_zero]
  let Z : Finset M := Finset.univ.image φ
  have hZ_card : Z.card = p ^ (n - 1) := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_coe, hS_card]
  have hZ_roots : ∀ r : M, AM.eval r = 0 → r ∈ Z := by
    intro r hr
    by_contra hrZ
    have hle := card_le_pow_of_isRoot (p := p) (n := n - 1) hp.out.pos hAM0 hAM_supp
      (Z := insert r Z) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hxZ
        · exact hr
        · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hxZ
          exact hφ_root m
    rw [Finset.card_insert_of_notMem hrZ, hZ_card] at hle
    omega
  obtain ⟨ϑ, hϑ⟩ := hK A hA_add hA0 e
  have hϑ_sub : AM.eval (algebraMap K M ϑ - b₁) = 0 := by
    have hϑ' : (AM - C (algebraMap K M e)).eval (algebraMap K M ϑ) = 0 := by
      have : (A - C e).eval₂ (algebraMap K M) (algebraMap K M ϑ) = 0 := by
        rw [eval₂_at_apply, hϑ, map_zero]
      simpa only [AM, Polynomial.map_sub, map_C, eval₂_eq_eval_map] using this
    exact hAM_add.eval_sub_eq_zero_of_eval_sub_C_eq_zero hAb₁_eval hϑ'
  obtain ⟨m, _, hm⟩ := Finset.mem_image.mp (hZ_roots _ hϑ_sub)
  have hϑ_eq : algebraMap K M ϑ = φ m + b₁ := by rw [hm, sub_add_cancel]
  have htr_eq : (n : K) * ϑ = Algebra.trace K M b₁ := by
    have h1 := congrArg (Algebra.trace K M) hϑ_eq
    rw [Algebra.trace_algebraMap, nsmul_eq_mul] at h1
    have h2 : Algebra.trace K M (φ m) = 0 := by
      dsimp only [φ]
      rw [map_sum]
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [map_smul, map_sub, Algebra.trace_eq_of_algEquiv τ.1 b₁, sub_self, smul_zero]
    rw [map_add, h2, zero_add] at h1
    exact h1
  intro hdvd
  have hn0 : (n : K) = 0 := (CharP.cast_eq_zero_iff K p n).mpr hdvd
  rw [hn0, zero_mul] at htr_eq
  exact htr_ne htr_eq.symm

/-- **Kuhlmann, Theorem 13.51 ("⇒", David Leep)**: if a field `K` of prime characteristic `p` is
`p`-closed, then `K` admits no finite extension of degree divisible by `p`. -/
theorem not_dvd_finrank_of_isPClosed (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]
    (hK : IsPClosed p K) (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L] :
    ¬ p ∣ Module.finrank K L := by
  have : PerfectField K := hK.perfectField
  have : Normal K (AlgebraicClosure K) := IsAlgClosure.normal K (AlgebraicClosure K)
  let M := IntermediateField.normalClosure K L (AlgebraicClosure K)
  have : FiniteDimensional K M := normalClosure.is_finiteDimensional K L (AlgebraicClosure K)
  have : Normal K M := normalClosure.normal K L (AlgebraicClosure K)
  have : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.of_finite K M
  have : Algebra.IsSeparable K M := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois K M := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hM : ¬ p ∣ Module.finrank K M := not_dvd_finrank_of_isGalois p hK M
  have hLM : Module.finrank K L ∣ Module.finrank K M := by
    have : Module.Free K L := Module.Free.of_divisionRing K L
    have : Module.Free L M := Module.Free.of_divisionRing L M
    exact Module.finrank_dvd_finrank_right K L M
  exact fun hdvd ↦ hM (hdvd.trans hLM)

/-- **Kuhlmann, Theorem 13.51 (§13.11)**: a field `K` of prime characteristic `p` is `p`-closed
(additively closed) if and only if `K` admits no finite extension of degree divisible by `p`. -/
theorem isPClosed_iff_forall_not_dvd_finrank (p : ℕ) [Fact p.Prime] (K : Type u) [Field K]
    [CharP K p] :
    IsPClosed p K ↔ ∀ (L : IntermediateField K (AlgebraicClosure K)),
      FiniteDimensional K L → ¬ p ∣ Module.finrank K L :=
  ⟨fun hK L _ ↦ not_dvd_finrank_of_isPClosed p hK L,
    fun hK ↦ exists_root_of_forall_not_dvd_finrank p hK⟩

end ValuativeRel
