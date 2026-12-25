/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreier

/-!
# Kummer extensions of valued fields (Kuhlmann, §13.5)

We formalize Kuhlmann §13.5, Lemma 13.19: `ValuativeRel.adjoin_mul_eq_adjoin`,
`ValuativeRel.adjoin_eq_of_kummer_mul_pow`, `ValuativeRel.finrank_adjoin_eq_prime_of_kummer`
and `ValuativeRel.normal_adjoin_kummer_iff`. Lemma 13.20 is in
`ValuationTheory.Tame.KummerValuation`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.19).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_19

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Kuhlmann, §13.5, Lemma 13.19 (explicit root)**: for `c ∈ Kˣ`, `c ϑ` generates the same
extension `K(c ϑ) = K(ϑ)` (and if `ϑ ^ p = a` and `b = a * c ^ p`, then `(c ϑ) ^ p = b`). -/
theorem adjoin_mul_eq_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    {c : K} (hc : c ≠ 0) (ϑ : L) : K⟮algebraMap K L c * ϑ⟯ = K⟮ϑ⟯ := by
  refine le_antisymm ?_ ?_
  · rw [adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem K⟮ϑ⟯ c) (mem_adjoin_simple_self K ϑ)
  · rw [adjoin_simple_le_iff]
    have hmem := mul_mem (IntermediateField.algebraMap_mem K⟮algebraMap K L c * ϑ⟯ c⁻¹)
      (mem_adjoin_simple_self K (algebraMap K L c * ϑ))
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hmem

/-- **Kuhlmann, §13.5, Lemma 13.19 (all pairs of roots)**: if `b = a * c ^ p` with `c ≠ 0` and
every `p`-th root of unity in `L` lies in `K`, then any `ϑ, η ∈ L` with `ϑ ^ p = a` and `η ^ p = b`
satisfy `K(ϑ) = K(η)`. -/
theorem adjoin_eq_of_kummer_mul_pow {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a b c : K} (hc : c ≠ 0) (hb : b = a * c ^ p) {ϑ η : L}
    (hϑ : ϑ ^ p = algebraMap K L a) (hη : η ^ p = algebraMap K L b)
    (hroots : ∀ ζ : L, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K L)) : K⟮ϑ⟯ = K⟮η⟯ := by
  by_cases ha : a = 0
  · rw [eq_zero_of_pow_eq_zero (x := ϑ) (by rw [hϑ, ha, map_zero]),
      eq_zero_of_pow_eq_zero (x := η) (by rw [hη, hb, ha, zero_mul, map_zero])]
  · have hϑ0 : ϑ ≠ 0 := fun h ↦ ha ((algebraMap K L).injective (by
      rw [← hϑ, h, zero_pow hp.out.ne_zero, map_zero]))
    have hcϑ0 : algebraMap K L c * ϑ ≠ 0 :=
      mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr hc) hϑ0
    have hζ : (η / (algebraMap K L c * ϑ)) ^ p = 1 := by
      rw [div_pow, mul_pow, ← map_pow, hϑ, hη, hb, map_mul, mul_comm (algebraMap K L a),
        div_self (mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr (pow_ne_zero p hc))
          ((map_ne_zero (algebraMap K L)).mpr ha))]
    obtain ⟨z, hz⟩ := IntermediateField.mem_bot.mp (hroots _ hζ)
    have hz0 : z ≠ 0 := fun h0 ↦ zero_ne_one (by
      rw [h0, map_zero] at hz; rwa [← hz, zero_pow hp.out.ne_zero] at hζ)
    rw [show η = algebraMap K L (z * c) * ϑ by rw [map_mul, mul_assoc, hz, div_mul_cancel₀ _ hcϑ0],
      adjoin_mul_eq_adjoin (mul_ne_zero hz0 hc)]

/-- Corollary of `adjoin_eq_of_kummer_mul_pow` when `K` contains a primitive `p`-th root of
unity (Kuhlmann, §13.5, Lemma 13.19). -/
theorem adjoin_eq_of_kummer_mul_pow_of_isPrimitiveRoot {K L : Type*} [Field K] [Field L]
    [Algebra K L] {a b c ζ : K} (hc : c ≠ 0) (hb : b = a * c ^ p) (hζ : IsPrimitiveRoot ζ p)
    {ϑ η : L} (hϑ : ϑ ^ p = algebraMap K L a) (hη : η ^ p = algebraMap K L b) :
    K⟮ϑ⟯ = K⟮η⟯ := by
  refine adjoin_eq_of_kummer_mul_pow (p := p) hc hb hϑ hη fun ω hω ↦ ?_
  have hζL : IsPrimitiveRoot (algebraMap K L ζ) p :=
    hζ.map_of_injective (algebraMap K L).injective
  obtain ⟨i, -, hi⟩ := hζL.eq_pow_of_pow_eq_one hω
  exact IntermediateField.mem_bot.mpr ⟨ζ ^ i, by rw [map_pow, hi]⟩

private theorem monic_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    (X ^ p - C a).Monic :=
  (monic_X_pow p).sub_of_left (by
    rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos))

/-- If `a ∈ K` is not a `p`-th power in `K` (for `p` prime) and `ϑ ^ p = a`, then
`[K(ϑ) : K] = p` and `X ^ p - C a` is the irreducible minimal polynomial of `ϑ` over `K`
(Kuhlmann, §13.5, Lemma 13.19). -/
theorem finrank_adjoin_eq_prime_of_kummer {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L a) (hnp : ¬ ∃ c : K, c ^ p = a) :
    Module.finrank K K⟮ϑ⟯ = p ∧ minpoly K ϑ = X ^ p - C a ∧ Irreducible (X ^ p - C a) := by
  have ha0 : a ≠ 0 := fun h ↦ hnp ⟨0, by rw [zero_pow hp.out.ne_zero, h]⟩
  have haeval : aeval ϑ (X ^ p - C a) = 0 := by simp [hϑ]
  have hint : IsIntegral K ϑ := ⟨X ^ p - C a, monic_X_pow_sub_C a, haeval⟩
  set f := minpoly K ϑ
  have hf_monic : f.Monic := minpoly.monic hint
  have hf_dvd : f ∣ X ^ p - C a := minpoly.dvd K ϑ haeval
  have hd_pos : 0 < f.natDegree := minpoly.natDegree_pos hint
  have hd_le : f.natDegree ≤ p := by
    have h := Polynomial.natDegree_le_of_dvd hf_dvd (monic_X_pow_sub_C (p := p) a).ne_zero
    rwa [natDegree_X_pow_sub_C] at h
  have hd_eq : f.natDegree = p := by
    by_contra hne
    have hlt : f.natDegree < p := lt_of_le_of_ne hd_le hne
    have hcop : Nat.Coprime f.natDegree p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hlt)).symm
    let Kbar := AlgebraicClosure K
    have hf_splits : (f.map (algebraMap K Kbar)).Splits := IsAlgClosed.splits _
    have hprod : f.map (algebraMap K Kbar) =
        ((f.map (algebraMap K Kbar)).roots.map fun r ↦ X - C r).prod := by
      simpa [(hf_monic.map (algebraMap K Kbar)).leadingCoeff] using hf_splits.eq_prod_roots
    have hcard : (f.map (algebraMap K Kbar)).roots.card = f.natDegree := by
      rw [← hf_splits.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have hroots_pow : ∀ r ∈ (f.map (algebraMap K Kbar)).roots, r ^ p = algebraMap K Kbar a := by
      intro r hr
      have hroot := (mem_roots (hf_monic.map (algebraMap K Kbar)).ne_zero).mp hr
      have hdvd' : f.map (algebraMap K Kbar) ∣ X ^ p - C (algebraMap K Kbar a) := by
        simpa [Polynomial.map_sub, Polynomial.map_pow] using
          Polynomial.map_dvd (algebraMap K Kbar) hf_dvd
      exact sub_eq_zero.mp (by simpa [IsRoot] using IsRoot.dvd hroot hdvd')
    have h0 := congrArg (eval 0) hprod
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
      eval_multiset_prod, Multiset.map_map] at h0
    have hcoeff : algebraMap K Kbar ((-1) ^ f.natDegree * f.coeff 0) =
        (f.map (algebraMap K Kbar)).roots.prod := by
      rw [map_mul, map_pow, map_neg, map_one, h0]
      have hneg : ∀ s : Multiset Kbar, (s.map (eval 0 ∘ fun r ↦ X - C r)).prod =
          (-1 : Kbar) ^ s.card * s.prod := fun s ↦ by
        induction s using Multiset.induction with
        | empty => simp
        | cons x s ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, ih, Multiset.card_cons,
            pow_succ]; simp only [Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub]; ring
      rw [hneg, hcard, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    have hpow : ((-1) ^ f.natDegree * f.coeff 0) ^ p = a ^ f.natDegree := by
      apply (algebraMap K Kbar).injective
      rw [map_pow, hcoeff, show (f.map (algebraMap K Kbar)).roots.prod ^ p =
          ((f.map (algebraMap K Kbar)).roots.map (· ^ p)).prod by
        simpa [powMonoidHom] using map_multiset_prod (powMonoidHom (α := Kbar) p)
          (f.map (algebraMap K Kbar)).roots,
        Multiset.map_congr rfl hroots_pow, Multiset.map_const', Multiset.prod_replicate,
        hcard, map_pow]
    set c₀ : K := (-1) ^ f.natDegree * f.coeff 0
    have hbez := Nat.gcd_eq_gcd_ab f.natDegree p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    refine hnp ⟨c₀ ^ Nat.gcdA f.natDegree p * a ^ Nat.gcdB f.natDegree p, ?_⟩
    rw [mul_pow, ← zpow_natCast (c₀ ^ _), ← zpow_mul, mul_comm (Nat.gcdA _ _), zpow_mul,
      zpow_natCast, hpow, ← zpow_natCast a, ← zpow_mul, ← zpow_natCast (a ^ _),
      ← zpow_mul, ← zpow_add₀ ha0, mul_comm (Nat.gcdB _ _), ← hbez, zpow_one]
  have hmin : f = X ^ p - C a :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hf_monic (monic_X_pow_sub_C a) hf_dvd
      (by rw [natDegree_X_pow_sub_C, hd_eq])).symm
  exact ⟨by rw [IntermediateField.adjoin.finrank hint, hd_eq], hmin,
    hmin ▸ minpoly.irreducible hint⟩

/-- **Kuhlmann, §13.5, Lemma 13.19 (normality)**: for `a ∈ K` not a `p`-th power and
`ϑ ∈ AlgebraicClosure K` with `ϑ ^ p = a`, the extension `K(ϑ) / K` is normal if and only if
`K` contains all `p`-th roots of unity in `AlgebraicClosure K`. -/
theorem normal_adjoin_kummer_iff {K : Type u} [Field K] {a : K} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p = algebraMap K (AlgebraicClosure K) a) (hnp : ¬ ∃ c : K, c ^ p = a) :
    Normal K K⟮ϑ⟯ ↔
      ∀ ζ : AlgebraicClosure K, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
  have ha0 : a ≠ 0 := fun h ↦ hnp ⟨0, by rw [zero_pow hp.out.ne_zero, h]⟩
  have hϑ0 : ϑ ≠ 0 := fun h ↦ ha0 ((algebraMap K (AlgebraicClosure K)).injective (by
    rw [← hϑ, h, zero_pow hp.out.ne_zero, map_zero]))
  obtain ⟨hdeg, hmin, -⟩ := finrank_adjoin_eq_prime_of_kummer (p := p) hϑ hnp
  have hint : IsIntegral K ϑ :=
    ⟨X ^ p - C a, monic_X_pow_sub_C a, by simp [hϑ]⟩
  have : FiniteDimensional K K⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional hint
  constructor
  · intro hnorm ζ hζ
    by_cases hζ1 : ζ = 1
    · exact hζ1 ▸ one_mem _
    · have hmin' : minpoly K (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) = minpoly K ϑ :=
        (minpoly.algHom_eq K⟮ϑ⟯.val K⟮ϑ⟯.val.injective ⟨ϑ, mem_adjoin_simple_self K ϑ⟩).symm
      have hmin_splits : ((X ^ p - C a).map (algebraMap K K⟮ϑ⟯)).Splits := by
        rw [← hmin, ← hmin']; exact Normal.splits hnorm ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
      have hmem_ζϑ : ζ * ϑ ∈ K⟮ϑ⟯ := by
        have hmem_roots :
            ζ * ϑ ∈ ((X ^ p - C a).map (algebraMap K (AlgebraicClosure K))).roots := by
          rw [mem_roots ((monic_X_pow_sub_C (p := p) a).map _).ne_zero, IsRoot.def, eval_map,
            ← aeval_def]; simp [mul_pow, hζ, hϑ]
        have hmap_eq : (X ^ p - C a).map (algebraMap K (AlgebraicClosure K)) =
            ((X ^ p - C a).map (algebraMap K K⟮ϑ⟯)).map
              (algebraMap K⟮ϑ⟯ (AlgebraicClosure K)) := by rw [Polynomial.map_map]; rfl
        rw [hmap_eq, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree
          (algebraMap K⟮ϑ⟯ (AlgebraicClosure K)).injective
          hmin_splits.natDegree_eq_card_roots.symm] at hmem_roots
        obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hmem_roots; exact hy ▸ y.2
      have hle : K⟮ζ⟯ ≤ K⟮ϑ⟯ := adjoin_simple_le_iff.mpr <| by
        rw [show ζ = (ζ * ϑ) * ϑ⁻¹ by rw [mul_inv_cancel_right₀ hϑ0]]
        exact mul_mem hmem_ζϑ (inv_mem (mem_adjoin_simple_self K ϑ))
      have hdvd : Module.finrank K K⟮ζ⟯ ∣ p := by
        rw [← hdeg]
        let : Algebra K⟮ζ⟯ K⟮ϑ⟯ := RingHom.toAlgebra (IntermediateField.inclusion hle).toRingHom
        have : IsScalarTower K K⟮ζ⟯ K⟮ϑ⟯ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        exact ⟨Module.finrank K⟮ζ⟯ K⟮ϑ⟯, (Module.finrank_mul_finrank K K⟮ζ⟯ K⟮ϑ⟯).symm⟩
      have hlt : Module.finrank K K⟮ζ⟯ < p := by
        have hintζ : IsIntegral K ζ := ⟨X ^ p - 1, by
          simpa using monic_X_pow_sub_C (p := p) (1 : K), by simp [hζ]⟩
        rw [IntermediateField.adjoin.finrank hintζ]
        have hq : aeval ζ (∑ i ∈ Finset.range p, (X : K[X]) ^ i) = 0 :=
          (mul_eq_zero.mp (by
            rw [map_sum]; simp only [map_pow, aeval_X]; rw [mul_comm, geom_sum_mul, hζ, sub_self]))
            |>.resolve_left (sub_ne_zero.mpr hζ1)
        have hq_ne : (∑ i ∈ Finset.range p, (X : K[X]) ^ i) ≠ 0 := fun h0 ↦ by
          have := congrArg (evalRingHom (0 : K)) h0; rw [map_sum, map_zero] at this
          rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [zero_pow hb])
            (fun h ↦ absurd (Finset.mem_range.mpr hp.out.pos) h)] at this
          simp at this
        exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K ζ hq) hq_ne).trans_lt <|
          (Polynomial.natDegree_sum_le_of_forall_le (Finset.range p) (fun i ↦ (X : K[X]) ^ i)
            (fun i hi ↦ by
              rw [natDegree_X_pow]; exact Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))).trans_lt
            (Nat.sub_lt hp.out.pos zero_lt_one)
      have h1 : Module.finrank K K⟮ζ⟯ = 1 :=
        (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_right hlt.ne
      exact (IntermediateField.finrank_eq_one_iff.mp h1) ▸ mem_adjoin_simple_self K ζ
  · intro hroots
    have hsplit : Polynomial.IsSplittingField K K⟮ϑ⟯ (X ^ p - C a) := by
      refine ⟨?_, ?_⟩
      · rw [Polynomial.splits_iff_exists_multiset]
        have hbar_splits :
            ((X ^ p - C a).map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
        have hsub : ∀ r ∈ ((X ^ p - C a).map (algebraMap K (AlgebraicClosure K))).roots,
            r ∈ K⟮ϑ⟯ := by
          intro r hr
          have hrp : r ^ p = algebraMap K (AlgebraicClosure K) a := by
            have h := (mem_roots ((monic_X_pow_sub_C (p := p) a).map _).ne_zero).mp hr
            exact sub_eq_zero.mp (by simpa [IsRoot] using h)
          have hζ : (r / ϑ) ^ p = 1 := by
            rw [div_pow, hrp, hϑ,
              div_self ((map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr ha0)]
          have hmem : r / ϑ ∈ K⟮ϑ⟯ :=
            (bot_le : (⊥ : IntermediateField K (AlgebraicClosure K)) ≤ K⟮ϑ⟯) (hroots _ hζ)
          rw [show r = (r / ϑ) * ϑ by rw [div_mul_cancel₀ _ hϑ0]]
          exact mul_mem hmem (mem_adjoin_simple_self K ϑ)
        refine ⟨((X ^ p - C a).map (algebraMap K (AlgebraicClosure K))).roots.pmap
          (fun r hr ↦ (⟨r, hr⟩ : K⟮ϑ⟯)) hsub, ?_⟩
        apply Polynomial.map_injective (algebraMap K⟮ϑ⟯ (AlgebraicClosure K))
          (algebraMap K⟮ϑ⟯ (AlgebraicClosure K)).injective
        rw [Polynomial.map_map,
          show (algebraMap K⟮ϑ⟯ (AlgebraicClosure K)).comp (algebraMap K K⟮ϑ⟯) =
            algebraMap K (AlgebraicClosure K) from rfl,
          Polynomial.map_mul, Polynomial.map_C,
          ((monic_X_pow_sub_C (p := p) a).map _).leadingCoeff, map_one, C_1, one_mul,
          Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_pmap]
        have h := hbar_splits.eq_prod_roots
        rw [((monic_X_pow_sub_C (p := p) a).map _).leadingCoeff, C_1, one_mul] at h
        simpa [Function.comp_def, Polynomial.map_sub, map_X, map_C, Multiset.pmap_eq_map] using h
      · rw [eq_top_iff]; intro x _
        let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
        have hϑ_mem : ϑ' ∈ (X ^ p - C a).rootSet K⟮ϑ⟯ := by
          rw [mem_rootSet_of_ne (monic_X_pow_sub_C (p := p) a).ne_zero]
          exact Subtype.ext (by simp [ϑ', hϑ])
        refine Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hϑ_mem) ?_
        change x ∈ Algebra.adjoin K {(IntermediateField.adjoin.powerBasis hint).gen}
        rw [(IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top]; trivial
    exact Normal.of_isSplittingField (X ^ p - C a)

end Lemma13_19

end ValuativeRel
