/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Trace.Basic

/-!
# Cyclic Prime-Degree Obstructions for Finite Extensions of Separably Closed Fields

This file contains the cyclic prime-degree core of the Artin-Schreier theorem on real closed
fields: for a finite Galois extension `S / K` with `S` separably closed,
* `not_charP_dvd_finrank_of_isSepClosed`: if `CharP K p` (`p` prime), then `¬ p ∣ finrank K S`;
* `not_odd_prime_dvd_finrank_of_isSepClosed`: for any odd prime `q ≠ char K`,
  `¬ q ∣ finrank K S`;
* `not_isSquare_neg_one_of_finrank_two_of_isSepClosed`: if `finrank K S = 2` and `char K ≠ 2`,
  then `¬ IsSquare (-1 : K)`.

These are general field-theoretic results (Mathlib-upstream candidates), developed here as a
prerequisite for Kuhlmann's Theorem 14.47 and Theorem 14.51.
-/

@[expose] public section
noncomputable section
open scoped Polynomial
namespace ArtinSchreierRealClosed

private lemma asCyclic_val_finEquiv : ∀ (n : ℕ) [NeZero n] (j : Fin n),
    (ZMod.finEquiv n j).val = j.val
  | 0, h, _ => (h.ne _ rfl).elim
  | _ + 1, _, _ => rfl

private lemma asCyclic_sum_range_pow {S : Type*} [Field S] (p : ℕ) [Fact p.Prime] [CharP S p]
    {m : ℕ} (hm : m < p) :
    ∑ j ∈ Finset.range p, (j : S) ^ m = if m = p - 1 then -1 else 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ∑ j ∈ Finset.range p, (j : S) ^ m =
      ZMod.castHom dvd_rfl S (∑ x : ZMod p, x ^ m) := by
    rw [map_sum, Finset.sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun j => ?_
    rw [map_pow, ZMod.castHom_apply, ← ZMod.natCast_val]
    exact congrArg (fun k : ℕ => (k : S) ^ m) (asCyclic_val_finEquiv p j).symm
  rw [hcast]
  split_ifs with hmp
  · subst hmp
    have hsum : (∑ x : ZMod p, x ^ (p - 1)) = -1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
        zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne', zero_add]
      have h1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p), x ^ (p - 1) = (1 : ZMod p) := fun x hx => by
        simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x (Finset.mem_erase.mp hx).1
      rw [Finset.sum_congr rfl h1, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [hsum, map_neg, map_one]
  · rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) m (by rw [ZMod.card]; omega), map_zero]

private lemma asCyclic_sum_range_odd (k : ℕ) :
    ∑ j ∈ Finset.range (2 * k + 1), j = (2 * k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring

private lemma asCyclic_mem_of_card_roots {S : Type*} [Field S] {f : S[X]} {R : Finset S}
    (hf : f ≠ 0) (hR : ∀ r ∈ R, f.IsRoot r) (hcard : f.natDegree ≤ R.card) {x : S}
    (hx : f.IsRoot x) : x ∈ R := by
  classical
  have hsub : R ⊆ f.roots.toFinset := fun r hr =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr (hR r hr))
  have hEq : R = f.roots.toFinset := Finset.eq_of_subset_of_card_le hsub <|
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans hcard)
  rw [hEq, Multiset.mem_toFinset, Polynomial.mem_roots hf]; exact hx

private lemma asCyclic_mem_fixedField_iff {K S : Type*} [Field K] [Field S] [Algebra K S]
    (σ : S ≃ₐ[K] S) (x : S) :
    x ∈ IntermediateField.fixedField (Subgroup.zpowers σ) ↔ σ x = x := by
  rw [IntermediateField.mem_fixedField_iff]
  refine ⟨fun h => h σ (Subgroup.mem_zpowers σ), fun hx f hf => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
  have hpow : ∀ (τ : S ≃ₐ[K] S), τ x = x → ∀ n : ℕ, (τ ^ n) x = x := fun τ hτ n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, hτ]
  have hinv : σ⁻¹ x = x := by
    rw [← hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]; exact hx.symm
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow σ hx n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact hpow σ⁻¹ hinv (n + 1)

private def asCyclic_finEquivAut {K S : Type*} [Field K] [Field S] [Algebra K S]
    [FiniteDimensional K S] (σ : S ≃ₐ[K] S) :
    Fin (orderOf σ) ≃ (S ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers σ)] S) := by
  let H : Subgroup (S ≃ₐ[K] S) := Subgroup.zpowers σ
  let eH := IntermediateField.subgroupEquivAlgEquiv H
  let f : Fin (orderOf σ) → (S ≃ₐ[IntermediateField.fixedField H] S) :=
    fun j => eH ⟨σ ^ (j : ℕ), Subgroup.mem_zpowers_iff.mpr ⟨(j : ℤ), zpow_natCast σ j⟩⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt (congrArg Subtype.val (eH.injective hij)))
  · have : FiniteDimensional (IntermediateField.fixedField H) S :=
      FiniteDimensional.right K (IntermediateField.fixedField H) S
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Nat.card_congr eH.toEquiv,
      Nat.card_zpowers]

private lemma asCyclic_finEquivAut_apply {K S : Type*} [Field K] [Field S] [Algebra K S]
    [FiniteDimensional K S] (σ : S ≃ₐ[K] S) (j : Fin (orderOf σ)) (x : S) :
    asCyclic_finEquivAut σ j x = (σ ^ (j : ℕ)) x := rfl

private lemma asCyclic_trace_eq_sum {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] (σ : S ≃ₐ[K] S) (x : S) :
    algebraMap (IntermediateField.fixedField (Subgroup.zpowers σ)) S
      (Algebra.trace (IntermediateField.fixedField (Subgroup.zpowers σ)) S x) =
      ∑ j ∈ Finset.range (orderOf σ), (σ ^ j) x := by
  have : FiniteDimensional (IntermediateField.fixedField (Subgroup.zpowers σ)) S :=
    FiniteDimensional.right K _ S
  rw [trace_eq_sum_automorphisms x, Finset.sum_range]
  exact (Fintype.sum_equiv (asCyclic_finEquivAut σ) _ _ fun j =>
    (asCyclic_finEquivAut_apply σ j x).symm).symm

private lemma asCyclic_norm_eq_prod {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] (σ : S ≃ₐ[K] S) (x : S) :
    algebraMap (IntermediateField.fixedField (Subgroup.zpowers σ)) S
      (Algebra.norm (IntermediateField.fixedField (Subgroup.zpowers σ)) x) =
      ∏ j ∈ Finset.range (orderOf σ), (σ ^ j) x := by
  have : FiniteDimensional (IntermediateField.fixedField (Subgroup.zpowers σ)) S :=
    FiniteDimensional.right K _ S
  rw [Algebra.norm_eq_prod_automorphisms _ x, Finset.prod_range]
  exact (Fintype.prod_equiv (asCyclic_finEquivAut σ) _ _ fun j =>
    (asCyclic_finEquivAut_apply σ j x).symm).symm

private lemma asCyclic_exists_natCast_of_pow_eq_self {S : Type*} [Field S]
    (p : ℕ) [Fact p.Prime] [CharP S p] {γ : S} (hγ : γ ^ p = γ) :
    ∃ j < p, γ = (j : S) := by
  classical
  have hp : p.Prime := Fact.out
  let f : S[X] := Polynomial.X ^ p - Polynomial.X
  have hf_ne : f ≠ 0 := fun h => by
    have hc : f.coeff p = 0 := by rw [h, Polynomial.coeff_zero]
    simp [f, Polynomial.coeff_X_pow, Polynomial.coeff_X, hp.ne_one.symm] at hc
  have hnat : ∀ j : ℕ, (j : S) ^ p = (j : S) := fun j => by
    induction j with
    | zero => simp [zero_pow hp.ne_zero]
    | succ j ih => rw [Nat.cast_add, Nat.cast_one, add_pow_char, one_pow, ih]
  let R : Finset S := (Finset.range p).image (Nat.cast : ℕ → S)
  have hR_card : R.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hle_eq : ∀ {a b : ℕ}, a < p → b < p → (a : S) = (b : S) → a ≤ b → a = b :=
      fun {a b} _ hb hab hle => by
        have h0 := Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff S p (b - a)).mp (by
          rw [Nat.cast_sub hle, hab, sub_self])) (by omega)
        omega
    exact (le_total i j).elim (hle_eq hi hj hij) fun hle => (hle_eq hj hi hij.symm hle).symm
  have hmem : γ ∈ R := asCyclic_mem_of_card_roots hf_ne
    (fun r hr => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr; simp [f, Polynomial.IsRoot.def, hnat j])
    (hR_card.symm ▸ (Polynomial.natDegree_sub_le _ _).trans
      (by simp [Polynomial.natDegree_X, hp.one_lt.le]))
    (by simp [f, Polynomial.IsRoot.def, hγ])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨j, Finset.mem_range.mp hj, rfl⟩

private lemma asCyclic_exists_pow_eq_of_pow_eq_one {S : Type*} [Field S]
    {q : ℕ} (hq : q.Prime) {ζ u : S} (hζ : orderOf ζ = q) (hu : u ^ q = 1) :
    ∃ j < q, u = ζ ^ j := by
  classical
  have hζq : ζ ^ q = 1 := hζ ▸ pow_orderOf_eq_one ζ
  let f : S[X] := Polynomial.X ^ q - 1
  have hf_ne : f ≠ 0 := fun h => by
    have hc : f.coeff q = 0 := by rw [h, Polynomial.coeff_zero]
    simp [f, Polynomial.coeff_one, hq.ne_zero] at hc
  let R : Finset S := (Finset.range q).image (ζ ^ ·)
  have hR_card : R.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf
      (by rw [hζ]; exact Finset.mem_range.mp (Finset.mem_coe.mp hi))
      (by rw [hζ]; exact Finset.mem_range.mp (Finset.mem_coe.mp hj)) hij
  have hmem : u ∈ R := asCyclic_mem_of_card_roots hf_ne
    (fun r hr => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [← pow_mul, mul_comm, pow_mul, hζq, one_pow, sub_self])
    (hR_card.symm ▸ (Polynomial.natDegree_sub_le _ _).trans (by simp))
    (by simp only [f, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, hu, sub_self])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmem; exact ⟨j, Finset.mem_range.mp hj, rfl⟩

/-- If `S / K` is a finite Galois extension of fields of prime characteristic `p` with `S`
separably closed, then `p` does not divide `[S : K]`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem not_charP_dvd_finrank_of_isSepClosed {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ p ∣ Module.finrank K S := by
  intro hdvd
  have hp : p.Prime := Fact.out
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' p
    (show p ∣ Nat.card (S ≃ₐ[K] S) by rwa [IsGalois.card_aut_eq_finrank K S])
  let E : IntermediateField K S := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : FiniteDimensional E S := FiniteDimensional.right K E S
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  have hσp : σ ^ p = 1 := hσ ▸ pow_orderOf_eq_one σ
  obtain ⟨y, hy⟩ := Algebra.trace_surjective E S 1
  have hsum_y : ∑ j ∈ Finset.range p, (σ ^ j) y = 1 := by
    have h := asCyclic_trace_eq_sum σ y; rw [hσ, hy, map_one] at h; exact h.symm
  let α : S := -∑ j ∈ Finset.range p, (j : S) * (σ ^ j) y
  have hσα : σ α = α + 1 := by
    have hshift_y : ∑ j ∈ Finset.range p, (σ ^ (j + 1)) y = 1 := by
      have h1 := Finset.sum_range_succ' (fun j => (σ ^ j) y) p
      have h2 := Finset.sum_range_succ (fun j => (σ ^ j) y) p
      rw [pow_zero, AlgEquiv.one_apply] at h1; rw [hσp, AlgEquiv.one_apply] at h2
      exact (add_right_cancel (h1.symm.trans h2)).trans hsum_y
    have hshift_jy : ∑ j ∈ Finset.range p, ((j + 1 : ℕ) : S) * (σ ^ (j + 1)) y =
        ∑ j ∈ Finset.range p, (j : S) * (σ ^ j) y := by
      have h1 := Finset.sum_range_succ' (fun j => (j : S) * (σ ^ j) y) p
      have h2 := Finset.sum_range_succ (fun j => (j : S) * (σ ^ j) y) p
      rw [Nat.cast_zero, zero_mul, add_zero] at h1
      rw [CharP.cast_eq_zero S p, zero_mul, add_zero] at h2
      exact h1.symm.trans h2
    have hkey : σ (∑ j ∈ Finset.range p, (j : S) * (σ ^ j) y) + 1 =
        ∑ j ∈ Finset.range p, (j : S) * (σ ^ j) y := by
      rw [map_sum, ← hshift_y, ← Finset.sum_add_distrib, ← hshift_jy]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_natCast, ← AlgEquiv.mul_apply, ← pow_succ', Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
    simp only [α, map_neg]; linear_combination -hkey
  have hσα_pow : ∀ j : ℕ, (σ ^ j) α = α + (j : S) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_add, map_natCast, hσα, Nat.cast_add, Nat.cast_one]
      ring
  have hα_not_mem : α ∉ E := fun hmem =>
    one_ne_zero (add_left_cancel ((hσα ▸ (asCyclic_mem_fixedField_iff σ α).mp hmem).trans
      (add_zero α).symm))
  let a : S := α ^ p - α
  have haE : a ∈ E := by
    rw [asCyclic_mem_fixedField_iff]; simp only [a, map_sub, map_pow, hσα, add_pow_char, one_pow]
    ring
  let a₀ : E := ⟨a, haE⟩
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p 1 (-1)
    (-(a * α ^ (p - 1))) dvd_rfl hp.two_le (by norm_num)
  have hβ_eq : β ^ p - β = a * α ^ (p - 1) := by
    rw [← sub_eq_zero, show β ^ p - β - a * α ^ (p - 1) =
      1 * β ^ p + (-1) * β + -(a * α ^ (p - 1)) by ring, hβ]
  have htrace_pow : Algebra.trace E S (α ^ (p - 1)) = -1 := by
    apply (algebraMap E S).injective
    rw [map_neg, map_one, asCyclic_trace_eq_sum, hσ]
    have h1 : ∀ j ∈ Finset.range p, (σ ^ j) (α ^ (p - 1)) =
        ∑ m ∈ Finset.range p, (j : S) ^ m * (α ^ (p - 1 - m) * ((p - 1).choose m : S)) := by
      intro j _; rw [map_pow, hσα_pow j, add_comm, add_pow, Nat.sub_add_cancel hp.pos]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm,
      Finset.sum_congr rfl (fun m _ => (Finset.sum_mul ..).symm), Finset.sum_eq_single (p - 1)]
    · rw [asCyclic_sum_range_pow p (Nat.sub_lt hp.pos Nat.one_pos)]; simp
    · intro m hm hne; rw [asCyclic_sum_range_pow p (Finset.mem_range.mp hm)]; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.sub_lt hp.pos Nat.one_pos)) hnot
  have htrace_βp : Algebra.trace E S (β ^ p) = (Algebra.trace E S β) ^ p := by
    apply (algebraMap E S).injective
    have hsum_pow : ∀ (s : Finset ℕ) (f : ℕ → S), (∑ j ∈ s, f j) ^ p = ∑ j ∈ s, (f j) ^ p := by
      intro s f; induction s using Finset.induction_on with
      | empty => simp [zero_pow hp.ne_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
    rw [map_pow (algebraMap E S), asCyclic_trace_eq_sum, asCyclic_trace_eq_sum, hsum_pow]
    exact Finset.sum_congr rfl fun j _ => map_pow _ _ _
  have htrace_eq : (Algebra.trace E S β) ^ p - Algebra.trace E S β = -a₀ := by
    have h := congrArg (Algebra.trace E S) hβ_eq
    rwa [map_sub, htrace_βp, show a = algebraMap E S a₀ from rfl, ← Algebra.smul_def,
      map_smul, smul_eq_mul, htrace_pow, mul_neg_one] at h
  let c : E := -Algebra.trace E S β
  have hc_eq : c ^ p - c = a₀ := by
    have hneg : (-Algebra.trace E S β) ^ p = -(Algebra.trace E S β) ^ p := by
      rw [eq_neg_iff_add_eq_zero, ← add_pow_char, neg_add_cancel, zero_pow hp.ne_zero]
    rw [show c ^ p - c = -((Algebra.trace E S β) ^ p - Algebra.trace E S β) by
      simp only [c, hneg]; ring, htrace_eq, neg_neg]
  let γ : S := α - algebraMap E S c
  have hγ_pow : γ ^ p = γ := by
    rw [← sub_eq_zero, show γ ^ p - γ = (α ^ p - α) - algebraMap E S (c ^ p - c) by
      simp only [γ, sub_pow_char, map_sub, map_pow]; ring, hc_eq]
    exact sub_self a
  obtain ⟨j, _, hj⟩ := asCyclic_exists_natCast_of_pow_eq_self p hγ_pow
  have hγE : γ ∈ E := by rw [hj]; exact natCast_mem E j
  exact hα_not_mem (by rw [show α = γ + algebraMap E S c by simp [γ]]; exact add_mem hγE c.2)

/-- If `S / K` is a finite Galois extension with `S` separably closed, then no odd prime
`q ≠ char K` divides `[S : K]`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem not_odd_prime_dvd_finrank_of_isSepClosed {K S : Type*} [Field K] [Field S] [Algebra K S]
    [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S] {q : ℕ} (hq : q.Prime) (hodd : Odd q)
    [NeZero (q : K)] : ¬ q ∣ Module.finrank K S := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' q
    (show q ∣ Nat.card (S ≃ₐ[K] S) by rwa [IsGalois.card_aut_eq_finrank K S])
  let E : IntermediateField K S := IntermediateField.fixedField (Subgroup.zpowers σ)
  have : FiniteDimensional E S := FiniteDimensional.right K E S
  have hfinrank : Module.finrank E S = q := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, hσ]
  have : NeZero (q : S) :=
    ⟨fun h => NeZero.ne (q : K) ((algebraMap K S).injective (by simpa using h))⟩
  have hσq : σ ^ q = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hsep : (Polynomial.X ^ q - (1 : S[X])).Separable := by
    simpa only [Polynomial.C_1] using
      Polynomial.separable_X_pow_sub_C (1 : S) (NeZero.ne (q : S)) one_ne_zero
  have hdeg : (Polynomial.X ^ q - (1 : S[X])).natDegree = q := by
    simpa only [Polynomial.C_1] using Polynomial.natDegree_X_pow_sub_C (n := q) (a := (1 : S))
  classical
  have h1_lt : 1 < (Polynomial.X ^ q - (1 : S[X])).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsSepClosed.splits_of_separable _ hsep).natDegree_eq_card_roots, hdeg]; exact hq.one_lt
  obtain ⟨ζ, hζ_mem, hζ_ne⟩ :
      ∃ ζ ∈ (Polynomial.X ^ q - (1 : S[X])).roots.toFinset, ζ ≠ (1 : S) := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1_lt
    exact if ha1 : a = 1 then ⟨b, hb, fun hb1 => hab (ha1.trans hb1.symm)⟩ else ⟨a, ha, ha1⟩
  have hζ_pow : ζ ^ q = 1 := by
    have hfq_ne : Polynomial.X ^ q - (1 : S[X]) ≠ 0 := fun h => by
      rw [h, Polynomial.natDegree_zero] at hdeg; exact hq.ne_zero hdeg.symm
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfq_ne, Polynomial.IsRoot.def] at hζ_mem
    simpa [sub_eq_zero] using hζ_mem
  have hζ_ord : orderOf ζ = q := orderOf_eq_prime hζ_pow hζ_ne
  have hζ_ne_zero : ζ ≠ 0 := fun h0 => by
    rw [h0, zero_pow hq.ne_zero] at hζ_pow; exact zero_ne_one hζ_pow
  have hζE : ζ ∈ E := by
    have hgeom : (ζ - 1) * ∑ j ∈ Finset.range q, ζ ^ j = ζ ^ q - 1 := by
      have h1 : ∑ j ∈ Finset.range q, ζ * ζ ^ j + 1 = ∑ j ∈ Finset.range (q + 1), ζ ^ j := by
        simpa [pow_succ', pow_zero] using (Finset.sum_range_succ' (fun j => ζ ^ j) q).symm
      rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_sub_iff_add_eq_add, h1,
        Finset.sum_range_succ, add_comm]
    have hsum_zero : ∑ j ∈ Finset.range q, ζ ^ j = 0 :=
      (mul_eq_zero.mp (by rw [hgeom, hζ_pow, sub_self])).resolve_left (sub_ne_zero.mpr hζ_ne)
    let g : E[X] := ∑ j ∈ Finset.range q, Polynomial.X ^ j
    have hg_ne : g ≠ 0 := fun h => by
      have hc : g.eval 0 = 0 := by rw [h, Polynomial.eval_zero]
      have h0 : g.eval 0 = 1 := by
        rw [← Polynomial.coe_evalRingHom, map_sum, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [zero_pow hj]
        · intro hnot; exact absurd (Finset.mem_range.mpr hq.pos) hnot
      exact one_ne_zero (h0.symm.trans hc)
    have hg_deg : g.natDegree ≤ q - 1 := by
      have hle : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ q - 1) →
          (∑ j ∈ s, (Polynomial.X : E[X]) ^ j).natDegree ≤ q - 1 := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs; rw [Finset.sum_insert ha]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (ih fun j hj =>
            hs j (Finset.mem_insert_of_mem hj)))
          rw [Polynomial.natDegree_X_pow]; exact hs a (Finset.mem_insert_self a s)
      exact hle _ fun j hj => Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
    have hint : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
    have hdeg_le : (minpoly E ζ).natDegree ≤ q - 1 :=
      (Polynomial.natDegree_le_of_dvd
        (minpoly.dvd E ζ (by simpa [g, map_sum, map_pow] using hsum_zero)) hg_ne).trans hg_deg
    have hdeg_eq_one : (minpoly E ζ).natDegree = 1 :=
      (hq.eq_one_or_self_of_dvd _ (by simpa [hfinrank] using minpoly.degree_dvd hint)).resolve_right
        (by have := hq.one_lt; omega)
    have hlin : minpoly E ζ = Polynomial.X + Polynomial.C ((minpoly E ζ).coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg_eq_one.le
      have hlc : (minpoly E ζ).coeff 1 = 1 := by
        rw [← hdeg_eq_one]; exact (minpoly.monic hint).leadingCoeff
      rw [hlc, Polynomial.C_1, one_mul] at h; exact h
    have hroot := minpoly.aeval E ζ
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hroot
    rw [hroot, ← map_neg]; exact (-(minpoly E ζ).coeff 0).2
  have hσζ : σ ζ = ζ := (asCyclic_mem_fixedField_iff σ ζ).mp hζE
  let φ : Fin q → (S →ₗ[E] S) := fun j =>
    (asCyclic_finEquivAut σ (Fin.cast hσ.symm j)).toAlgHom.toLinearMap
  have hli : LinearIndependent S φ :=
    (linearIndependent_toLinearMap E S S).comp
      (fun j : Fin q => (asCyclic_finEquivAut σ (Fin.cast hσ.symm j)).toAlgHom) fun i j hij =>
      Fin.ext (by
        simpa using congrArg Fin.val ((asCyclic_finEquivAut σ).injective
          (AlgEquiv.ext fun x => congrArg (fun f : S →ₐ[E] S => f x) hij)))
  have hsum_ne : ∑ j : Fin q, (ζ⁻¹ ^ (j : ℕ)) • φ j ≠ 0 := fun h0 => by
    have hc := Fintype.linearIndependent_iff.mp hli (fun j : Fin q => ζ⁻¹ ^ (j : ℕ)) h0 ⟨0, hq.pos⟩
    simp at hc
  obtain ⟨y, hy⟩ : ∃ y : S, (∑ j : Fin q, (ζ⁻¹ ^ (j : ℕ)) • φ j) y ≠ 0 := by
    by_contra! hall; exact hsum_ne (LinearMap.ext hall)
  let α : S := ∑ j ∈ Finset.range q, ζ⁻¹ ^ j * (σ ^ j) y
  have hα_ne : α ≠ 0 := fun hα0 => hy <| by
    rw [LinearMap.sum_apply, ← hα0]
    simp only [α, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    exact congrArg (ζ⁻¹ ^ (j : ℕ) * ·) (asCyclic_finEquivAut_apply σ (Fin.cast hσ.symm j) y)
  have hσα : σ α = ζ * α := by
    have hinv : ζ⁻¹ * σ α = α := by
      rw [map_sum, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range q,
          ζ⁻¹ * σ (ζ⁻¹ ^ j * (σ ^ j) y) = ζ⁻¹ ^ (j + 1) * (σ ^ (j + 1)) y := fun j _ => by
        rw [map_mul, map_pow, map_inv₀, hσζ, ← mul_assoc, ← pow_succ', ← AlgEquiv.mul_apply,
          ← pow_succ']
      rw [Finset.sum_congr rfl hterm]
      have h1 := Finset.sum_range_succ' (fun j => ζ⁻¹ ^ j * (σ ^ j) y) q
      have h2 := Finset.sum_range_succ (fun j => ζ⁻¹ ^ j * (σ ^ j) y) q
      rw [pow_zero, one_mul, pow_zero, AlgEquiv.one_apply] at h1
      rw [inv_pow, hζ_pow, inv_one, one_mul, hσq, AlgEquiv.one_apply] at h2
      exact add_right_cancel (h1.symm.trans h2)
    calc σ α = ζ * (ζ⁻¹ * σ α) := by rw [← mul_assoc, mul_inv_cancel₀ hζ_ne_zero, one_mul]
      _ = ζ * α := by rw [hinv]
  have hσα_pow : ∀ j : ℕ, (σ ^ j) α = ζ ^ j * α := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hσζ, hσα, ← mul_assoc, ← pow_succ]
  have hα_not_mem : α ∉ E := fun hmem =>
    hζ_ne (mul_right_cancel₀ hα_ne ((hσα ▸ (asCyclic_mem_fixedField_iff σ α).mp hmem).trans
      (one_mul α).symm))
  let a : S := α ^ q
  have haE : a ∈ E := by
    rw [asCyclic_mem_fixedField_iff]; simp only [a, map_pow, hσα, mul_pow, hζ_pow, one_mul]
  let a₀ : E := ⟨a, haE⟩
  have hno_root : ∀ c : E, c ^ q ≠ a₀ := fun c hc => by
    have hcS : (algebraMap E S c) ^ q = α ^ q := by
      simpa [a₀, a] using congrArg (algebraMap E S) hc
    have hc_ne : algebraMap E S c ≠ 0 := fun h0 => by
      rw [h0, zero_pow hq.ne_zero] at hcS; exact hα_ne ((pow_eq_zero_iff hq.ne_zero).mp hcS.symm)
    have hu : (α / algebraMap E S c) ^ q = 1 := by
      rw [div_pow, hcS, div_self (pow_ne_zero q hα_ne)]
    obtain ⟨j, _, hj⟩ := asCyclic_exists_pow_eq_of_pow_eq_one hq hζ_ord hu
    have huE : α / algebraMap E S c ∈ E := by rw [hj]; exact pow_mem hζE j
    exact hα_not_mem (by rw [← div_mul_cancel₀ α hc_ne]; exact mul_mem huE c.2)
  obtain ⟨β, hβ⟩ := IsSepClosed.exists_pow_nat_eq α q
  have hnorm_α : Algebra.norm E α = a₀ := by
    apply (algebraMap E S).injective
    rw [asCyclic_norm_eq_prod, hσ]
    have hprod : ∏ j ∈ Finset.range q, (σ ^ j) α =
        (∏ j ∈ Finset.range q, ζ ^ j) * ∏ _j ∈ Finset.range q, α := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => hσα_pow j
    rw [hprod, Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_range]
    obtain ⟨k, hk⟩ := hodd
    rw [show ∑ j ∈ Finset.range q, j = q * k by rw [hk]; exact asCyclic_sum_range_odd k,
      pow_mul, hζ_pow, one_pow, one_mul]; rfl
  exact hno_root (Algebra.norm E β) (by rw [← map_pow, hβ, hnorm_α])

/-- If `S / K` is a quadratic Galois extension with `char K ≠ 2` and `S` separably closed, then
`-1` is not a square in `K`.
(Kuhlmann, Prerequisite for Theorems 14.47 and 14.51 (Artin–Schreier theorem on real closed fields))
-/
theorem not_isSquare_neg_one_of_finrank_two_of_isSepClosed {K S : Type*} [Field K] [Field S]
    [Algebra K S] [IsGalois K S] [FiniteDimensional K S] [IsSepClosed S]
    (h2 : Module.finrank K S = 2) [NeZero (2 : K)] : ¬ IsSquare (-1 : K) := by
  intro hsq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (S ≃ₐ[K] S) = 2 := by rw [IsGalois.card_aut_eq_finrank K S, h2]
  obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' 2 (by rw [hcard])
  have hσ2 : σ ^ 2 = 1 := hσ ▸ pow_orderOf_eq_one σ
  have hσ_ne : σ ≠ 1 := fun h => by rw [h, orderOf_one] at hσ; omega
  classical
  have huniv : (Finset.univ : Finset (S ≃ₐ[K] S)) = {1, σ} :=
    (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ, Finset.card_pair hσ_ne.symm, ← Nat.card_eq_fintype_card, hcard])).symm
  obtain ⟨y, hy⟩ : ∃ y : S, σ y ≠ y := by by_contra! hall; exact hσ_ne (AlgEquiv.ext hall)
  let α : S := y - σ y
  have hα_ne : α ≠ 0 := sub_ne_zero.mpr hy.symm
  have hσα : σ α = -α := by
    have hσσ : σ (σ y) = y := by rw [← AlgEquiv.mul_apply, ← pow_two, hσ2, AlgEquiv.one_apply]
    simp only [α, map_sub, hσσ, neg_sub]
  have : NeZero (2 : S) :=
    ⟨fun h => NeZero.ne (2 : K) ((algebraMap K S).injective (by rw [map_ofNat, map_zero]; exact h))⟩
  have hα_not_mem : ∀ c : K, algebraMap K S c ≠ α := fun c hc => by
    have hfix : σ α = α := by rw [← hc, AlgEquiv.commutes]
    have h2α : (2 : S) * α = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_neg_eq.mpr (hσα ▸ hfix)
    exact hα_ne ((mul_eq_zero.mp h2α).resolve_left (NeZero.ne (2 : S)))
  let a : K := -Algebra.norm K α
  have ha : algebraMap K S a = α ^ 2 := by
    rw [map_neg, Algebra.norm_eq_prod_automorphisms K α, huniv, Finset.prod_pair hσ_ne.symm,
      AlgEquiv.one_apply, hσα, mul_neg, neg_neg, sq]
  have ha_not_sq : ¬ IsSquare a := fun ⟨c, hc⟩ => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show α ^ 2 = (algebraMap K S c) ^ 2 by
      rw [← ha, hc, map_mul, ← sq]) with h1 | h1
    · exact hα_not_mem c h1.symm
    · exact hα_not_mem (-c) (by rw [map_neg]; exact h1.symm)
  obtain ⟨β, hβ⟩ := IsSepClosed.isSquare α
  have hnorm_β : (Algebra.norm K β) ^ 2 = -a := by simp only [a, neg_neg, hβ, map_mul, sq]
  obtain ⟨c, hc⟩ := hsq
  refine ha_not_sq ⟨Algebra.norm K β / c, ?_⟩
  rw [← sq, div_pow, hnorm_β, sq, ← hc, div_neg, div_one, neg_neg]

end ArtinSchreierRealClosed

end
