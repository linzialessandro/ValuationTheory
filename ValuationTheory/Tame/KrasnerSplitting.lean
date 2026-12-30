/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CompletionExtension
public import ValuationTheory.Tame.Diameter

/-!
# Krasner stability of splitting fields (Kuhlmann, §14.10)

Helper lemmas for the reverse direction of Kuhlmann's *Valuation Theory*, §14.10, Theorem 14.37
(Warner, Theorem 32.20): Krasner's lemma, ultrametric root bound and continuity of roots, and
Krasner stability of splitting fields over a henselian valued field and its completion.
-/

@[expose] public section
open Polynomial ValuativeExtension
open scoped IntermediateField Pointwise Polynomial ValuativeRel
universe u
namespace ValuativeRel

section Helpers
private theorem valuation_sum_lt {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (f : ι → F) {M : ValueGroupWithZero F} (hM : 0 < M)
    (hf : ∀ i ∈ s, valuation F (f i) < M) : valuation F (∑ i ∈ s, f i) < M := by
  classical
  induction s using Finset.induction_on with | empty => simpa using hM | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Valuation.map_add_le_max' (valuation F) _ _).trans_lt
      (max_lt (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private theorem pow_le_pow_of_one_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x : G} (hx : 1 ≤ x) {a b : ℕ} (hab : a ≤ b) : x ^ a ≤ x ^ b := by
  induction hab with | refl => exact le_rfl | @step _ _ ih =>
    rw [pow_succ]; exact ih.trans (by simpa using mul_le_mul' le_rfl hx)
private theorem pow_le_pow_of_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x y : G} (h : x ≤ y) (n : ℕ) : x ^ n ≤ y ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h
private theorem pow_card_le_multiset_prod {G : Type*} [LinearOrderedCommGroupWithZero G]
    {ε : G} (s : Multiset G) (hs : ∀ x ∈ s, ε ≤ x) : ε ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with | empty => simp | cons a s ih =>
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    exact mul_le_mul' (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
private theorem monic_and_natDegree_multiset_prod_X_sub_C {F : Type*} [Field F]
    (s : Multiset F) : (s.map fun a : F ↦ X - C a).prod.Monic ∧
      (s.map fun a : F ↦ X - C a).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with | empty => simp [monic_one] | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have hX : (X - C a : F[X]).Monic := monic_X_sub_C a
    exact ⟨hX.mul ih.1, by
      rw [natDegree_mul hX.ne_zero ih.1.ne_zero, natDegree_X_sub_C, ih.2, add_comm]⟩
private theorem card_roots_map_of_monic {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsAlgClosed E] {p : F[X]} (hp : p.Monic) :
    (p.map (algebraMap F E)).roots.card = p.natDegree := by
  have hdeg := congrArg Polynomial.natDegree
    ((IsAlgClosed.splits (p.map (algebraMap F E))).eq_prod_roots_of_monic (hp.map _))
  rw [(monic_and_natDegree_multiset_prod_X_sub_C _).2] at hdeg
  exact hdeg.symm.trans (natDegree_map_eq_of_injective (algebraMap F E).injective p)
private theorem nodup_of_separable_multiset_prod_X_sub_C {F : Type*} [Field F]
    {s : Multiset F} (hsep : (s.map fun a : F ↦ X - C a).prod.Separable) : s.Nodup := by
  induction s using Multiset.induction_on with | empty => exact Multiset.nodup_zero | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hsep
    set p : F[X] := (s.map fun b : F ↦ X - C b).prod
    have hcop : IsCoprime ((X - C a) * p) (p + (X - C a) * p.derivative) := by
      simpa [Polynomial.Separable, derivative_mul, derivative_sub, derivative_X,
        derivative_C] using hsep
    have ha : a ∉ s := fun hmem ↦ by
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hmem; obtain ⟨u, v, huv⟩ := hcop
      have hdvd_p : X - C a ∣ p := by
        simp only [p, Multiset.map_cons, Multiset.prod_cons]; exact dvd_mul_right _ _
      have h0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (huv ▸ dvd_add
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) u)
        (dvd_mul_of_dvd_right (dvd_add hdvd_p (dvd_mul_right _ _)) v)))
      rw [natDegree_X_sub_C] at h0; exact one_ne_zero h0
    obtain ⟨u, v, huv⟩ := hcop
    exact Multiset.nodup_cons.mpr ⟨ha, ih ⟨u * (X - C a) + v, v * (X - C a), by rw [← huv]; ring⟩⟩
private theorem separable_mul_of_isCoprime {R : Type*} [CommRing R] {p q : R[X]}
    (hp : p.Separable) (hq : q.Separable) (hcop : IsCoprime p q) : (p * q).Separable := by
  rw [Polynomial.Separable, derivative_mul]
  obtain ⟨u₁, v₁, h₁⟩ := hp.mul_right hcop; obtain ⟨u₂, v₂, h₂⟩ := hq.mul_right hcop.symm
  exact IsCoprime.mul_left ⟨u₁ - v₁ * q.derivative, v₁, by rw [← h₁]; ring⟩
    ⟨u₂ - v₂ * p.derivative, v₂, by rw [← h₂]; ring⟩
private theorem separable_multiset_prod_X_sub_C_of_nodup {F : Type*} [Field F]
    {s : Multiset F} (hn : s.Nodup) : (s.map fun a : F ↦ X - C a).prod.Separable := by
  induction s using Multiset.induction_on with
  | empty => simpa [Polynomial.Separable] using isCoprime_one_left
  | cons a s ih =>
    rw [Multiset.nodup_cons] at hn; rw [Multiset.map_cons, Multiset.prod_cons]
    have hX : (X - C a : F[X]).Separable := by
      rw [Polynomial.Separable, derivative_sub, derivative_X, derivative_C, sub_zero]
      exact isCoprime_one_right
    have hcop : IsCoprime (X - C a : F[X]) (s.map fun b : F ↦ X - C b).prod := by
      refine (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hev : (s.map fun b : F ↦ X - C b).prod.eval a = 0 := dvd_iff_isRoot.mp hdvd
      have hprod : ((s.map fun b : F ↦ X - C b).prod).eval a = (s.map fun b ↦ a - b).prod := by
        change (evalRingHom a) (s.map fun b : F ↦ X - C b).prod = _
        rw [map_multiset_prod, Multiset.map_map]
        exact congrArg Multiset.prod (Multiset.map_congr rfl fun b _ ↦ by simp)
      rw [hprod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hev
      obtain ⟨b, hb, hba⟩ := hev; exact hn.1 (sub_eq_zero.mp hba ▸ hb)
    exact separable_mul_of_isCoprime hX (ih hn.2) hcop
private theorem separable_of_separable_map {F E : Type*} [Field F] [Field E]
    (i : F →+* E) {p : F[X]} (hp : (p.map i).Separable) : p.Separable := by
  classical
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero, Polynomial.Separable, derivative_zero] at hp
    exact not_isUnit_zero (isCoprime_self.mp hp)
  set d := EuclideanDomain.gcd p p.derivative
  have hd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p p.derivative
  have hd_p' : d ∣ p.derivative := EuclideanDomain.gcd_dvd_right p p.derivative
  have hd_unit : IsUnit (d.map i) := by
    obtain ⟨u, v, huv⟩ := hp
    refine isUnit_of_dvd_one (huv ▸ dvd_add (dvd_mul_of_dvd_right (Polynomial.map_dvd i hd_p) u)
      (dvd_mul_of_dvd_right (by rw [derivative_map]; exact Polynomial.map_dvd i hd_p') v))
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by
    rw [← natDegree_map_eq_of_injective i.injective d]; exact natDegree_eq_zero_of_isUnit hd_unit)
  have hc_ne : c ≠ 0 := fun h0 ↦ hp0 (zero_dvd_iff.mp ((by rw [← hc, h0, map_zero] : d = 0) ▸ hd_p))
  refine ⟨C c⁻¹ * EuclideanDomain.gcdA p p.derivative,
    C c⁻¹ * EuclideanDomain.gcdB p p.derivative, ?_⟩
  calc C c⁻¹ * EuclideanDomain.gcdA p p.derivative * p +
        C c⁻¹ * EuclideanDomain.gcdB p p.derivative * p.derivative
      = C c⁻¹ * d := by rw [show d = _ from EuclideanDomain.gcd_eq_gcd_ab p p.derivative]; ring
    _ = 1 := by rw [← hc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
private theorem mem_roots_map_iff {F E : Type*} [Field F] [Field E] [Algebra F E] [DecidableEq E]
    {p : F[X]} (hp : p ≠ 0) {α : E} :
    α ∈ (p.map (algebraMap F E)).roots.toFinset ↔ aeval α p = 0 := by
  rw [Multiset.mem_toFinset, mem_roots (map_ne_zero hp), IsRoot.def,
    ← eval₂_eq_eval_map, ← aeval_def]
end Helpers

section Krasner
variable {K : Type u} [Field K] [ValuativeRel K]
  [w : ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
local notation "K̃" => AlgebraicClosure K

private theorem valuation_algEquiv_apply_of_isHenselian [IsHenselian K]
    (σ : K̃ ≃ₐ[K] K̃) (x : K̃) : valuation K̃ (σ x) = valuation K̃ x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  · have := IsHenselian.subsingleton_extensions (K := K) (L := K̃)
    have hw : w ∈ extensions K K̃ := mem_extensions.mpr inferInstance
    have hσw : σ • w = w := congrArg Subtype.val
      (Subsingleton.elim (⟨σ • w, smul_mem_extensions σ hw⟩ : extensions K K̃) ⟨w, hw⟩)
    have hσ_mem : σ ∈ (valuation K̃).valuationSubring.decompositionSubgroup K := by
      rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff]
      have h := congrArg (valuationSubringEquiv K̃) hσw
      rwa [valuationSubringEquiv_smul, valuationSubringEquiv_apply] at h
    have heq : valuation K̃ (σ x / x) = 1 := le_antisymm
      ((Valuation.mem_valuationSubring_iff _ _).mp
        (ValuationSubring.div_mem_of_mem_decompositionSubgroup hσ_mem (Units.mk0 x hx)))
      (le_of_not_gt fun h ↦
        ValuationSubring.div_notMem_nonunits_of_mem_decompositionSubgroup hσ_mem (Units.mk0 x hx)
          (mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr h))
    rw [map_div₀] at heq; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr hx)).mp heq

/-- **Krasner's Lemma** (Kuhlmann, §14.10, Theorem 14.37; §9.1, Theorem 9.1(7)): for a henselian
valued field `(K, v)` of arbitrary rank, if `a ∈ K̃` is separable over `K` and
`v(a - b) < v(a - σ a)` for every `σ ∈ Aut(K̃/K)` with `σ a ≠ a`, then `a ∈ K⟮b⟯`. -/
theorem mem_adjoin_simple_of_valuation_sub_lt [IsHenselian K] {a b : K̃} (ha : IsSeparable K a)
    (hlt : ∀ σ : K̃ ≃ₐ[K] K̃, σ a ≠ a → valuation K̃ (a - b) < valuation K̃ (a - σ a)) :
    a ∈ K⟮b⟯ := by
  let F : IntermediateField K K̃ := K⟮b⟯
  have hmap_sep : ((minpoly K a).map (algebraMap K F)).Separable := Polynomial.Separable.map ha
  have haF : IsSeparable F a :=
    hmap_sep.of_dvd (minpoly.dvd F a (by rw [aeval_map_algebraMap]; exact minpoly.aeval K a))
  let S := separableClosure F K̃; let s : S := ⟨a, haF⟩
  have hs_fixed : ∀ τ : S ≃ₐ[F] S, τ s = s := fun τ ↦ by
    apply Subtype.ext; change ((τ s : S) : K̃) = a
    let σF : K̃ ≃ₐ[F] K̃ := τ.liftNormal K̃; let σ : K̃ ≃ₐ[K] K̃ := σF.restrictScalars K
    have hσa : σ a = ((τ s : S) : K̃) := by
      change σF (algebraMap S K̃ s) = algebraMap S K̃ (τ s)
      exact AlgEquiv.liftNormal_commutes τ K̃ s
    rw [← hσa]; by_contra hne
    have hσb : σ b = b := by
      let bF : F := ⟨b, IntermediateField.mem_adjoin_simple_self K b⟩
      change σF (algebraMap F K̃ bF) = algebraMap F K̃ bF; exact AlgEquiv.commutes σF bF
    have hval_σ : valuation K̃ (σ a - b) = valuation K̃ (a - b) := by
      have : σ a - b = σ (a - b) := by rw [map_sub, hσb]
      rw [this, valuation_algEquiv_apply_of_isHenselian]
    have hle : valuation K̃ (a - σ a) ≤ valuation K̃ (a - b) := by
      rw [show a - σ a = (a - b) + -(σ a - b) by ring]
      exact (Valuation.map_add (valuation K̃) _ _).trans
        (by rw [Valuation.map_neg, hval_σ, max_self])
    exact not_lt_of_ge hle (hlt σ hne)
  obtain ⟨k, hk⟩ :=
    IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed s).mpr hs_fixed)
  have hka : (k : K̃) = a := by
    simpa [← IsScalarTower.algebraMap_apply F S K̃, s] using congrArg (algebraMap S K̃) hk
  exact hka ▸ k.2

/-- **Krasner's Lemma** via `kras` (Kuhlmann, §14.10, Theorem 14.37): if `K` is henselian,
`a ∈ K̃` is separable over `K`, and `v(a - b) < kras a`, then `a ∈ K⟮b⟯`. -/
theorem mem_adjoin_simple_of_valuation_sub_lt_kras [IsHenselian K] {a b : K̃}
    (ha : IsSeparable K a) (hlt : valuation K̃ (a - b) < kras a) : a ∈ K⟮b⟯ :=
  mem_adjoin_simple_of_valuation_sub_lt ha fun _ hσ ↦ hlt.trans_le (kras_le_valuation_sub hσ)
end Krasner

section RootContinuity
variable {K : Type u} [Field K] [ValuativeRel (AlgebraicClosure K)]
local notation "K̃" => AlgebraicClosure K

/-- **Ultrametric Cauchy root bound** (for Kuhlmann, §14.10, Theorem 14.37): if `p : K[X]` is
monic, `M ≥ 1` bounds `v(p_i)` for `i < p.natDegree`, and `p(β) = 0`, then `v(β) ≤ M`. -/
theorem valuation_le_of_aeval_eq_zero {p : K[X]} (hp : p.Monic) {M : ValueGroupWithZero K̃}
    (hM1 : 1 ≤ M) (hM : ∀ i < p.natDegree, valuation K̃ (algebraMap K K̃ (p.coeff i)) ≤ M)
    {β : K̃} (hβ : aeval β p = 0) : valuation K̃ β ≤ M := by
  by_contra hle; have hlt : M < valuation K̃ β := lt_of_not_ge hle
  have h1lt : 1 < valuation K̃ β := hM1.trans_lt hlt; have hβ_pos := zero_lt_one.trans h1lt
  let pKt := p.map (algebraMap K K̃)
  have heval : pKt.eval β = 0 := by rwa [aeval_def, eval₂_eq_eval_map] at hβ
  rw [eval_eq_sum_range, natDegree_map_eq_of_injective (algebraMap K K̃).injective p,
    Finset.sum_range_succ, coeff_map, coeff_natDegree, hp.leadingCoeff, map_one, one_mul] at heval
  have hpow_eq : β ^ p.natDegree = -(∑ i ∈ Finset.range p.natDegree, pKt.coeff i * β ^ i) :=
    eq_neg_of_add_eq_zero_right heval
  have hsum_lt : valuation K̃ (∑ i ∈ Finset.range p.natDegree, pKt.coeff i * β ^ i) <
      valuation K̃ (β ^ p.natDegree) := by
    refine valuation_sum_lt _ _ (by rw [map_pow]; exact zero_lt_iff.mpr (pow_ne_zero _ hβ_pos.ne'))
      fun i hi ↦ ?_
    have hilt : i < p.natDegree := Finset.mem_range.mp hi; rw [coeff_map, map_mul, map_pow, map_pow]
    have hbi_pos : 0 < valuation K̃ β ^ i := zero_lt_iff.mpr (pow_ne_zero _ hβ_pos.ne')
    calc valuation K̃ (algebraMap K K̃ (p.coeff i)) * valuation K̃ β ^ i
        ≤ M * valuation K̃ β ^ i := mul_le_mul' (hM i hilt) le_rfl
      _ < valuation K̃ β * valuation K̃ β ^ i := lt_of_le_of_ne (mul_le_mul' hlt.le le_rfl)
          (fun h ↦ hlt.ne (mul_right_cancel₀ hbi_pos.ne' h))
      _ = valuation K̃ β ^ (i + 1) := by rw [pow_succ, mul_comm]
      _ ≤ valuation K̃ β ^ p.natDegree := pow_le_pow_of_one_le h1lt.le (Nat.succ_le_of_lt hilt)
  rw [hpow_eq, Valuation.map_neg] at hsum_lt; exact lt_irrefl _ hsum_lt

/-- If `f : K[X]` is monic of degree `n` and `v(f(β)) < ε ^ n`, then `f` has a root `α ∈ K̃`
with `v(α - β) < ε` (Kuhlmann, §14.10, Theorem 14.37). -/
theorem exists_root_valuation_sub_lt_of_eval_lt {f : K[X]} (hf : f.Monic)
    {β : K̃} {ε : ValueGroupWithZero K̃} (heval : valuation K̃ (aeval β f) < ε ^ f.natDegree) :
    ∃ α : K̃, aeval α f = 0 ∧ valuation K̃ (α - β) < ε := by
  let fKt := f.map (algebraMap K K̃); have hfKt_monic : fKt.Monic := hf.map (algebraMap K K̃)
  have hval_prod : valuation K̃ (aeval β f) =
      (fKt.roots.map fun α ↦ valuation K̃ (β - α)).prod := by
    rw [aeval_def, eval₂_eq_eval_map,
      (IsAlgClosed.splits fKt).eval_eq_prod_roots_of_monic hfKt_monic,
      map_multiset_prod, Multiset.map_map]; rfl
  by_contra hno; push Not at hno
  have hle : ε ^ f.natDegree ≤ valuation K̃ (aeval β f) := by
    rw [hval_prod, ← card_roots_map_of_monic (E := K̃) hf,
      ← Multiset.card_map (fun α ↦ valuation K̃ (β - α))]
    refine pow_card_le_multiset_prod _ fun x hx ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx; rw [Valuation.map_sub_swap]
    exact hno α (by rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hfKt_monic.ne_zero).mp hα)
  exact not_lt_of_ge hle heval

/-- If `f, g : K[X]` are monic of the same degree `n`, `g(β) = 0`, `v(β) ≤ M` (`M ≥ 1`), and
`v(f_i - g_i) < δ` for `i < n` (`δ > 0`), then `v(f(β)) < δ * M ^ n` (Kuhlmann, §14.10). -/
theorem valuation_aeval_lt_of_coeff_sub_lt {f g : K[X]} (hf : f.Monic) (hg : g.Monic)
    (hdeg : g.natDegree = f.natDegree) {M δ : ValueGroupWithZero K̃} (hM1 : 1 ≤ M) (hδ : 0 < δ)
    (hcoeff : ∀ i < f.natDegree, valuation K̃ (algebraMap K K̃ (f.coeff i - g.coeff i)) < δ)
    {β : K̃} (hβ : aeval β g = 0) (hβM : valuation K̃ β ≤ M) :
    valuation K̃ (aeval β f) < δ * M ^ f.natDegree := by
  let fKt := f.map (algebraMap K K̃); let gKt := g.map (algebraMap K K̃)
  have hdiff : aeval β f =
      ∑ i ∈ Finset.range f.natDegree, algebraMap K K̃ (f.coeff i - g.coeff i) * β ^ i := by
    have hsub : aeval β f = fKt.eval β - gKt.eval β := by
      rw [show gKt.eval β = 0 by rwa [aeval_def, eval₂_eq_eval_map] at hβ, sub_zero,
        aeval_def, eval₂_eq_eval_map]
    have hlead : fKt.coeff f.natDegree * β ^ f.natDegree -
        gKt.coeff f.natDegree * β ^ f.natDegree = 0 := by
      rw [coeff_map, coeff_map, coeff_natDegree, hf.leadingCoeff,
        ← hdeg, coeff_natDegree, hg.leadingCoeff, sub_self]
    rw [hsub, eval_eq_sum_range, eval_eq_sum_range,
      natDegree_map_eq_of_injective (algebraMap K K̃).injective f,
      (natDegree_map_eq_of_injective (algebraMap K K̃).injective g).trans hdeg,
      ← Finset.sum_sub_distrib, Finset.sum_range_succ, hlead, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_map, coeff_map, map_sub, sub_mul]
  rw [hdiff]
  have hMpow_pos : 0 < M ^ f.natDegree :=
    zero_lt_iff.mpr (pow_ne_zero _ (zero_lt_one.trans_le hM1).ne')
  refine valuation_sum_lt _ _ (zero_lt_iff.mpr (mul_ne_zero hδ.ne' hMpow_pos.ne')) fun i hi ↦ ?_
  have hilt : i < f.natDegree := Finset.mem_range.mp hi; rw [map_mul, map_pow]
  have hbi_le : valuation K̃ β ^ i ≤ M ^ f.natDegree :=
    (pow_le_pow_of_le hβM i).trans (pow_le_pow_of_one_le hM1 hilt.le)
  exact lt_of_le_of_lt (mul_le_mul' le_rfl hbi_le) (lt_of_le_of_ne
    (mul_le_mul' (hcoeff i hilt).le le_rfl)
    (fun h ↦ (hcoeff i hilt).ne (mul_right_cancel₀ hMpow_pos.ne' h)))

/-- **Continuity of roots** (Kuhlmann, §14.10, Theorem 14.37): for monic `f : K[X]` and `ε > 0`,
there exists `δ > 0` such that for every monic `g : K[X]` of the same degree with
`v(f_i - g_i) < δ` for `i < f.natDegree`, every root of `g` is within `ε` of a root of `f` and
conversely every root of `f` is within `ε` of a root of `g`. -/
theorem exists_root_valuation_sub_lt {f : K[X]} (hf : f.Monic)
    {ε : ValueGroupWithZero K̃} (hε : 0 < ε) :
    ∃ δ : ValueGroupWithZero K̃, 0 < δ ∧
      ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
        (∀ i < f.natDegree, valuation K̃ (algebraMap K K̃ (f.coeff i - g.coeff i)) < δ) →
        (∀ β : K̃, aeval β g = 0 → ∃ α : K̃, aeval α f = 0 ∧ valuation K̃ (α - β) < ε) ∧
        (∀ α : K̃, aeval α f = 0 → ∃ β : K̃, aeval β g = 0 ∧ valuation K̃ (α - β) < ε) := by
  let M : ValueGroupWithZero K̃ :=
    (Finset.range (f.natDegree + 1)).sup fun i ↦ valuation K̃ (algebraMap K K̃ (f.coeff i))
  have hM1 : 1 ≤ M := by
    simpa [coeff_natDegree, hf.leadingCoeff] using
      Finset.le_sup (f := fun i ↦ valuation K̃ (algebraMap K K̃ (f.coeff i)))
        (Finset.mem_range.mpr (Nat.lt_succ_self f.natDegree))
  have hfM : ∀ i < f.natDegree, valuation K̃ (algebraMap K K̃ (f.coeff i)) ≤ M := fun i hi ↦
    Finset.le_sup (f := fun j ↦ valuation K̃ (algebraMap K K̃ (f.coeff j)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi))
  have hMpow_pos : 0 < M ^ f.natDegree :=
    zero_lt_iff.mpr (pow_ne_zero _ (zero_lt_one.trans_le hM1).ne')
  let δ : ValueGroupWithZero K̃ := min 1 (ε ^ f.natDegree / M ^ f.natDegree)
  have hδ : 0 < δ := lt_min zero_lt_one
    (zero_lt_iff.mpr (div_ne_zero (pow_ne_zero _ hε.ne') hMpow_pos.ne'))
  have hδ_mul : δ * M ^ f.natDegree ≤ ε ^ f.natDegree :=
    (mul_le_mul' (min_le_right _ _) le_rfl).trans_eq (div_mul_cancel₀ _ hMpow_pos.ne')
  refine ⟨δ, hδ, fun g hg hdeg hcoeff ↦ ⟨fun β hβ ↦ ?_, fun α hα ↦ ?_⟩⟩
  · have hgM : ∀ i < g.natDegree, valuation K̃ (algebraMap K K̃ (g.coeff i)) ≤ M := fun i hi ↦ by
      rw [hdeg] at hi; rw [show algebraMap K K̃ (g.coeff i) =
        algebraMap K K̃ (f.coeff i) - algebraMap K K̃ (f.coeff i - g.coeff i) by rw [map_sub]; ring]
      exact (valuation K̃).map_sub_le (hfM i hi)
        ((hcoeff i hi).le.trans ((min_le_left _ _).trans hM1))
    exact exists_root_valuation_sub_lt_of_eval_lt hf
      ((valuation_aeval_lt_of_coeff_sub_lt hf hg hdeg hM1 hδ hcoeff hβ
        (valuation_le_of_aeval_eq_zero hg hM1 hgM hβ)).trans_le hδ_mul)
  · have hcoeff' : ∀ i < g.natDegree,
        valuation K̃ (algebraMap K K̃ (g.coeff i - f.coeff i)) < δ := fun i hi ↦ by
      rw [hdeg] at hi; rw [map_sub, Valuation.map_sub_swap, ← map_sub]; exact hcoeff i hi
    obtain ⟨β, hβ, hlt⟩ := exists_root_valuation_sub_lt_of_eval_lt hg
      ((valuation_aeval_lt_of_coeff_sub_lt hg hf hdeg.symm hM1 hδ hcoeff' hα
        (valuation_le_of_aeval_eq_zero hf hM1 hfM hα)).trans_le (by rw [hdeg]; exact hδ_mul))
    exact ⟨β, hβ, by rwa [Valuation.map_sub_swap]⟩
end RootContinuity

section Stability
variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K

/-- The splitting field of `f : K[X]` inside `AlgebraicClosure K` (Kuhlmann, §14.10, Thm 14.37). -/
noncomputable def splittingFieldIn (f : K[X]) : IntermediateField K K̃ :=
  IntermediateField.adjoin K {α : K̃ | aeval α f = 0}

/-- Helper for Kuhlmann Theorem 14.37. -/
theorem mem_splittingFieldIn_of_aeval_eq_zero {f : K[X]} {α : K̃} (hα : aeval α f = 0) :
    α ∈ splittingFieldIn f := IntermediateField.subset_adjoin K {α : K̃ | aeval α f = 0} hα

/-- Helper for Kuhlmann Theorem 14.37. -/
theorem splittingFieldIn_le_iff {f : K[X]} {E : IntermediateField K K̃} :
    splittingFieldIn f ≤ E ↔ ∀ α : K̃, aeval α f = 0 → α ∈ E := IntermediateField.adjoin_le_iff

variable [ValuativeRel K] [ValuativeRel (AlgebraicClosure K)]
  [ValuativeExtension K (AlgebraicClosure K)]

private theorem exists_mapValueGroupWithZero_le_of_pos {δ : ValueGroupWithZero K̃} (hδ : 0 < δ) :
    ∃ γ : (ValueGroupWithZero K)ˣ, mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) ≤ δ := by
  obtain ⟨z, rfl⟩ := valuation_surjective (K := K̃) δ
  let q : K[X] := minpoly K z⁻¹
  have hq_monic : q.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic z⁻¹).isIntegral
  let M : ValueGroupWithZero K :=
    (Finset.range (q.natDegree + 1)).sup fun i ↦ valuation K (q.coeff i)
  have hM1 : 1 ≤ M := by
    simpa [coeff_natDegree, hq_monic.leadingCoeff] using Finset.le_sup
      (f := fun i ↦ valuation K (q.coeff i)) (Finset.mem_range.mpr (Nat.lt_succ_self q.natDegree))
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hmapM_pos : 0 < mapValueGroupWithZero K K̃ M := by
    simpa [map_zero] using mapValueGroupWithZero_strictMono (A := K) (B := K̃) hM_pos
  have hqM : ∀ i < q.natDegree,
      valuation K̃ (algebraMap K K̃ (q.coeff i)) ≤ mapValueGroupWithZero K K̃ M := fun i hi ↦ by
    rw [← mapValueGroupWithZero_valuation]
    exact (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).monotone (Finset.le_sup
      (f := fun j ↦ valuation K (q.coeff j)) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hi)))
  have hinv_le : (valuation K̃ z)⁻¹ ≤ mapValueGroupWithZero K K̃ M := by
    rw [← map_inv₀]
    exact valuation_le_of_aeval_eq_zero hq_monic
      (by simpa [map_one] using (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).monotone hM1)
      hqM (minpoly.aeval K z⁻¹)
  refine ⟨Units.mk0 M⁻¹ (inv_ne_zero hM_pos.ne'), ?_⟩
  change mapValueGroupWithZero K K̃ M⁻¹ ≤ valuation K̃ z; rw [map_inv₀]
  have hmul := mul_le_mul' hinv_le (le_refl (valuation K̃ z * (mapValueGroupWithZero K K̃ M)⁻¹))
  rwa [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul,
    mul_left_comm, mul_inv_cancel₀ hmapM_pos.ne', mul_one] at hmul

/-- **Krasner stability of splitting fields** (Kuhlmann, §14.10, Theorem 14.37; Warner, Thm 32.20):
for henselian `(K, v)` and monic separable `f : K[X]`, there exists `γ : (ValueGroupWithZero K)ˣ`
such that every monic `g : K[X]` of the same degree with `v(f_i - g_i) < γ` for `i < f.natDegree`
is separable and has the same splitting field in `K̃` as `f`. -/
theorem exists_stability_splittingField [IsHenselian K] {f : K[X]} (hf : f.Monic)
    (hsep : f.Separable) :
    ∃ γ : (ValueGroupWithZero K)ˣ,
      ∀ g : K[X], g.Monic → g.natDegree = f.natDegree →
        (∀ i < f.natDegree, valuation K (f.coeff i - g.coeff i) < (γ : ValueGroupWithZero K)) →
        g.Separable ∧ splittingFieldIn g = splittingFieldIn f := by
  classical
  let fKt := f.map (algebraMap K K̃); have hfKt_monic : fKt.Monic := hf.map (algebraMap K K̃)
  have hfKt_sep : fKt.Separable := hsep.map
  have hf_nodup : fKt.roots.Nodup := by
    rw [(IsAlgClosed.splits fKt).eq_prod_roots_of_monic hfKt_monic] at hfKt_sep
    exact nodup_of_separable_multiset_prod_X_sub_C hfKt_sep
  let Rf : Finset K̃ := fKt.roots.toFinset
  have hRf_card : Rf.card = f.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hf_nodup, card_roots_map_of_monic (E := K̃) hf]
  let pairs : Finset (K̃ × K̃) := (Rf ×ˢ Rf).filter fun p ↦ p.1 ≠ p.2
  let ε : ValueGroupWithZero K̃ :=
    if h : pairs.Nonempty then pairs.inf' h fun p ↦ valuation K̃ (p.1 - p.2) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]; split_ifs with h
    · rw [Finset.lt_inf'_iff]; intro p hp
      exact zero_lt_iff.mpr
        ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2))
    · exact zero_lt_one
  have hε_le : ∀ α₁ ∈ Rf, ∀ α₂ ∈ Rf, α₁ ≠ α₂ → ε ≤ valuation K̃ (α₁ - α₂) := by
    intro α₁ h₁ α₂ h₂ hne
    have hmem : (α₁, α₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hne⟩
    have hnon : pairs.Nonempty := ⟨(α₁, α₂), hmem⟩; simp only [ε, hnon, ↓reduceDIte]
    exact Finset.inf'_le (f := fun p : K̃ × K̃ ↦ valuation K̃ (p.1 - p.2)) hmem
  obtain ⟨δ, hδ_pos, hcont⟩ := exists_root_valuation_sub_lt hf hε_pos
  obtain ⟨γ, hγ_le⟩ := exists_mapValueGroupWithZero_le_of_pos hδ_pos
  refine ⟨γ, fun g hg hdeg hcoeff ↦ ?_⟩
  obtain ⟨-, hgf⟩ := hcont g hg hdeg fun i hi ↦ by
    rw [← mapValueGroupWithZero_valuation]
    exact (mapValueGroupWithZero_strictMono (A := K) (B := K̃) (hcoeff i hi)).trans_le hγ_le
  let gKt := g.map (algebraMap K K̃); let Rg : Finset K̃ := gKt.roots.toFinset
  have hg_roots_card : gKt.roots.card = f.natDegree :=
    (card_roots_map_of_monic (E := K̃) hg).trans hdeg
  have hφ_ex : ∀ α : K̃, α ∈ Rf → ∃ β ∈ Rg, valuation K̃ (α - β) < ε := fun α hα ↦ by
    obtain ⟨β, hβ, hlt⟩ := hgf α ((mem_roots_map_iff hf.ne_zero).mp hα)
    exact ⟨β, (mem_roots_map_iff hg.ne_zero).mpr hβ, hlt⟩
  let φ : K̃ → K̃ := fun α ↦ if h : α ∈ Rf then (hφ_ex α h).choose else 0
  have hφ_spec (α) (hα : α ∈ Rf) : φ α ∈ Rg ∧ valuation K̃ (α - φ α) < ε := by
    simp only [φ, hα, ↓reduceDIte]; exact (hφ_ex α hα).choose_spec
  have hφ_inj : Set.InjOn φ (Rf : Set K̃) := fun α₁ h₁ α₂ h₂ heq ↦ by
    by_contra hne
    refine not_lt_of_ge (hε_le α₁ h₁ α₂ h₂ hne) ?_
    rw [show α₁ - α₂ = (α₁ - φ α₁) + -(α₂ - φ α₂) by rw [heq]; ring]
    exact (Valuation.map_add (valuation K̃) _ _).trans_lt
      (max_lt (hφ_spec α₁ h₁).2 (by rw [Valuation.map_neg]; exact (hφ_spec α₂ h₂).2))
  have hRg_eq_card : Rg.card = gKt.roots.card := le_antisymm (Multiset.toFinset_card_le gKt.roots)
    (by rw [hg_roots_card, ← hRf_card]
        exact Finset.card_le_card_of_injOn φ (fun α hα ↦ (hφ_spec α hα).1) hφ_inj)
  have hg_sep : g.Separable := separable_of_separable_map (algebraMap K K̃) (by
    change gKt.Separable
    rw [(IsAlgClosed.splits gKt).eq_prod_roots_of_monic (hg.map _)]
    refine separable_multiset_prod_X_sub_C_of_nodup ?_
    rw [← Multiset.eq_of_le_of_card_le (Multiset.dedup_le gKt.roots) hRg_eq_card.ge]
    exact Multiset.nodup_dedup _)
  have hRg_img : Rf.image φ = Rg :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun α hα ↦ (hφ_spec α hα).1)
      (le_of_eq (by rw [Finset.card_image_of_injOn hφ_inj, hRg_eq_card, hg_roots_card, hRf_card]))
  have hNf_le_Ng : splittingFieldIn f ≤ splittingFieldIn g := by
    rw [splittingFieldIn_le_iff]; intro α hα
    have hαRf : α ∈ Rf := (mem_roots_map_iff hf.ne_zero).mpr hα
    have hα_in : α ∈ K⟮φ α⟯ :=
      mem_adjoin_simple_of_valuation_sub_lt (hsep.of_dvd (minpoly.dvd K α hα)) fun σ hσ ↦ by
        have hσαRf : σ α ∈ Rf := (mem_roots_map_iff hf.ne_zero).mpr (by
          simpa [hα] using congrArg (fun ψ : K[X] →ₐ[K] K̃ ↦ ψ f) (aeval_algEquiv σ α))
        exact (hφ_spec α hαRf).2.trans_le (hε_le α hαRf (σ α) hσαRf hσ.symm)
    exact (IntermediateField.adjoin_simple_le_iff.mpr (mem_splittingFieldIn_of_aeval_eq_zero
      ((mem_roots_map_iff hg.ne_zero).mp (hφ_spec α hαRf).1))) hα_in
  have hNg_le_Nf : splittingFieldIn g ≤ splittingFieldIn f := by
    rw [splittingFieldIn_le_iff]; intro β hβ
    have hβRg : β ∈ Rg := (mem_roots_map_iff hg.ne_zero).mpr hβ
    obtain ⟨α, hαRf, hφα⟩ := Finset.mem_image.mp (hRg_img.symm ▸ hβRg)
    have hβ_in : β ∈ K⟮α⟯ :=
      mem_adjoin_simple_of_valuation_sub_lt (hg_sep.of_dvd (minpoly.dvd K β hβ)) fun σ hσ ↦ by
        have hσβRg : σ β ∈ Rg := (mem_roots_map_iff hg.ne_zero).mpr (by
          simpa [hβ] using congrArg (fun ψ : K[X] →ₐ[K] K̃ ↦ ψ g) (aeval_algEquiv σ β))
        obtain ⟨α', hα'Rf, hφα'⟩ := Finset.mem_image.mp (hRg_img.symm ▸ hσβRg)
        have hdist : ε ≤ valuation K̃ (β - σ β) := by
          by_contra hlt; refine not_lt_of_ge
            (hε_le α hαRf α' hα'Rf fun h ↦ hσ (by rw [← hφα', ← h, hφα])) ?_
          rw [show α - α' = (α - β) + ((β - σ β) + -(α' - σ β)) by ring]
          exact (Valuation.map_add (valuation K̃) _ _).trans_lt (max_lt (hφα ▸ (hφ_spec α hαRf).2)
            ((Valuation.map_add (valuation K̃) _ _).trans_lt (max_lt (lt_of_not_ge hlt)
              (by rw [Valuation.map_neg, ← hφα']; exact (hφ_spec α' hα'Rf).2))))
        rw [Valuation.map_sub_swap]; exact (hφα ▸ (hφ_spec α hαRf).2).trans_le hdist
    exact (IntermediateField.adjoin_simple_le_iff.mpr (mem_splittingFieldIn_of_aeval_eq_zero
      ((mem_roots_map_iff hf.ne_zero).mp hαRf))) hβ_in
  exact ⟨hg_sep, le_antisymm hNg_le_Nf hNf_le_Ng⟩
end Stability

section CompletionStability
/-- **Approximation preserving splitting fields over `Completion K`** (Kuhlmann, §14.10, Thm 14.37):
if `(K, v)` is henselian and `f : (Completion K)[X]` is monic separable, there exists monic
separable `g : K[X]` of the same degree whose image in `(Completion K)[X]` has the same splitting
field in `AlgebraicClosure (Completion K)` as `f`. -/
theorem exists_approx_polynomial_same_splittingField {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] [ValuativeRel (AlgebraicClosure (Completion K))]
    [ValuativeExtension (Completion K) (AlgebraicClosure (Completion K))]
    {f : (Completion K)[X]} (hf : f.Monic) (hsep : f.Separable) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = f.natDegree ∧ g.Separable ∧
      splittingFieldIn (g.map (algebraMap K (Completion K))) = splittingFieldIn f := by
  obtain ⟨δ, hstab⟩ := exists_stability_splittingField hf hsep
  obtain ⟨γ₀, hγ₀⟩ :=
    mapValueGroupWithZero_completion_surjective K (δ : ValueGroupWithZero (Completion K))
  obtain ⟨g, hg_monic, hg_deg, hg_approx⟩ := exists_approx_polynomial hf
    (Units.mk0 γ₀ fun h0 ↦ δ.ne_zero (by rw [← hγ₀, h0, map_zero]))
  obtain ⟨hgC_sep, hsf⟩ := hstab (g.map (algebraMap K (Completion K))) (hg_monic.map _)
    ((natDegree_map_completion g).trans hg_deg) fun i _ ↦ by
      have h := hg_approx i; rw [Units.val_mk0, hγ₀] at h
      simpa [coeff_map, UniformSpace.Completion.algebraMap_def] using h
  exact ⟨g, hg_monic, hg_deg, separable_of_separable_map (algebraMap K (Completion K)) hgC_sep, hsf⟩
end CompletionStability

end ValuativeRel
