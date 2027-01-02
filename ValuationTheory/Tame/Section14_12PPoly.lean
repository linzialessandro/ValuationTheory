/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Section14_12
public import ValuationTheory.Tame.Theorem13_24
public import ValuationTheory.Tame.AdditivePolynomial
public import ValuationTheory.Tame.AlgebraicallyMaximal

/-!
# `p`-polynomial extremality characterizations (Kuhlmann, §§14.11–14.12)

Formalization of the closing `p`-polynomial remarks of Kuhlmann, *Valuation Theory*, §14.11
(p. 384) and §14.12 (p. 386), using `ValuativeRel.theorem13_24_exists_additivePoly` (the
library's form of Theorem 13 of [Ku3]).

In `ValuationTheory.Tame.AdditivePolynomial`, `IsPPolynomial p A` requires every exponent in
`A.support` to be a power of `p` (so for `p > 0`, `A.coeff 0 = 0`, matching
`IsAdditivePolynomial p A`). General `p`-polynomials with constant term are therefore written
`A - C c` with `IsAdditivePolynomial p A` (as in `IsPClosed` and `Theorem13_24`).

## Main results

For a henselian valued field `(K, v)` of prime characteristic `p`:
* `exists_separable_additivePoly_sub_C_not_isKExtremalPoly` and
  `exists_separable_additivePoly_sub_C_not_isOExtremalPoly`: non-separable-algebraically-maximal
  `K` admits a separable `p`-polynomial `A - C c` (`A ≠ 0` additive) that is not `K`-extremal
  (resp. `𝒪`-extremal).
* `isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isKExtremalPoly` and
  `isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isOExtremalPoly`:
  iff characterizations of `IsSeparableAlgebraicallyMaximal K` via separable `p`-polynomials.
* `exists_additivePoly_sub_C_not_isKExtremalPoly` and
  `exists_additivePoly_sub_C_not_isOExtremalPoly`: non-algebraically-maximal `K` admits a
  `p`-polynomial `A - C c` (`A ≠ 0` additive) that is not `K`-extremal (resp. `𝒪`-extremal).
* `isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isKExtremalPoly` and
  `isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isOExtremalPoly`:
  iff characterizations of `IsAlgebraicallyMaximal K` via `p`-polynomials.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.11 (p. 384) and §14.12 (p. 386).
-/

@[expose] public section

open Polynomial ValuativeExtension IntermediateField
open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Private helpers -/

private lemma multiset_prod_eq_pow {M : Type*} [CommMonoid M] {α : Type*} (s : Multiset α)
    (f : α → M) (a : M) (h : ∀ x ∈ s, f x = a) : (s.map f).prod = a ^ s.card := by
  induction s using Multiset.induction_on with | empty => simp | cons x t ih =>
    simp [h x (Multiset.mem_cons_self x t), ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy),
      pow_succ']

private lemma pow_lt_pow_of_lt {G : Type*} [LinearOrderedCommGroupWithZero G] {a b : G}
    (h : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with | zero => exact (lt_irrefl 0 hn).elim | succ n ih =>
    rcases n with _ | n; · simpa using h
    have hb : 0 < b := lt_of_le_of_lt zero_le h; have hih := ih (Nat.succ_pos n)
    rw [pow_succ' a (n + 1), pow_succ' b (n + 1)]
    exact (mul_le_mul' h.le le_rfl).trans_lt
      (lt_of_le_of_ne (mul_le_mul' le_rfl hih.le) fun e ↦ hih.ne (mul_left_cancel₀ hb.ne' e))

private lemma valuation_algEquiv_eq {K : Type u} [Field K] [wK : ValuativeRel K] [IsHenselian K]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (z : AlgebraicClosure K) :
    letI := absoluteValuativeRel K
    valuation (AlgebraicClosure K) (σ z) = valuation (AlgebraicClosure K) z := by
  classical
  let Kbar := AlgebraicClosure K; let := absoluteValuativeRel K
  have : ValuativeExtension K Kbar := absoluteValuativeExtension K
  have hφ : ValuativeRel.comap (σ.toRingHom.comp (algebraMap K Kbar)) = wK := by
    ext x y; rw [ValuativeRel.comap_vle_iff, RingHom.comp_apply, RingHom.comp_apply]
    change σ (algebraMap K Kbar x) ≤ᵥ σ (algebraMap K Kbar y) ↔ x ≤ᵥ y
    rw [σ.commutes, σ.commutes, ValuativeExtension.vle_iff_vle]
  have hcomap : ValuativeRel.comap σ.toRingHom = absoluteValuativeRel K :=
    (HasUniqueExtensions.of_isHenselian K).comap_eq_of_ringHom σ.toRingHom hφ
  have hσ_vle (u v : Kbar) : σ u ≤ᵥ σ v ↔ u ≤ᵥ v := by
    have h := congrArg (fun w : ValuativeRel Kbar ↦ w.vle u v) hcomap
    exact (ValuativeRel.comap_vle_iff σ.toRingHom).symm.trans (iff_of_eq h)
  have hσ_lt (u v : Kbar) :
      valuation Kbar (σ u) < valuation Kbar (σ v) ↔ valuation Kbar u < valuation Kbar v := by
    rw [← not_le, ← not_le, ← (valuation Kbar).vle_iff_le, ← (valuation Kbar).vle_iff_le]
    exact not_congr (hσ_vle v u)
  let S : Finset Kbar := ((minpoly K z).map (algebraMap K Kbar)).roots.toFinset
  have hmem (k : ℕ) : σ^[k] z ∈ S := by
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (minpoly.ne_zero
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)), IsRoot.def, ← eval₂_eq_eval_map,
      ← aeval_def]
    induction k with
    | zero => exact minpoly.aeval K z
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := congrArg (fun φ : K[X] →ₐ[K] Kbar ↦ φ (minpoly K z))
        (Polynomial.aeval_algEquiv σ (σ^[k] z))
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1; rw [h1, ih, map_zero]
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ σ^[k] z) := fun hinj ↦ by
    have hsub : (Finset.range (S.card + 1)).image (fun k : ℕ ↦ σ^[k] z) ⊆ S := by
      intro y hy; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard; omega
  rcases lt_trichotomy (valuation Kbar (σ z)) (valuation Kbar z) with hlt | heq | hgt
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hanti : StrictAnti (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictAnti_nat_of_succ_lt fun k ↦ by
        induction k with | zero => exact hlt | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_rhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hanti.injective (congrArg (valuation Kbar) hij)
  · exact heq
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hmono : StrictMono (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        induction k with | zero => exact hgt | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_lhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hmono.injective (congrArg (valuation Kbar) hij)

private lemma not_isKExtremalPoly_minpoly_of_isImmediate {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {L : IntermediateField K (AlgebraicClosure K)}
    (hL : IsImmediateIntermediate (K := K) L) {a : L}
    (ha_not_bot : (a : AlgebraicClosure K) ∉ (⊥ : IntermediateField K (AlgebraicClosure K))) :
    ¬ IsKExtremalPoly (minpoly K (a : AlgebraicClosure K)) := by
  let Kbar := AlgebraicClosure K; let := absoluteValuativeRel K
  have : ValuativeExtension K Kbar := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L Kbar)
  have : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  let ιK := algebraMap K Kbar; let f : Polynomial K := minpoly K (a : Kbar)
  rintro ⟨c₀, hc₀⟩
  obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp hL
    (a - algebraMap K L c₀) fun h0 ↦ ha_not_bot <|
      IntermediateField.mem_bot.mpr ⟨c₀, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩
  let c : K := c₀ + d
  have hc_lt : valuation Kbar (ιK c - (a : Kbar)) <
      valuation Kbar (ιK c₀ - (a : Kbar)) := by
    have hd' : valuation Kbar (((a - algebraMap K L c₀) - algebraMap K L d : L) : Kbar) <
        valuation Kbar ((a - algebraMap K L c₀ : L) : Kbar) := by
      rwa [← not_le, ← (valuation L).vle_iff_le, ValuativeRel.comap_vle_iff,
        (valuation Kbar).vle_iff_le, not_le] at hd
    rw [show (((a - algebraMap K L c₀) - algebraMap K L d : L) : Kbar) = (a : Kbar) - ιK c by
      simp only [c, map_add]; change (a : Kbar) - ιK c₀ - ιK d = _; ring] at hd'
    change valuation Kbar ((a : Kbar) - ιK c) < valuation Kbar ((a : Kbar) - ιK c₀) at hd'
    rwa [← neg_sub (a : Kbar) (ιK c), Valuation.map_neg,
      ← neg_sub (a : Kbar) (ιK c₀), Valuation.map_neg]
  let fKbar : Polynomial Kbar := f.map ιK
  have hfKbar_monic : fKbar.Monic :=
    (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)).isIntegral).map _
  have hcard_pos : 0 < fKbar.roots.card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨(a : Kbar), by rw [mem_roots hfKbar_monic.ne_zero, IsRoot.def, ← eval₂_eq_eval_map,
      ← aeval_def]; exact minpoly.aeval K (a : Kbar)⟩
  have : Normal K Kbar := IsAlgClosure.normal K Kbar
  have hval_eval (x : K) : valuation Kbar (ιK (f.eval x)) =
      (valuation Kbar (ιK x - (a : Kbar))) ^ fKbar.roots.card := by
    rw [show ιK (f.eval x) = (fKbar.roots.map fun r ↦ ιK x - r).prod by
      rw [← eval_map_apply (f := ιK) (p := f) (x := x)]
      exact (IsAlgClosed.splits fKbar).eval_eq_prod_roots_of_monic hfKbar_monic _,
      map_multiset_prod, Multiset.map_map]
    refine multiset_prod_eq_pow fKbar.roots _ _ fun r hr ↦ ?_
    have hr_aeval : aeval r f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hfKbar_monic.ne_zero).mp hr
    obtain ⟨σ, hσa⟩ :=
      minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)) hr_aeval
    change valuation Kbar (ιK x - r) = _
    rw [show ιK x - r = σ (ιK x - (a : Kbar)) by rw [map_sub, σ.commutes, hσa]]
    exact valuation_algEquiv_eq σ _
  refine not_lt_of_ge (hc₀ c)
    ((mapValueGroupWithZero_strictMono (A := K) (B := Kbar)).lt_iff_lt.mp ?_)
  rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
  change valuation Kbar (ιK (f.eval c)) < valuation Kbar (ιK (f.eval c₀))
  rw [hval_eval c, hval_eval c₀]; exact pow_lt_pow_of_lt hc_lt hcard_pos

private lemma exists_isAtom_le_of_finiteDimensional {K : Type u} [Field K]
    {M₀ : IntermediateField K (AlgebraicClosure K)} [FiniteDimensional K M₀]
    (hM₀ : M₀ ≠ ⊥) :
    ∃ M : IntermediateField K (AlgebraicClosure K), M ≤ M₀ ∧ IsAtom M := by
  classical
  have hex : ∃ n : ℕ, ∃ M : IntermediateField K (AlgebraicClosure K),
      M ≤ M₀ ∧ M ≠ ⊥ ∧ Module.finrank K M = n :=
    ⟨Module.finrank K M₀, M₀, le_rfl, hM₀, rfl⟩
  obtain ⟨M, hM_le, hM_ne, hM_rank⟩ := Nat.find_spec hex
  refine ⟨M, hM_le, hM_ne, fun E hEM ↦ ?_⟩
  by_contra hE_ne
  let f : M →ₗ[K] M₀ := (IntermediateField.inclusion hM_le).toLinearMap
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (by simpa [f] using congrArg (Subtype.val : M₀ → AlgebraicClosure K) h)
  have : FiniteDimensional K M :=
    Module.Finite.equiv (LinearEquiv.ofInjective f hf_inj).symm
  let g : E →ₗ[K] M := (IntermediateField.inclusion hEM.le).toLinearMap
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Subtype.ext (by simpa [g] using congrArg (Subtype.val : M → AlgebraicClosure K) h)
  have hrange_fin : Module.finrank K (LinearMap.range g) = Module.finrank K E :=
    LinearMap.finrank_range_of_inj hg_inj
  have hle : Module.finrank K E ≤ Module.finrank K M :=
    hrange_fin ▸ Submodule.finrank_le (LinearMap.range g)
  have hlt : Module.finrank K E < Module.finrank K M := by
    refine lt_of_le_of_ne hle fun heq ↦ hEM.ne ?_
    have htop : LinearMap.range g = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrange_fin.trans heq)
    refine le_antisymm hEM.le fun x hx ↦ ?_
    obtain ⟨y, hy⟩ : (⟨x, hx⟩ : M) ∈ LinearMap.range g := by rw [htop]; trivial
    have hxy : (y : AlgebraicClosure K) = x := by
      simpa [g] using congrArg (Subtype.val : M → AlgebraicClosure K) hy
    rw [← hxy]; exact y.2
  exact Nat.find_min hex (hM_rank ▸ hlt) ⟨E, hEM.le.trans hM_le, hE_ne, rfl⟩

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (f : R[X]) (a : R) (n : ℕ) :
    (f.comp (C a * X)).coeff n = f.coeff n * a ^ n := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial k r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow,
      coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · simp

private lemma isAdditivePolynomial_comp_C_mul_X {R : Type*} [CommSemiring R] {p : ℕ}
    {A : R[X]} (hA : IsAdditivePolynomial p A) (a : R) :
    IsAdditivePolynomial p (A.comp (C a * X)) := by
  refine ⟨fun n hn ↦ ?_, by rw [coeff_comp_C_mul_X, hA.2, zero_mul]⟩
  rw [mem_support_iff, coeff_comp_C_mul_X] at hn
  exact hA.1 n (mem_support_iff.mpr (left_ne_zero_of_mul hn))

private lemma comp_C_mul_X_ne_zero {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    {a : K} (ha : a ≠ 0) : f.comp (C a * X) ≠ 0 := by
  intro h0
  have h := congrArg (fun q : K[X] ↦ q.coeff f.natDegree) h0
  rw [coeff_comp_C_mul_X, coeff_zero] at h
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr hf) (pow_ne_zero _ ha) h

private lemma separable_comp_inv_mul_X {K : Type u} [Field K] {f : Polynomial K}
    (hf : f.Separable) {c : K} (hc : c ≠ 0) : (f.comp (C c⁻¹ * X)).Separable := by
  obtain ⟨u, v, huv⟩ := hf
  let φ : Polynomial K := C c⁻¹ * X
  have hderiv : derivative (f.comp φ) = (derivative f).comp φ * C c⁻¹ := by
    dsimp only [φ]; rw [derivative_comp, derivative_mul, derivative_C, derivative_X]; ring
  refine ⟨u.comp φ, v.comp φ * C c, ?_⟩
  have hcomp := congrArg (fun p ↦ p.comp φ) huv
  rw [add_comp, mul_comp, mul_comp, one_comp] at hcomp; rw [hderiv]
  calc u.comp φ * f.comp φ + v.comp φ * C c * ((derivative f).comp φ * C c⁻¹)
      = u.comp φ * f.comp φ + v.comp φ * (derivative f).comp φ * (C c * C c⁻¹) := by ring
    _ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, map_one, mul_one]; exact hcomp

private lemma minpoly_eq_X_pow_sub_C {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime]
    [CharP K p] {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K))) {b : K}
    (hb : ϑ ^ p = algebraMap K (AlgebraicClosure K) b) :
    minpoly K ϑ = X ^ p - C b := by
  let Kbar := AlgebraicClosure K
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  have haeval : aeval ϑ (X ^ p - C b) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hb, sub_self]
  have hint : IsIntegral K ϑ := (Algebra.IsAlgebraic.isAlgebraic (R := K) ϑ).isIntegral
  have hmap_eq : (X ^ p - C b).map (algebraMap K Kbar) = (X - C ϑ) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, ← hb, map_pow]
  obtain ⟨k, hkp, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C ϑ).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap K Kbar) (minpoly.dvd K ϑ haeval))
  have hmap_eq' : (minpoly K ϑ).map (algebraMap K Kbar) = (X - C ϑ) ^ k :=
    (Polynomial.eq_of_monic_of_associated ((Polynomial.monic_X_sub_C ϑ).pow k)
      ((minpoly.monic hint).map _) hassoc.symm).symm
  have hdeg : (minpoly K ϑ).natDegree = k := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap K Kbar).injective,
      hmap_eq', Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hk_p : k = p := by
    by_contra hne
    have hcop : Nat.Coprime k p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hdeg ▸ minpoly.natDegree_pos hint)
        (lt_of_le_of_ne hkp hne))).symm
    have h0 := congrArg (fun q : Polynomial Kbar ↦ q.coeff 0) hmap_eq'
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero ((X - C ϑ) ^ k),
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub] at h0
    let c : K := (-1) ^ k * (minpoly K ϑ).coeff 0
    have hc : algebraMap K Kbar c = ϑ ^ k := by
      rw [map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hbez := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hϑ0 : ϑ ≠ 0 := fun hzero ↦ hϑ (by rw [hzero]; exact zero_mem _)
    have hval : algebraMap K Kbar (c ^ Nat.gcdA k p * b ^ Nat.gcdB k p) = ϑ := by
      rw [map_mul, map_zpow₀, map_zpow₀, hc, ← hb, ← zpow_natCast, ← zpow_natCast,
        ← zpow_mul, ← zpow_mul, ← zpow_add₀ hϑ0, ← hbez, zpow_one]
    exact hϑ (IntermediateField.mem_bot.mpr ⟨_, hval⟩)
  apply Polynomial.map_injective (algebraMap K Kbar) (algebraMap K Kbar).injective
  rw [hmap_eq', hk_p, hmap_eq]

/-! ### Kuhlmann, §14.12: separable-algebraically maximal fields via separable `p`-polynomials -/

/-- **Kuhlmann, §14.12, closing `p`-polynomial remark** (`K`-extremal): if a henselian valued
field `(K, v)` of prime characteristic `p` is not separable-algebraically maximal, then there
exist a nonzero additive `p`-polynomial `A ∈ K[X]` and `c ∈ K` such that `A - C c` is separable
and `(K, v)` is not `K`-extremal with respect to `A - C c`. -/
theorem exists_separable_additivePoly_sub_C_not_isKExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h : ¬ IsSeparableAlgebraicallyMaximal K) :
    ∃ (A : K[X]) (c : K), IsAdditivePolynomial p A ∧ A ≠ 0 ∧
      (A - C c).Separable ∧ ¬ IsKExtremalPoly (A - C c) := by
  unfold IsSeparableAlgebraicallyMaximal at h
  push Not at h
  obtain ⟨L, hL_sep, hL_imm, hL_ne⟩ := h
  obtain ⟨a, haL, ha_bot⟩ :
      ∃ a ∈ L, a ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    by_contra hno; push Not at hno
    exact hL_ne (le_antisymm hno bot_le)
  let M₀ : IntermediateField K (AlgebraicClosure K) := K⟮a⟯
  have hM₀_le : M₀ ≤ L := adjoin_simple_le_iff.mpr haL
  have hM₀_ne : M₀ ≠ ⊥ := fun hbot ↦ ha_bot (hbot ▸ mem_adjoin_simple_self K a)
  have : FiniteDimensional K M₀ :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  obtain ⟨M, hM_le, hM_atom⟩ := exists_isAtom_le_of_finiteDimensional hM₀_ne
  have hM_le_L : M ≤ L := hM_le.trans hM₀_le
  have hM_imm : IsImmediateIntermediate (K := K) M :=
    isImmediateIntermediate_of_le hM_le_L hL_imm
  have hM_sep : M ≤ separableClosure K (AlgebraicClosure K) := hM_le_L.trans hL_sep
  have hM_mpw : IsMinimalPurelyWild K M := ⟨isPurelyWild_of_isImmediate M hM_imm, hM_atom⟩
  obtain ⟨A, ϑ, c, hA_monic, _, hM_eq, _, hmin⟩ :=
    theorem13_24_exists_additivePoly (p := p) hM_mpw hM_sep
  have hϑ_bot :
      (ϑ : AlgebraicClosure K) ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    intro hmem
    apply hM_atom.1
    rw [← hM_eq]
    exact le_antisymm (adjoin_simple_le_iff.mpr hmem) bot_le
  exact ⟨A, c, ⟨hA_monic.2.1, hA_monic.2.2⟩, hA_monic.1.ne_zero,
    hmin ▸ mem_separableClosure_iff.mp (hM_sep ϑ.2),
    hmin ▸ not_isKExtremalPoly_minpoly_of_isImmediate hM_imm hϑ_bot⟩

/-- **Kuhlmann, §14.12, closing `p`-polynomial remark** (`𝒪`-extremal): if a henselian valued
field `(K, v)` of prime characteristic `p` is not separable-algebraically maximal, then there
exist a nonzero additive `p`-polynomial `A ∈ K[X]` and `c ∈ K` such that `A - C c` is separable
and `(K, v)` is not `𝒪`-extremal with respect to `A - C c`. -/
theorem exists_separable_additivePoly_sub_C_not_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h : ¬ IsSeparableAlgebraicallyMaximal K) :
    ∃ (A : K[X]) (c : K), IsAdditivePolynomial p A ∧ A ≠ 0 ∧
      (A - C c).Separable ∧ ¬ IsOExtremalPoly (A - C c) := by
  obtain ⟨A, c, hA, hA0, hsep, hnot⟩ :=
    exists_separable_additivePoly_sub_C_not_isKExtremalPoly (p := p) h
  obtain ⟨γ, hγ, hO⟩ := not_isOExtremalPoly_comp_inv_mul_X hnot
  obtain ⟨d, hd⟩ := valuation_surjective (K := K) γ
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hd; exact hγ.ne hd
  have hO' := hO d hd0 hd.le
  rw [sub_comp, C_comp] at hO'
  have hsep' := separable_comp_inv_mul_X hsep hd0
  rw [sub_comp, C_comp] at hsep'
  exact ⟨A.comp (C d⁻¹ * X), c, isAdditivePolynomial_comp_C_mul_X hA d⁻¹,
    comp_C_mul_X_ne_zero hA0 (inv_ne_zero hd0), hsep', hO'⟩

/-- **Kuhlmann, §14.12, closing `p`-polynomial remark** (`K`-extremal iff): a henselian valued
field `(K, v)` of prime characteristic `p` is separable-algebraically maximal if and only if it
is `K`-extremal with respect to every separable `p`-polynomial `A - C c`. -/
theorem isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isKExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsSeparableAlgebraicallyMaximal K ↔
      ∀ (A : K[X]) (c : K),
        IsAdditivePolynomial p A → (A - C c).Separable → IsKExtremalPoly (A - C c) :=
  ⟨fun hmax A c _ hsep ↦
     isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly.mp hmax (A - C c) hsep,
   fun h ↦ Classical.byContradiction fun hnot ↦
     let ⟨A, c, hA, _, hsep, hne⟩ :=
       exists_separable_additivePoly_sub_C_not_isKExtremalPoly (p := p) hnot
     hne (h A c hA hsep)⟩

/-- **Kuhlmann, §14.12, closing `p`-polynomial remark** (`𝒪`-extremal iff): a henselian valued
field `(K, v)` of prime characteristic `p` is separable-algebraically maximal if and only if it
is `𝒪`-extremal with respect to every separable `p`-polynomial `A - C c`. -/
theorem isSeparableAlgebraicallyMaximal_iff_forall_separable_additivePoly_sub_C_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsSeparableAlgebraicallyMaximal K ↔
      ∀ (A : K[X]) (c : K),
        IsAdditivePolynomial p A → (A - C c).Separable → IsOExtremalPoly (A - C c) :=
  ⟨fun hmax A c _ hsep ↦
     isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly.mp hmax (A - C c) hsep,
   fun h ↦ Classical.byContradiction fun hnot ↦
     let ⟨A, c, hA, _, hsep, hne⟩ :=
       exists_separable_additivePoly_sub_C_not_isOExtremalPoly (p := p) hnot
     hne (h A c hA hsep)⟩

/-! ### Kuhlmann, §14.11: algebraically maximal fields via `p`-polynomials -/

/-- **Kuhlmann, §14.11, closing `p`-polynomial remark** (`K`-extremal): if a henselian valued
field `(K, v)` of prime characteristic `p` is not algebraically maximal, then there exist a
nonzero additive `p`-polynomial `A ∈ K[X]` and `c ∈ K` such that `(K, v)` is not `K`-extremal
with respect to `A - C c`. -/
theorem exists_additivePoly_sub_C_not_isKExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] (h : ¬ IsAlgebraicallyMaximal K) :
    ∃ (A : K[X]) (c : K),
      IsAdditivePolynomial p A ∧ A ≠ 0 ∧ ¬ IsKExtremalPoly (A - C c) := by
  classical
  by_cases hsep : IsSeparableAlgebraicallyMaximal K
  · unfold IsAlgebraicallyMaximal at h; push Not at h
    obtain ⟨L, hL_imm, hL_ne⟩ := h
    have : IsPurelyInseparable K L := hsep.isPurelyInseparable_of_isImmediate hL_imm
    obtain ⟨x, hx_bot⟩ : ∃ x : L,
        (x : AlgebraicClosure K) ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      by_contra hno; push Not at hno
      exact hL_ne (le_antisymm (fun y hy ↦ hno ⟨y, hy⟩) bot_le)
    have : ExpChar K p := .prime hp.out
    have hex : ∃ n : ℕ,
        (x : AlgebraicClosure K) ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem K p x
      exact ⟨n, IntermediateField.mem_bot.mpr
        ⟨a, by simpa using congrArg (Subtype.val : L → AlgebraicClosure K) ha⟩⟩
    let n := Nat.find hex
    have hn_mem : (x : AlgebraicClosure K) ^ p ^ n ∈
        (⊥ : IntermediateField K (AlgebraicClosure K)) := Nat.find_spec hex
    have hn_ne : n ≠ 0 := fun h0 ↦ hx_bot (by simpa [h0] using hn_mem)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
    let ϑ : L := x ^ p ^ k
    have hϑ_val : (ϑ : AlgebraicClosure K) = (x : AlgebraicClosure K) ^ p ^ k := by simp [ϑ]
    have hϑ_bot :
        (ϑ : AlgebraicClosure K) ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      rw [hϑ_val]; exact Nat.find_min hex (by omega : k < n)
    have hϑ_pow : (ϑ : AlgebraicClosure K) ^ p ∈
        (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      rw [hϑ_val, ← pow_mul, ← pow_succ]; rwa [hk] at hn_mem
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp hϑ_pow
    have hmin : minpoly K (ϑ : AlgebraicClosure K) = X ^ p - C b :=
      minpoly_eq_X_pow_sub_C hϑ_bot hb.symm
    exact ⟨X ^ p, b, isAdditivePolynomial_X_pow hp.out.pos, (monic_X_pow p).ne_zero,
      hmin ▸ not_isKExtremalPoly_minpoly_of_isImmediate hL_imm hϑ_bot⟩
  · obtain ⟨A, c, hA, hA0, _, hnot⟩ :=
      exists_separable_additivePoly_sub_C_not_isKExtremalPoly (p := p) hsep
    exact ⟨A, c, hA, hA0, hnot⟩

/-- **Kuhlmann, §14.11, closing `p`-polynomial remark** (`𝒪`-extremal): if a henselian valued
field `(K, v)` of prime characteristic `p` is not algebraically maximal, then there exist a
nonzero additive `p`-polynomial `A ∈ K[X]` and `c ∈ K` such that `(K, v)` is not `𝒪`-extremal
with respect to `A - C c`. -/
theorem exists_additivePoly_sub_C_not_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h : ¬ IsAlgebraicallyMaximal K) :
    ∃ (A : K[X]) (c : K),
      IsAdditivePolynomial p A ∧ A ≠ 0 ∧ ¬ IsOExtremalPoly (A - C c) := by
  obtain ⟨A, c, hA, hA0, hnot⟩ := exists_additivePoly_sub_C_not_isKExtremalPoly (p := p) h
  obtain ⟨γ, hγ, hO⟩ := not_isOExtremalPoly_comp_inv_mul_X hnot
  obtain ⟨d, hd⟩ := valuation_surjective (K := K) γ
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hd; exact hγ.ne hd
  have hO' := hO d hd0 hd.le
  rw [sub_comp, C_comp] at hO'
  exact ⟨A.comp (C d⁻¹ * X), c, isAdditivePolynomial_comp_C_mul_X hA d⁻¹,
    comp_C_mul_X_ne_zero hA0 (inv_ne_zero hd0), hO'⟩

/-- **Kuhlmann, §14.11, closing `p`-polynomial remark** (`K`-extremal iff): a henselian valued
field `(K, v)` of prime characteristic `p` is algebraically maximal if and only if it is
`K`-extremal with respect to every `p`-polynomial `A - C c`. -/
theorem isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isKExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsAlgebraicallyMaximal K ↔
      ∀ (A : K[X]) (c : K), IsAdditivePolynomial p A → IsKExtremalPoly (A - C c) :=
  ⟨fun hmax A c _ ↦ isAlgebraicallyMaximal_iff_forall_isKExtremalPoly.mp hmax (A - C c),
   fun h ↦ Classical.byContradiction fun hnot ↦
     let ⟨A, c, hA, _, hne⟩ := exists_additivePoly_sub_C_not_isKExtremalPoly (p := p) hnot
     hne (h A c hA)⟩

/-- **Kuhlmann, §14.11, closing `p`-polynomial remark** (`𝒪`-extremal iff): a henselian valued
field `(K, v)` of prime characteristic `p` is algebraically maximal if and only if it is
`𝒪`-extremal with respect to every `p`-polynomial `A - C c`. -/
theorem isAlgebraicallyMaximal_iff_forall_additivePoly_sub_C_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {p : ℕ} [Fact p.Prime] [CharP K p] :
    IsAlgebraicallyMaximal K ↔
      ∀ (A : K[X]) (c : K), IsAdditivePolynomial p A → IsOExtremalPoly (A - C c) :=
  ⟨fun hmax A c _ ↦ isAlgebraicallyMaximal_iff_forall_isOExtremalPoly.mp hmax (A - C c),
   fun h ↦ Classical.byContradiction fun hnot ↦
     let ⟨A, c, hA, _, hne⟩ := exists_additivePoly_sub_C_not_isOExtremalPoly (p := p) hnot
     hne (h A c hA)⟩

end ValuativeRel
