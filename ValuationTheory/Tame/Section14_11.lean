/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_38
public import ValuationTheory.Henselian.UniqueExtension
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Valuation.Integral

/-!
# Algebraically maximal fields and extremality (Kuhlmann, §14.11)

This file formalizes the main results of Kuhlmann, *Valuation Theory*, §14.11:

* **Proposition 14.40**: a henselian valued field `(K, v)` is algebraically maximal if and only if
  it is `K`-extremal (equivalently, `𝒪`-extremal) with respect to every univariate polynomial
  `f ∈ K[X]` (`ValuativeRel.isAlgebraicallyMaximal_iff_forall_isKExtremalPoly`,
  `ValuativeRel.isAlgebraicallyMaximal_iff_forall_isOExtremalPoly`; stated under `[IsHenselian K]`
  because `IsAlgebraicallyMaximal` requires `[IsHenselian K]`).
* **Proposition 14.41 (`𝒪`-extremal version)**: if `(K, v)` is `𝒪`-extremal with respect to every
  separable univariate polynomial `f ∈ K[X]`, then `(K, v)` is henselian
  (`ValuativeRel.isHenselian_of_forall_separable_isOExtremalPoly`). The `K`-extremal direction of
  Proposition 14.41 (which in Kuhlmann uses finite-rank valuation decompositions and Warner,
  Theorem 32.15) is deferred.
* **Corollary 14.43**: every extremal valued field is henselian and algebraically maximal
  (`ValuativeRel.IsExtremal.isHenselian`, `ValuativeRel.IsExtremal.isAlgebraicallyMaximal`).

Corollary 14.42 (elementarity of the class of algebraically maximal valued fields) is deferred.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.11, Propositions 14.40–14.41 and
  Corollary 14.43.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial ValuativeExtension IntermediateField

universe u

namespace ValuativeRel

/-! ### Private helpers -/

private lemma multiset_prod_eq_pow {M : Type*} [CommMonoid M] {α : Type*}
    (s : Multiset α) (f : α → M) (a : M) (h : ∀ x ∈ s, f x = a) :
    (s.map f).prod = a ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp [h x (Multiset.mem_cons_self x t), ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy),
      pow_succ']

private lemma pow_lt_pow_of_lt {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a b : G} (h : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => exact (lt_irrefl 0 hn).elim
  | succ n ih =>
    rcases n with _ | n
    · simpa using h
    · have hb : 0 < b := lt_of_le_of_lt zero_le h
      have hih := ih (Nat.succ_pos n)
      rw [pow_succ' a (n + 1), pow_succ' b (n + 1)]
      exact (mul_le_mul_left h.le _).trans_lt
        (lt_of_le_of_ne (mul_le_mul_right hih.le b) fun e ↦ hih.ne (mul_left_cancel₀ hb.ne' e))

private lemma valuation_algEquiv_eq {K : Type u} [Field K] [wK : ValuativeRel K] [IsHenselian K]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (z : AlgebraicClosure K) :
    letI := absoluteValuativeRel K
    valuation (AlgebraicClosure K) (σ z) = valuation (AlgebraicClosure K) z := by
  classical
  let Kbar := AlgebraicClosure K
  let := absoluteValuativeRel K
  have : ValuativeExtension K Kbar := absoluteValuativeExtension K
  have hφ : ValuativeRel.comap (σ.toRingHom.comp (algebraMap K Kbar)) = wK := by
    ext x y
    rw [ValuativeRel.comap_vle_iff, RingHom.comp_apply, RingHom.comp_apply]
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
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
      rw [h1, ih, map_zero]
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ σ^[k] z) := fun hinj ↦ by
    have hsub : (Finset.range (S.card + 1)).image (fun k : ℕ ↦ σ^[k] z) ⊆ S := fun y hy ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard; omega
  rcases lt_trichotomy (valuation Kbar (σ z)) (valuation Kbar z) with hlt | heq | hgt
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hanti : StrictAnti (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictAnti_nat_of_succ_lt fun k ↦ by
        induction k with
        | zero => exact hlt
        | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_rhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hanti.injective (congrArg (valuation Kbar) hij)
  · exact heq
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hmono : StrictMono (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        induction k with
        | zero => exact hgt
        | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_lhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hmono.injective (congrArg (valuation Kbar) hij)

private lemma exists_eval_add_eq_taylor {R : Type*} [CommRing R] (p : Polynomial R) (x t : R) :
    ∃ r : R, p.eval (x + t) = p.eval x + p.derivative.eval x * t + t ^ 2 * r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨rp, hrp⟩ := hp; obtain ⟨rq, hrq⟩ := hq
    exact ⟨rp + rq, by simp only [eval_add, derivative_add, hrp, hrq]; ring⟩
  | monomial n a =>
    have hpow : ∀ k : ℕ, ∃ r : R, (x + t) ^ k = x ^ k + (k : R) * x ^ (k - 1) * t + t ^ 2 * r := by
      intro k; induction k with
      | zero => exact ⟨0, by simp⟩
      | succ k ih =>
        obtain ⟨r, hr⟩ := ih
        rcases k with _ | k
        · exact ⟨0, by simp⟩
        · refine ⟨x * r + (k + 1 : R) * x ^ k + t * r, ?_⟩
          simp only [Nat.add_sub_cancel] at hr ⊢; rw [pow_succ', hr]; push_cast; ring
    obtain ⟨r, hr⟩ := hpow n
    exact ⟨a * r, by simp only [eval_monomial, derivative_monomial, hr]; ring⟩

private lemma dvd_comp_add_mul_X {R : Type*} [CommRing R] (f : Polynomial R) (a₀ π : R) :
    C π ∣ (f.comp (C a₀ + C π * X) - C (f.eval a₀)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, eval_add, map_add,
      show p.comp (C a₀ + C π * X) + q.comp (C a₀ + C π * X) - (C (p.eval a₀) + C (q.eval a₀)) =
        (p.comp (C a₀ + C π * X) - C (p.eval a₀)) + (q.comp (C a₀ + C π * X) - C (q.eval a₀))
        by ring]
    exact dvd_add hp hq
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, eval_mul, eval_C, eval_pow,
      eval_X, map_mul, map_pow, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ (C c)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ',
        show (C a₀ + C π * X) * (C a₀ + C π * X) ^ n - C a₀ * C a₀ ^ n =
          C π * (X * (C a₀ + C π * X) ^ n) + C a₀ * ((C a₀ + C π * X) ^ n - C a₀ ^ n) by ring]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih _)

private lemma derivative_eq_of_comp_eq {R : Type*} [CommRing R] [IsDomain R]
    {f P : Polynomial R} {a₀ π : R} (hπ : π ≠ 0) (h : f.comp (C a₀ + C π * X) = C π * P) :
    P.derivative = f.derivative.comp (C a₀ + C π * X) := by
  apply mul_left_cancel₀ (C_ne_zero.mpr hπ)
  have hd := congrArg derivative h
  rw [derivative_comp, derivative_add, derivative_C, zero_add, derivative_mul, derivative_C,
    zero_mul, zero_add, derivative_X, mul_one, derivative_mul, derivative_C, zero_mul,
    zero_add] at hd
  exact hd.symm

/-! ### Kuhlmann, §14.11, Proposition 14.40 -/

/-- **Kuhlmann, §14.11, Proposition 14.40** (`K`-extremal characterization): a henselian valued
field `(K, v)` is algebraically maximal if and only if it is `K`-extremal with respect to every
univariate polynomial `f ∈ K[X]`. Stated under `[IsHenselian K]` because `IsAlgebraicallyMaximal`
requires `[IsHenselian K]`. -/
theorem isAlgebraicallyMaximal_iff_forall_isKExtremalPoly {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K] :
    IsAlgebraicallyMaximal K ↔ ∀ f : Polynomial K, IsKExtremalPoly f := by
  let Kbar := AlgebraicClosure K
  constructor
  · intro hmax f
    by_contra hf
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    obtain ⟨ι, _, _, _, c, a, hpc, _, hno, hlim, _, _, _⟩ := lemma14_38_K hf
    exact not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit hpc hno hlim hmax
  · intro hext L hL
    by_contra hne
    let := absoluteValuativeRel K
    have : ValuativeExtension K Kbar := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap L Kbar)
    have : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    have hex : ∃ a : L, (a : Kbar) ∉ (⊥ : IntermediateField K Kbar) := by
      by_contra h; apply hne
      refine le_antisymm (fun x hx ↦ ?_) bot_le
      by_contra hx'; exact h ⟨⟨x, hx⟩, hx'⟩
    obtain ⟨a, ha_not_bot⟩ := hex
    let f : Polynomial K := minpoly K (a : Kbar)
    have hf_monic : f.Monic :=
      minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)).isIntegral
    obtain ⟨c₀, hc₀⟩ := hext f
    have hsub_ne : a - algebraMap K L c₀ ≠ 0 := fun h0 ↦ ha_not_bot <|
      IntermediateField.mem_bot.mpr ⟨c₀, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩
    obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp hL
      (a - algebraMap K L c₀) hsub_ne
    have hval_lt_iff (x y : L) :
        valuation L x < valuation L y ↔
          valuation Kbar (x : Kbar) < valuation Kbar (y : Kbar) := by
      rw [← not_le, ← not_le, ← (valuation L).vle_iff_le, ← (valuation Kbar).vle_iff_le,
        ValuativeRel.comap_vle_iff]; rfl
    let c : K := c₀ + d
    have hc_lt : valuation Kbar (algebraMap K Kbar c - (a : Kbar)) <
        valuation Kbar (algebraMap K Kbar c₀ - (a : Kbar)) := by
      have hd' := (hval_lt_iff _ _).mp hd
      have hcoe : (((a - algebraMap K L c₀) - algebraMap K L d : L) : Kbar) =
          (a : Kbar) - algebraMap K Kbar c := by
        simp only [c, map_add]
        change (a : Kbar) - algebraMap K Kbar c₀ - algebraMap K Kbar d = _; ring
      rw [hcoe] at hd'
      change valuation Kbar ((a : Kbar) - algebraMap K Kbar c) <
        valuation Kbar ((a : Kbar) - algebraMap K Kbar c₀) at hd'
      rwa [← neg_sub (a : Kbar) (algebraMap K Kbar c), Valuation.map_neg,
        ← neg_sub (a : Kbar) (algebraMap K Kbar c₀), Valuation.map_neg]
    let fKbar : Polynomial Kbar := f.map (algebraMap K Kbar)
    have hfKbar_monic : fKbar.Monic := hf_monic.map _
    have hfKbar_splits : fKbar.Splits := IsAlgClosed.splits fKbar
    have ha_mem : (a : Kbar) ∈ fKbar.roots := by
      rw [mem_roots hfKbar_monic.ne_zero, IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
      exact minpoly.aeval K (a : Kbar)
    have hcard_pos : 0 < fKbar.roots.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨(a : Kbar), ha_mem⟩
    have : Normal K Kbar := IsAlgClosure.normal K Kbar
    have hval_eval (x : K) :
        valuation Kbar (algebraMap K Kbar (f.eval x)) =
          (valuation Kbar (algebraMap K Kbar x - (a : Kbar))) ^ fKbar.roots.card := by
      have hev : algebraMap K Kbar (f.eval x) =
          (fKbar.roots.map fun r ↦ algebraMap K Kbar x - r).prod := by
        rw [← eval_map_apply (f := algebraMap K Kbar) (p := f) (x := x)]
        exact hfKbar_splits.eval_eq_prod_roots_of_monic hfKbar_monic (algebraMap K Kbar x)
      rw [hev, map_multiset_prod, Multiset.map_map]
      refine multiset_prod_eq_pow fKbar.roots _ _ fun r hr ↦ ?_
      have hr_aeval : aeval r f = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hfKbar_monic.ne_zero).mp hr
      obtain ⟨σ, hσa⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)) hr_aeval
      change valuation Kbar (algebraMap K Kbar x - r) = _
      rw [show algebraMap K Kbar x - r = σ (algebraMap K Kbar x - (a : Kbar)) by
        rw [map_sub, σ.commutes, hσa]]
      exact valuation_algEquiv_eq σ _
    have hlt_K : valuation K (f.eval c) < valuation K (f.eval c₀) := by
      rw [← (mapValueGroupWithZero_strictMono (A := K) (B := Kbar)).lt_iff_lt,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        hval_eval c, hval_eval c₀]
      exact pow_lt_pow_of_lt hc_lt hcard_pos
    exact not_lt_of_ge (hc₀ c) hlt_K

/-- **Kuhlmann, §14.11, Proposition 14.40** (`𝒪`-extremal characterization): a henselian valued
field `(K, v)` is algebraically maximal if and only if it is `𝒪`-extremal with respect to every
univariate polynomial `f ∈ K[X]`. Stated under `[IsHenselian K]` because `IsAlgebraicallyMaximal`
requires `[IsHenselian K]`. -/
theorem isAlgebraicallyMaximal_iff_forall_isOExtremalPoly {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K] :
    IsAlgebraicallyMaximal K ↔ ∀ f : Polynomial K, IsOExtremalPoly f := by
  constructor
  · intro hmax f
    by_contra hf
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    obtain ⟨ι, _, _, _, c, a, _, hpc, _, hno, hlim, _, _, _⟩ := lemma14_38_O hf
    exact not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit hpc hno hlim hmax
  · intro h
    exact isAlgebraicallyMaximal_iff_forall_isKExtremalPoly.mpr
      (isKExtremalPoly_of_forall_isOExtremalPoly h)

/-! ### Kuhlmann, §14.11, Proposition 14.41 (`𝒪`-extremal version) -/

/-- **Kuhlmann, §14.11, Proposition 14.41** (`𝒪`-extremal version): if `(K, v)` is `𝒪`-extremal
with respect to every separable univariate polynomial `f ∈ K[X]`, then `(K, v)` is henselian.

The `K`-extremal direction of Proposition 14.41 (which in Kuhlmann uses finite-rank valuation
decompositions and Warner, Theorem 32.15) is deferred. -/
theorem isHenselian_of_forall_separable_isOExtremalPoly {K : Type u} [Field K] [ValuativeRel K]
    (h : ∀ f : Polynomial K, f.Separable → IsOExtremalPoly f) : IsHenselian K := by
  suffices ∀ n (f : Polynomial 𝒪[K]), f.natDegree = n → f.Monic →
      ∀ a₀ : 𝒪[K], f.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] →
        IsUnit (f.derivative.eval a₀) →
        ∃ a : 𝒪[K], f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] from
    ⟨{ is_henselian := fun f hf a₀ ha₀ hu ↦ this f.natDegree f rfl hf a₀ ha₀ hu }⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hdeg hf a₀ ha₀ hu
    have hdeg_pos : 0 < f.natDegree := by
      by_contra h0; have h0' : f.natDegree = 0 := by omega
      have hc1 : f.coeff 0 = 1 := by
        have := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, h0'] at this
      rw [eq_C_of_natDegree_eq_zero h0', hc1, map_one, eval_one] at ha₀
      exact (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).ne_top ((Ideal.eq_top_iff_one _).mpr ha₀)
    let fK : Polynomial K := f.map (algebraMap 𝒪[K] K)
    have hfK_monic : fK.Monic := hf.map _
    have hfK_deg : fK.natDegree = n := by
      rw [natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K), hdeg]
    by_cases hirr : Irreducible fK
    · have hfK'_ne : fK.derivative ≠ 0 := fun h0 ↦ by
        have h1 : algebraMap 𝒪[K] K (f.derivative.eval a₀) = 0 := by
          rw [← eval_map_apply (f := algebraMap 𝒪[K] K) (p := f.derivative) (x := a₀),
            ← derivative_map, h0, eval_zero]
        exact not_isUnit_zero ((IsFractionRing.injective 𝒪[K] K (h1.trans (map_zero _).symm)) ▸ hu)
      have hfK_sep : fK.Separable := hirr.coprime_iff_not_dvd.mpr fun hdvd ↦
        not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hfK'_ne)
          (Polynomial.natDegree_derivative_lt (by omega : fK.natDegree ≠ 0))
      by_cases hfa₀ : f.eval a₀ = 0
      · exact ⟨a₀, hfa₀, by rw [sub_self]; exact zero_mem _⟩
      · let π : 𝒪[K] := f.eval a₀
        have hπ_ne : π ≠ 0 := hfa₀
        have hπK_ne : (π : K) ≠ 0 := fun h0 ↦ hπ_ne (Subtype.ext h0)
        have hπ_lt : valuation K (π : K) < 1 :=
          lt_of_le_of_ne π.2 fun h1 ↦ IsLocalRing.notMem_maximalIdeal.mpr
            ((Valuation.integer.integers (valuation K)).isUnit_of_one' h1) ha₀
        obtain ⟨Q, hQ⟩ := dvd_comp_add_mul_X f a₀ π
        let P : Polynomial 𝒪[K] := Q + 1
        have hP : f.comp (C a₀ + C π * X) = C π * P := by
          rw [← sub_add_cancel (f.comp (C a₀ + C π * X)) (C π), hQ]; ring
        let PK : Polynomial K := P.map (algebraMap 𝒪[K] K)
        have hcoe (z : 𝒪[K]) : algebraMap 𝒪[K] K z = (z : K) := rfl
        have hPK : fK.comp (C (a₀ : K) + C (π : K) * X) = C (π : K) * PK := by
          simpa [fK, PK, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.map_X, hcoe] using
            congrArg (Polynomial.map (algebraMap 𝒪[K] K)) hP
        have hPK_sep : PK.Separable := by
          obtain ⟨u, v, huv⟩ := hfK_sep
          let φ : Polynomial K := C (a₀ : K) + C (π : K) * X
          refine ⟨u.comp φ * C (π : K), v.comp φ, ?_⟩
          have hcomp := congrArg (fun p ↦ p.comp φ) huv
          rw [add_comp, mul_comp, mul_comp, one_comp] at hcomp
          rw [derivative_eq_of_comp_eq hπK_ne hPK, ← hcomp, hPK]; ring
        have hP' : P.derivative = f.derivative.comp (C a₀ + C π * X) :=
          derivative_eq_of_comp_eq hπ_ne hP
        have hP'_unit (x : 𝒪[K]) : IsUnit (P.derivative.eval x) := by
          have hev : P.derivative.eval x = f.derivative.eval (a₀ + π * x) := by
            simp only [hP', eval_comp, eval_add, eval_mul, eval_C, eval_X]
          obtain ⟨r, hr⟩ := exists_eval_add_eq_taylor f.derivative a₀ (π * x)
          have hsub_mem : P.derivative.eval x - f.derivative.eval a₀ ∈
              IsLocalRing.maximalIdeal 𝒪[K] := by
            rw [hev, hr, show f.derivative.eval a₀ + f.derivative.derivative.eval a₀ * (π * x) +
                (π * x) ^ 2 * r - f.derivative.eval a₀ =
                π * (f.derivative.derivative.eval a₀ * x + π * x ^ 2 * r) by ring]
            exact Ideal.mul_mem_right _ _ ha₀
          refine IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
            IsLocalRing.notMem_maximalIdeal.mpr hu ?_
          rw [show f.derivative.eval a₀ =
            P.derivative.eval x - (P.derivative.eval x - f.derivative.eval a₀) by ring]
          exact (IsLocalRing.maximalIdeal 𝒪[K]).sub_mem hmem hsub_mem
        have hP_eval (x : 𝒪[K]) : π * P.eval x = f.eval (a₀ + π * x) := by
          simpa [eval_comp, eval_add, eval_mul, eval_C, eval_X] using (congrArg (eval x) hP).symm
        obtain ⟨u₀, hu₀⟩ := hu
        let x₁ : 𝒪[K] := -u₀⁻¹.val
        have hx₁_lt : valuation K (P.eval x₁).1 < 1 := by
          obtain ⟨r, hr⟩ := exists_eval_add_eq_taylor f a₀ (π * x₁)
          have hmul : π * P.eval x₁ = π * (π * (x₁ ^ 2 * r)) := by
            rw [hP_eval x₁, hr]
            have hcancel : f.derivative.eval a₀ * x₁ = -1 := by
              rw [← hu₀]; dsimp only [x₁]; rw [mul_neg, u₀.mul_inv]
            calc f.eval a₀ + f.derivative.eval a₀ * (π * x₁) + (π * x₁) ^ 2 * r
                = π + π * (f.derivative.eval a₀ * x₁) + π * (π * (x₁ ^ 2 * r)) := by ring
              _ = π * (π * (x₁ ^ 2 * r)) := by rw [hcancel]; ring
          rw [mul_left_cancel₀ hπ_ne hmul]
          change valuation K ((π : K) * ((x₁ ^ 2 * r : 𝒪[K]) : K)) < 1; rw [map_mul]
          exact ((mul_le_mul_right (x₁ ^ 2 * r).2 _).trans_eq (mul_one _)).trans_lt hπ_lt
        obtain ⟨x, hx_min⟩ := h PK hPK_sep
        have hx_min' (y : 𝒪[K]) : valuation K (P.eval x).1 ≤ valuation K (P.eval y).1 := by
          have hev (z : 𝒪[K]) : PK.eval (z : K) = (P.eval z).1 := by
            simpa only [PK, hcoe] using
              eval_map_apply (f := algebraMap 𝒪[K] K) (p := P) (x := z)
          simpa only [hev] using hx_min y
        have hx_lt : valuation K (P.eval x).1 < 1 := (hx_min' x₁).trans_lt hx₁_lt
        have hPx0 : P.eval x = 0 := by
          by_contra hPx_ne
          obtain ⟨ux, hux⟩ := hP'_unit x
          let t : 𝒪[K] := -(P.eval x) * ux⁻¹.val
          have ht_val : valuation K (t : K) = valuation K (P.eval x).1 := by
            have hu1 : valuation K (ux⁻¹.val : K) = 1 :=
              (Valuation.integer.integers (valuation K)).one_of_isUnit ux⁻¹.isUnit
            change valuation K (-(P.eval x).1 * (ux⁻¹.val : K)) = _
            rw [map_mul, Valuation.map_neg, hu1, mul_one]
          have ht_lt : valuation K (t : K) < 1 := ht_val.symm ▸ hx_lt
          have ht_ne : valuation K (t : K) ≠ 0 := by
            rw [ht_val]
            exact (Valuation.zero_iff (valuation K)).not.mpr fun h0 ↦ hPx_ne (Subtype.ext h0)
          obtain ⟨r, hr⟩ := exists_eval_add_eq_taylor P x t
          have hlin : P.eval x + P.derivative.eval x * t = 0 := by
            rw [← hux]; dsimp only [t]
            rw [show P.eval x + (ux : 𝒪[K]) * (-(P.eval x) * ux⁻¹.val) =
              P.eval x - P.eval x * ((ux : 𝒪[K]) * ux⁻¹.val) by ring,
              ux.mul_inv, mul_one, sub_self]
          rw [hlin, zero_add] at hr
          have hlt_step : valuation K (P.eval (x + t)).1 < valuation K (P.eval x).1 := by
            rw [hr, show (t ^ 2 * r).1 = (t : K) * (t : K) * (r : K) by rw [sq]; rfl,
              map_mul, map_mul]
            exact (((mul_le_mul_right r.2 _).trans_eq (mul_one _)).trans_lt
              ((lt_of_le_of_ne (mul_le_mul_right ht_lt.le _) fun e ↦
                ht_lt.ne (mul_left_cancel₀ ht_ne e)).trans_eq (mul_one _))).trans_eq ht_val
          exact not_lt_of_ge (hx_min' (x + t)) hlt_step
        exact ⟨a₀ + π * x, by rw [IsRoot.def, ← hP_eval x, hPx0, mul_zero],
          by rw [add_sub_cancel_left]; exact Ideal.mul_mem_right x _ ha₀⟩
    · have hnot_unit : ¬ IsUnit fK := fun huK ↦ by
        obtain ⟨g, hg⟩ := huK.exists_right_inv
        have h0 : (fK * g).natDegree = 0 := by rw [hg, natDegree_one]
        rw [natDegree_mul hfK_monic.ne_zero
          (right_ne_zero_of_mul (by rw [hg]; exact one_ne_zero))] at h0; omega
      have hfac : ∃ g₁ g₂ : Polynomial K, fK = g₁ * g₂ ∧ ¬ IsUnit g₁ ∧ ¬ IsUnit g₂ := by
        by_contra hno; apply hirr; refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
        by_contra hboth
        exact hno ⟨a, b, hab, fun ha ↦ hboth (Or.inl ha), fun hb ↦ hboth (Or.inr hb)⟩
      obtain ⟨g₁, g₂, hfK_eq, hg₁_nu, hg₂_nu⟩ := hfac
      have hg₁_ne : g₁ ≠ 0 := left_ne_zero_of_mul (hfK_eq ▸ hfK_monic.ne_zero)
      have hg₂_ne : g₂ ≠ 0 := right_ne_zero_of_mul (hfK_eq ▸ hfK_monic.ne_zero)
      obtain ⟨G₁, hG₁⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hf ⟨g₂, hfK_eq⟩
      obtain ⟨G₂, hG₂⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hf ⟨g₁, mul_comm g₁ g₂ ▸ hfK_eq⟩
      have hlc : g₁.leadingCoeff * g₂.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hfK_eq, hfK_monic.leadingCoeff]
      have hprod : f = G₁ * G₂ := by
        apply Polynomial.map_injective (algebraMap 𝒪[K] K) (IsFractionRing.injective 𝒪[K] K)
        rw [Polynomial.map_mul]; change fK = _
        rw [hfK_eq, ← hG₁, ← hG₂, mul_assoc, mul_left_comm (C g₁.leadingCoeff), ← mul_assoc,
          ← C_mul, hlc, C_1, mul_one]
      have hmonic_of {G : Polynomial 𝒪[K]} {g : Polynomial K} (hg : g ≠ 0)
          (hG : G.map (algebraMap 𝒪[K] K) * C g.leadingCoeff = g) : G.Monic := by
        have h1 : (G.map (algebraMap 𝒪[K] K)).leadingCoeff * g.leadingCoeff = g.leadingCoeff := by
          conv_lhs => rw [← leadingCoeff_C g.leadingCoeff, ← leadingCoeff_mul, hG]
        have h2 := mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hg) (h1.trans (one_mul _).symm)
        rw [leadingCoeff_map_of_injective (IsFractionRing.injective 𝒪[K] K)] at h2
        exact (IsFractionRing.injective 𝒪[K] K) (h2.trans (map_one _).symm)
      have hG₁_monic : G₁.Monic := hmonic_of hg₁_ne hG₁
      have hG₂_monic : G₂.Monic := hmonic_of hg₂_ne hG₂
      have hdeg_pos_of {G : Polynomial 𝒪[K]} {g : Polynomial K} (hg : g ≠ 0) (hnu : ¬ IsUnit g)
          (hG : G.map (algebraMap 𝒪[K] K) * C g.leadingCoeff = g) : 0 < G.natDegree := by
        have hg_pos : 0 < g.natDegree := by
          by_contra h0; have hC := eq_C_of_natDegree_eq_zero (by omega : g.natDegree = 0)
          have hc0 : g.coeff 0 ≠ 0 := fun h0' ↦ hg (by rw [hC, h0', map_zero])
          exact hnu (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
        have hd : g.natDegree = G.natDegree := by
          rw [← hG, natDegree_mul (left_ne_zero_of_mul (hG ▸ hg))
            (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hg)), natDegree_C, add_zero,
            natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K)]
        omega
      have hG₁_pos : 0 < G₁.natDegree := hdeg_pos_of hg₁_ne hg₁_nu hG₁
      have hG₂_pos : 0 < G₂.natDegree := hdeg_pos_of hg₂_ne hg₂_nu hG₂
      have hdeg_sum : G₁.natDegree + G₂.natDegree = n := by
        rw [← natDegree_mul hG₁_monic.ne_zero hG₂_monic.ne_zero, ← hprod, hdeg]
      have hstep : ∀ (P Q : Polynomial 𝒪[K]), f = P * Q → P.Monic → P.natDegree < n →
          P.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] →
          ∃ a : 𝒪[K], f.IsRoot a ∧ a - a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
        intro P Q hPQ hP_monic hP_lt hP_mem
        have hP'_unit : IsUnit (P.derivative.eval a₀) := by
          refine isUnit_of_mul_isUnit_left (y := Q.eval a₀)
            (IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦
              IsLocalRing.notMem_maximalIdeal.mpr hu ?_)
          rw [hPQ, derivative_mul, eval_add, eval_mul, eval_mul]
          exact (IsLocalRing.maximalIdeal 𝒪[K]).add_mem hmem (Ideal.mul_mem_right _ _ hP_mem)
        obtain ⟨a, ha_root, ha_sub⟩ := ih P.natDegree hP_lt P rfl hP_monic a₀ hP_mem hP'_unit
        exact ⟨a, by rw [IsRoot.def, hPQ, eval_mul, IsRoot.def.mp ha_root, zero_mul], ha_sub⟩
      have hmul_mem : G₁.eval a₀ * G₂.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
        rw [← eval_mul, ← hprod]; exact ha₀
      rcases (IsLocalRing.maximalIdeal.isMaximal 𝒪[K]).isPrime.mem_or_mem hmul_mem with h1 | h2
      · exact hstep G₁ G₂ hprod hG₁_monic (by omega) h1
      · exact hstep G₂ G₁ (mul_comm G₁ G₂ ▸ hprod) hG₂_monic (by omega) h2

/-! ### Kuhlmann, §14.11, Corollary 14.43 -/

/-- **Kuhlmann, §14.11, Corollary 14.43** (henselianity): every extremal valued field is
henselian. -/
theorem IsExtremal.isHenselian {K : Type u} [Field K] [ValuativeRel K]
    (h : IsExtremal K) : IsHenselian K :=
  isHenselian_of_forall_separable_isOExtremalPoly fun f _ ↦ h.isOExtremalPoly f

/-- **Kuhlmann, §14.11, Corollary 14.43** (algebraic maximality): every extremal valued field is
algebraically maximal. -/
theorem IsExtremal.isAlgebraicallyMaximal {K : Type u} [Field K] [ValuativeRel K]
    (h : IsExtremal K) : haveI := h.isHenselian; IsAlgebraicallyMaximal K := by
  have := h.isHenselian
  exact isAlgebraicallyMaximal_iff_forall_isOExtremalPoly.mpr h.isOExtremalPoly

end ValuativeRel
