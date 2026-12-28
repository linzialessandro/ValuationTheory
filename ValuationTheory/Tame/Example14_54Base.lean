/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_11
public import ValuationTheory.Tame.SphericalImpliesMaximal
public import ValuationTheory.Tame.PthPowers
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Example 14.54: base field with infinite degree of inseparability and maximal Laurent series

First part of **Kuhlmann, *Valuation Theory*, §14.14, Example 14.54** (p. 389):

* `example14_54CoeffField p` is the field `𝔽_p(t_i | i ∈ ℕ)`, realized as
  `FractionRing (MvPolynomial ℕ (ZMod p))`, of characteristic `p`.
* `linearIndependent_example14_54Var` and `not_finiteDimensional_pthPowers_example14_54CoeffField`
  show that `{t_i | i ∈ ℕ}` is linearly independent over `k^p`, so `[k : k^p]` is infinite.
* `isSphericallyComplete_laurentSeries` and `isMaximalField_laurentSeries` show that for any
  field `k`, the complete discretely valued Laurent series field `k((t))` is spherically
  complete and hence maximally valued (`IsMaximalField (LaurentSeries k)`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Example 14.54 (p. 389).
-/

@[expose] public section

open scoped ValuativeRel WithZero LaurentSeries

universe u

namespace ValuativeRel

section BaseField

/-- The field `k = 𝔽_p(t_i | i ∈ ℕ)`, realized as the fraction field of
`MvPolynomial ℕ (ZMod p)` (Kuhlmann, §14.14, Example 14.54, p. 389). -/
abbrev example14_54CoeffField (p : ℕ) [Fact p.Prime] : Type :=
  FractionRing (MvPolynomial ℕ (ZMod p))

/-- `example14_54CoeffField p` has characteristic `p`. -/
instance instCharPExample14_54CoeffField (p : ℕ) [Fact p.Prime] :
    CharP (example14_54CoeffField p) p := by
  have h1 : CharP (MvPolynomial ℕ (ZMod p)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective ℕ (ZMod p)) p
  exact charP_of_injective_algebraMap
    (IsFractionRing.injective (MvPolynomial ℕ (ZMod p)) (example14_54CoeffField p)) p

/-- The `i`-th indeterminate `t_i ∈ 𝔽_p(t_i | i ∈ ℕ)`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
noncomputable def example14_54Var (p : ℕ) [Fact p.Prime] (i : ℕ) : example14_54CoeffField p :=
  algebraMap (MvPolynomial ℕ (ZMod p)) (example14_54CoeffField p) (MvPolynomial.X i)

private lemma example14_54_dvd_of_coeff_pow_ne_zero (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial ℕ (ZMod p)) (m : ℕ →₀ ℕ) :
    (f ^ p).coeff m ≠ 0 → ∀ j : ℕ, p ∣ m j := by
  have : CharP (MvPolynomial ℕ (ZMod p)) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective ℕ (ZMod p)) p
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    intro hm j
    rw [MvPolynomial.monomial_pow, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with h
    · rw [← h]
      exact ⟨d j, by simp⟩
    · exact (hm rfl).elim
  | add f g hf hg =>
    intro hm j
    have hm' : (f ^ p).coeff m + (g ^ p).coeff m ≠ 0 := by
      simpa [add_pow_char] using hm
    by_cases h1 : (f ^ p).coeff m = 0
    · rw [h1, zero_add] at hm'
      exact hg hm' j
    · exact hf h1 j

/-- The indeterminates `t_i` (`i ∈ ℕ`) are linearly independent over `k^p`
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem linearIndependent_example14_54Var (p : ℕ) [Fact p.Prime] :
    LinearIndependent (pthPowers (example14_54CoeffField p) p) (example14_54Var p) := by
  classical
  let R := MvPolynomial ℕ (ZMod p)
  let K := example14_54CoeffField p
  rw [linearIndependent_iff']
  intro s c hc i₀ hi₀
  choose a ha using fun i ↦ mem_pthPowers.mp (c i).2
  choose num den hden hfrac using fun i ↦ IsFractionRing.div_surjective R (a i)
  let D : R := ∏ j ∈ s, den j
  let q : ℕ → MvPolynomial ℕ (ZMod p) := fun i ↦ num i * ∏ j ∈ s.erase i, den j
  have hDq : ∀ i ∈ s, a i * algebraMap R K D = algebraMap R K (q i) := by
    intro i hi
    have hD_eq : D = den i * ∏ j ∈ s.erase i, den j := (Finset.mul_prod_erase s den hi).symm
    have hden_map : algebraMap R K (den i) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden i)
    rw [← hfrac i, hD_eq, map_mul, ← mul_assoc, div_mul_cancel₀ _ hden_map, map_mul]
  have hsumK : algebraMap R K (∑ i ∈ s, q i ^ p * MvPolynomial.X i) = 0 := by
    have h0 : (∑ i ∈ s, c i • example14_54Var p i) * algebraMap R K D ^ p = 0 := by
      rw [hc, zero_mul]
    rw [Finset.sum_mul] at h0
    rw [map_sum, ← h0]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_mul, map_pow, ← hDq i hi, mul_pow, ha i]
    change (c i : K) * algebraMap R K D ^ p * example14_54Var p i =
      (c i : K) * example14_54Var p i * algebraMap R K D ^ p
    ring
  have hsumR : (∑ i ∈ s, q i ^ p * MvPolynomial.X i : MvPolynomial ℕ (ZMod p)) = 0 :=
    IsFractionRing.injective R K (by rw [hsumK, map_zero])
  have hqp : q i₀ ^ p = 0 := by
    rw [MvPolynomial.eq_zero_iff]
    intro m
    by_cases hm : ∀ j : ℕ, p ∣ m j
    · have hcoeff :
          ((∑ i ∈ s, q i ^ p * MvPolynomial.X i : MvPolynomial ℕ (ZMod p)).coeff
            (m + Finsupp.single i₀ 1)) = 0 := by
        simp [hsumR]
      rw [MvPolynomial.coeff_sum] at hcoeff
      have hsingle :
          ∑ i ∈ s, (q i ^ p * MvPolynomial.X i).coeff (m + Finsupp.single i₀ 1) =
            (q i₀ ^ p * MvPolynomial.X i₀).coeff (m + Finsupp.single i₀ 1) := by
        refine Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ (h hi₀).elim)
        rw [MvPolynomial.coeff_mul_X']
        split_ifs with hsupp
        · by_contra hne
          have hdvd := example14_54_dvd_of_coeff_pow_ne_zero p (q i) _ hne i₀
          have hval :
              (m + Finsupp.single i₀ 1 - Finsupp.single i 1 : ℕ →₀ ℕ) i₀ =
                m i₀ + 1 := by
            simp [hi]
          rw [hval] at hdvd
          exact (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right (hm i₀)).mp hdvd)
        · rfl
      rw [hsingle, MvPolynomial.coeff_mul_X] at hcoeff
      exact hcoeff
    · by_contra hne
      exact hm (example14_54_dvd_of_coeff_pow_ne_zero p (q i₀) m hne)
  have hq0 : q i₀ = 0 := eq_zero_of_pow_eq_zero hqp
  have hprod_ne : (∏ j ∈ s.erase i₀, den j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ nonZeroDivisors.ne_zero (hden j)
  have hnum0 : num i₀ = 0 := (mul_eq_zero.mp hq0).resolve_right hprod_ne
  have ha0 : a i₀ = 0 := by
    rw [← hfrac i₀, hnum0, map_zero, zero_div]
  apply Subtype.ext
  rw [← ha i₀, ha0, zero_pow (Fact.out : p.Prime).ne_zero]
  rfl

/-- `example14_54CoeffField p = 𝔽_p(t_i | i ∈ ℕ)` has infinite degree of inseparability
`[k : k^p]` (Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem not_finiteDimensional_pthPowers_example14_54CoeffField (p : ℕ) [Fact p.Prime] :
    ¬ FiniteDimensional (pthPowers (example14_54CoeffField p) p) (example14_54CoeffField p) :=
  fun _ ↦
  (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
    (linearIndependent_example14_54Var p).finite

end BaseField

section MaximalLaurent

/-- For any field `k`, the complete discretely valued field `k((t))` is spherically complete
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isSphericallyComplete_laurentSeries (k : Type u) [Field k] :
    letI := laurentSeriesValuativeRel k
    IsSphericallyComplete (K := LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  have := laurentSeriesValuation_compatible k
  let v : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  intro c γ _ hnest
  have hmem : ∀ a b r : LaurentSeries k, a ∈ closedBall b r ↔ v (a - b) ≤ v r :=
    fun _ _ _ ↦ Valuation.vle_iff_le (v := v)
  have hself : ∀ i, c i ∈ closedBall (c i) (γ i) := fun i ↦ by
    rw [hmem, sub_self, map_zero]
    exact zero_le
  have hsub : ∀ {i j}, v (γ i) ≤ v (γ j) →
      closedBall (c i) (γ i) ⊆ closedBall (c j) (γ j) := by
    intro i j hij
    rcases hnest i j with h | h
    · exact h
    · intro x hx
      have hcj : v (c j - c i) ≤ v (γ i) := (hmem _ _ _).mp (h (hself j))
      have hxi : v (x - c i) ≤ v (γ i) := (hmem _ _ _).mp hx
      rw [hmem, show x - c j = (x - c i) - (c j - c i) by ring]
      exact (v.map_sub _ _).trans ((max_le hxi hcj).trans hij)
  by_cases hmin : ∃ i₀, ∀ j, v (γ i₀) ≤ v (γ j)
  · obtain ⟨i₀, hi₀⟩ := hmin
    exact ⟨c i₀, Set.mem_iInter.mpr fun j ↦ hsub (hi₀ j) (hself i₀)⟩
  · have hdec : ∀ i, ∃ j, v (γ j) < v (γ i) := by
      intro i
      by_contra h
      exact hmin ⟨i, fun j ↦ not_lt.mp fun hlt ↦ h ⟨j, hlt⟩⟩
    choose next hnext using hdec
    let idx : ℕ → LaurentSeries k := fun n ↦ next^[n] 0
    have hv_ne : ∀ i, v (γ i) ≠ 0 := fun i ↦ (zero_le.trans_lt (hnext i)).ne'
    have hstep : ∀ n, v (γ (idx (n + 1))) < v (γ (idx n)) := fun n ↦ by
      simpa [idx, Function.iterate_succ_apply'] using hnext (idx n)
    have hanti : Antitone (fun n ↦ v (γ (idx n))) :=
      antitone_nat_of_succ_le fun n ↦ (hstep n).le
    have hlog : ∀ n : ℕ,
        WithZero.log (v (γ (idx n))) ≤ WithZero.log (v (γ (idx 0))) - (n : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have hlt : WithZero.log (v (γ (idx (n + 1)))) < WithZero.log (v (γ (idx n))) :=
          (WithZero.log_lt_log (hv_ne _) (hv_ne _)).mpr (hstep n)
        simp only [Nat.cast_add, Nat.cast_one]
        omega
    have hsmall : ∀ ε : ℤᵐ⁰, ε ≠ 0 → ∃ N : ℕ, v (γ (idx N)) < ε := by
      intro ε hε
      let N : ℕ := (WithZero.log (v (γ (idx 0))) - WithZero.log ε + 1).toNat
      refine ⟨N, (WithZero.log_lt_log (hv_ne _) hε).mp ?_⟩
      have h1 := hlog N
      have h2 : WithZero.log (v (γ (idx 0))) - WithZero.log ε + 1 ≤ (N : ℤ) :=
        Int.self_le_toNat _
      omega
    let u : ℕ → LaurentSeries k := fun n ↦ c (idx n)
    have hu : CauchySeq u := by
      change Cauchy (Filter.map u Filter.atTop)
      rw [Valued.cauchy_iff (Γ₀ := ℤᵐ⁰)]
      refine ⟨inferInstance, fun δ ↦ ?_⟩
      have hδ : MonoidWithZeroHom.ValueGroup₀.embedding δ.1 ≠ (0 : ℤᵐ⁰) := by simp
      obtain ⟨N, hN⟩ := hsmall _ hδ
      refine ⟨u '' Set.Ici N, Filter.image_mem_map (Filter.Ici_mem_atTop N), ?_⟩
      rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
      rw [Valuation.restrict_lt_iff_lt_embedding]
      have hum : v (u m - c (idx N)) ≤ v (γ (idx N)) :=
        (hmem _ _ _).mp (hsub (hanti hm) (hself (idx m)))
      have hun : v (u n - c (idx N)) ≤ v (γ (idx N)) :=
        (hmem _ _ _).mp (hsub (hanti hn) (hself (idx n)))
      rw [show u n - u m = (u n - c (idx N)) - (u m - c (idx N)) by ring]
      exact (v.map_sub _ _).trans_lt ((max_le hun hum).trans_lt hN)
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu
    refine ⟨x, Set.mem_iInter.mpr fun j ↦ ?_⟩
    obtain ⟨N, hN⟩ := hsmall (v (γ j)) (hv_ne j)
    have hnhds : { y : LaurentSeries k | v (y - x) < v (γ j) } ∈ nhds x := by
      rw [Valued.mem_nhds (Γ₀ := ℤᵐ⁰)]
      have hγj : v.restrict (γ j) ≠ 0 := fun h0 ↦ hv_ne j (v.restrict_eq_zero_iff.mp h0)
      refine ⟨Units.mk0 (v.restrict (γ j)) hγj, fun y hy ↦ ?_⟩
      exact v.restrict_lt_iff.mp hy
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hx.eventually hnhds)
    let m := max N M
    have hxm : v (x - u m) ≤ v (γ j) := by
      rw [Valuation.map_sub_swap]
      exact (hM m (le_max_right N M)).le
    have hmc : v (u m - c j) ≤ v (γ j) :=
      (hmem _ _ _).mp (hsub ((hanti (le_max_left N M)).trans hN.le) (hself (idx m)))
    rw [hmem, show x - c j = (x - u m) + (u m - c j) by ring]
    exact v.map_add_le hxm hmc

/-- For any field `k`, the complete discretely valued field `k((t))` is maximally valued
(Kuhlmann, §14.14, Example 14.54, p. 389). -/
theorem isMaximalField_laurentSeries (k : Type u) [Field k] :
    letI := laurentSeriesValuativeRel k
    IsMaximalField (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  exact (isSphericallyComplete_laurentSeries k).isMaximalField

end MaximalLaurent

end ValuativeRel
