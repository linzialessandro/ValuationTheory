/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_13

/-!
# Example 14.13 (continued): completion-type approximation and zero distance

Continuation of **Kuhlmann, *Valuation Theory*, §14.2, Example 14.13** (from
`ValuationTheory/Tame/Example14_13.lean`): for any root `a ∈ AlgebraicClosure (𝔽_p(t))` of
`X^p - X - t` with `v_t(a) < 1` (additive `> 0`) under an extension `w` of `v_t` to
`AlgebraicClosure (𝔽_p(t))`:

* `artinSchreier_ratFunc_X_approx_pow_sub`, `valuation_artinSchreier_ratFunc_X_approx`: the
  partial sums `b_i = a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)` (`a + t + t^p + … + t^{p^i}`)
  satisfy `b_i ^ p - b_i = t ^ (p ^ (i + 1))` and `v_t(b_i) = v_t(t) ^ (p ^ (i + 1))`.
  (Note: Kuhlmann p. 365 writes `b_i^p - b_i - t^{p^i} = 0` and `v_t(b_i) = p^i v_t(t)` for
  `b_i = a + t + … + t^{p^i}`, whereas expanding `(b_i - t - … - t^{p^i})^p` yields `t^{p^{i+1}}`
  and `p^{i+1} v_t(t)`; cofinality in `ℤ v_t(t)` is unaffected.)
* `exists_valuation_sub_lt_of_artinSchreier_ratFunc_X`: the values `v_t(a - c)` (`c ∈ 𝔽_p(t)`)
  are cofinal in `v_t(𝔽_p(t))` (arbitrary closeness to `𝔽_p(t)`, i.e., `a` lies in the
  completion).
* `distance_eq_Iic_zero_of_forall_valuation_sub_lt`,
  `distance_artinSchreier_ratFunc_X_eq_Iic_zero`: `distance (K := RatFunc (ZMod p)) a =
  LowerSet.Iic 0` (the Dedekind cut at multiplicative `0`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Example 14.13 (p. 365).
-/

@[expose] public section

open scoped IntermediateField ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

private theorem pow_lt_one_of_lt_one {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x : G} (hx : x < 1) {n : ℕ} (hn : 0 < n) : x ^ n < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_pow hn.ne']; exact zero_lt_one
  · have hxpos : 0 < x := lt_of_le_of_ne zero_le hx0.symm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ]
      exact ((mul_lt_mul_of_pos_right (ih (Nat.succ_pos k)) hxpos).trans_eq (one_mul x)).trans hx

/-- **Kuhlmann, §14.2, Example 14.13**: for `a^p - a = t` and
`b_i = a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)` (`a + t + t^p + … + t^{p^i}`), we have
`b_i ^ p - b_i = t ^ (p ^ (i + 1))`. (Kuhlmann p. 365 writes `b_i^p - b_i - t^{p^i} = 0` for
`b_i = a + t + … + t^{p^i}`, whereas expanding `(b_i - t - … - t^{p^i})^p` yields `t^{p^{i+1}}`;
cofinality in `ℤ v_t(t)` is unaffected.) -/
theorem artinSchreier_ratFunc_X_approx_pow_sub (p : ℕ) [Fact p.Prime]
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X)
    (i : ℕ) :
    let t := algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X
    (a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)) ^ p -
      (a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)) = t ^ (p ^ (i + 1)) := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  intro t; have ht : a ^ p - a = t := ha
  induction i with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, pow_zero, pow_one, add_pow_char]
    linear_combination ht
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc, add_pow_char, ← pow_mul, ← pow_succ]
    linear_combination ih

/-- **Kuhlmann, §14.2, Example 14.13**: for `a^p - a = t` with `v_t(a) < 1` (additive `> 0`), the
partial sums `b_i = a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)` satisfy
`v_t(b_i) = v_t(t) ^ (p ^ (i + 1))`. (Kuhlmann p. 365 writes `v_t(b_i) = p^i v_t(t)` for
`b_i = a + t + … + t^{p^i}`, whereas expanding `(b_i - t - … - t^{p^i})^p` yields `t^{p^{i+1}}`
and `p^{i+1} v_t(t)`; cofinality in `ℤ v_t(t)` is unaffected.) -/
theorem valuation_artinSchreier_ratFunc_X_approx (p : ℕ) [hp : Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X)
    (hva : letI := w.1; valuation (AlgebraicClosure (RatFunc (ZMod p))) a < 1)
    (i : ℕ) :
    letI := w.1
    let t := algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X
    valuation (AlgebraicClosure (RatFunc (ZMod p)))
      (a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)) =
      valuation (AlgebraicClosure (RatFunc (ZMod p))) t ^ (p ^ (i + 1)) := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K; let := w.1
  dsimp only
  set t : Kbar := algebraMap K Kbar RatFunc.X
  set b : Kbar := a + ∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)
  have hvt : valuation Kbar t < 1 := valuation_ratFunc_X_lt_one_algClosure p w
  have hsum_lt : valuation Kbar (∑ k ∈ Finset.range (i + 1), t ^ (p ^ k)) < 1 := by
    refine Finset.induction_on (Finset.range (i + 1)) (by simp) fun k s hk ih ↦ ?_
    rw [Finset.sum_insert hk]
    exact lt_of_le_of_lt ((valuation Kbar).map_add _ _)
      (max_lt (by rw [map_pow]; exact pow_lt_one_of_lt_one hvt (pow_pos hp.out.pos k)) ih)
  have hvb : valuation Kbar b < 1 :=
    lt_of_le_of_lt ((valuation Kbar).map_add _ _) (max_lt hva hsum_lt)
  have hb_as : b ^ p - b = t ^ (p ^ (i + 1)) := artinSchreier_ratFunc_X_approx_pow_sub p ha i
  have hval_eq : valuation Kbar (b ^ p - b) = valuation Kbar b := by
    rcases eq_or_ne (valuation Kbar b) 0 with h0 | hne
    · have hb0 : b = 0 := (Valuation.zero_iff _).mp h0; simp [hb0, zero_pow hp.out.ne_zero]
    · have hbp : valuation Kbar (b ^ p) < valuation Kbar b := by
        rw [map_pow]
        exact (pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr hne) hvb hp.out.one_lt).trans_eq
          (pow_one _)
      rw [← Valuation.map_neg (valuation Kbar), neg_sub]
      exact Valuation.map_sub_eq_of_lt_left (valuation Kbar) hbp
  rw [← hval_eq, hb_as, map_pow]

/-- **Kuhlmann, §14.2, Example 14.13**: for `a^p - a = t` with `v_t(a) < 1`, the values
`v_t(a - c)` (`c ∈ 𝔽_p(t)`) are cofinal in `v_t(𝔽_p(t))` (arbitrary closeness to `𝔽_p(t)`,
i.e., `a` lies in the completion). -/
theorem exists_valuation_sub_lt_of_artinSchreier_ratFunc_X (p : ℕ) [hp : Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X)
    (hva : letI := w.1; valuation (AlgebraicClosure (RatFunc (ZMod p))) a < 1)
    (γ : letI := ratFuncValuativeRel (ZMod p); (ValueGroupWithZero (RatFunc (ZMod p)))ˣ) :
    letI := ratFuncValuativeRel (ZMod p); letI := w.1
    haveI : ValuativeExtension (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) := w.2
    ∃ c : RatFunc (ZMod p),
      valuation (AlgebraicClosure (RatFunc (ZMod p)))
        (a - algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) c) <
        ValuativeExtension.mapValueGroupWithZero (RatFunc (ZMod p))
          (AlgebraicClosure (RatFunc (ZMod p)))
          (γ : ValueGroupWithZero (RatFunc (ZMod p))) := by
  let K := RatFunc (ZMod p); let Kbar := AlgebraicClosure K
  let := ratFuncValuativeRel (ZMod p); have := ratFuncValuation_compatible (ZMod p)
  let := w.1; have : ValuativeExtension K Kbar := w.2
  obtain ⟨x, hx⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff (valuation K)).mp (by rw [hx]; exact γ.ne_zero)
  have hvx0 : (Valued.v : Valuation K ℤᵐ⁰) x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
  let m : ℕ := (- WithZero.log ((Valued.v : Valuation K ℤᵐ⁰) x)).toNat
  have hm : - WithZero.log ((Valued.v : Valuation K ℤᵐ⁰) x) ≤ (m : ℤ) := Int.self_le_toNat _
  have hm_lt : m < p ^ (m + 1) :=
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le m)).trans
      (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m))
  have hv_lt : valuation K (RatFunc.X ^ (p ^ (m + 1))) < valuation K x := by
    rw [← not_le, ← Valuation.vle_iff_le (v := valuation K),
      Valuation.vle_iff_le (v := (Valued.v : Valuation K ℤᵐ⁰)), not_le,
      valued_ratFunc_X_pow (ZMod p) (p ^ (m + 1)), ← WithZero.exp_log hvx0]
    exact WithZero.exp_lt_exp.mpr (by omega)
  refine ⟨- ∑ k ∈ Finset.range (m + 1), (RatFunc.X : K) ^ (p ^ k), ?_⟩
  have hsub :
      a - algebraMap K Kbar (- ∑ k ∈ Finset.range (m + 1), (RatFunc.X : K) ^ (p ^ k)) =
        a + ∑ k ∈ Finset.range (m + 1), (algebraMap K Kbar RatFunc.X) ^ (p ^ k) := by
    rw [map_neg, sub_neg_eq_add, map_sum]; simp only [map_pow]
  rw [hsub, valuation_artinSchreier_ratFunc_X_approx p w ha hva m,
    ← map_pow (valuation Kbar), ← map_pow (algebraMap K Kbar),
    ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Kbar), ← hx]
  exact ValuativeExtension.mapValueGroupWithZero_strictMono hv_lt

/-- If `a ∈ AlgebraicClosure K` can be approximated arbitrarily closely by elements of `K`
(for every nonzero value `γ` of `K`, there exists `c ∈ K` with `v(a - c) < γ`), then
`distance (K := K) a = LowerSet.Iic 0` (the Dedekind cut at multiplicative `0`).
(Kuhlmann, Example 14.13) -/
theorem distance_eq_Iic_zero_of_forall_valuation_sub_lt {K : Type u} [Field K] [ValuativeRel K]
    (w : extensions K (AlgebraicClosure K)) {a : AlgebraicClosure K}
    (h : ∀ γ : (ValueGroupWithZero K)ˣ, ∃ c : K,
      letI := w.1; haveI : ValuativeExtension K (AlgebraicClosure K) := w.2
      valuation (AlgebraicClosure K) (a - algebraMap K (AlgebraicClosure K) c) <
        ValuativeExtension.mapValueGroupWithZero K (AlgebraicClosure K)
          (γ : ValueGroupWithZero K)) :
    letI := w.1
    distance (K := K) a = LowerSet.Iic 0 := by
  let Kbar := AlgebraicClosure K
  let := w.1; have : ValuativeExtension K Kbar := w.2
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨?_, ?_⟩).symm
  · rintro _ ⟨_, rfl⟩; exact zero_le
  · intro γ hγ; by_contra hγ_pos; push Not at hγ_pos
    rcases le_or_gt 1 γ with hge1 | hlt1
    · obtain ⟨c, hc⟩ := h 1; rw [Units.val_one, map_one] at hc
      exact not_lt_of_ge (hge1.trans (hγ ⟨c, rfl⟩)) hc
    · obtain ⟨z, rfl⟩ := valuation_surjective (K := Kbar) γ
      let E : IntermediateField K Kbar := K⟮z⟯
      have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral
      let := ValuativeRel.comap (algebraMap E Kbar)
      have : ValuativeExtension K E := ValuativeExtension.valuativeExtension_of_intermediateField E
      have : ValuativeExtension E Kbar := ValuativeExtension.of_comap E _
      let zE : E := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
      have hzE0 : zE ≠ 0 := by
        intro h0; have hz0 : z = 0 := congrArg Subtype.val h0
        rw [hz0, map_zero] at hγ_pos; exact lt_irrefl 0 hγ_pos
      let u : (ValueGroupWithZero E)ˣ :=
        Units.mk0 (valuation E zE) ((Valuation.ne_zero_iff _).mpr hzE0)
      let q : ValuativeExtension.valueGroupQuotient K E := QuotientGroup.mk u
      have : Finite (ValuativeExtension.valueGroupQuotient K E) :=
        ValuativeExtension.finite_valueGroup_quotient (K := K) (L := E)
      let n : ℕ := orderOf q; have hqn : q ^ n = 1 := pow_orderOf_eq_one q
      have hn_pos : 0 < n := orderOf_pos q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqn
      obtain ⟨δ, hδ⟩ := hqn; obtain ⟨x, hx⟩ := valuation_surjective (K := K) δ.1
      have hδ_eq : ValuativeExtension.mapValueGroupWithZero K Kbar (δ : ValueGroupWithZero K) =
          valuation Kbar z ^ n := by
        have h1 : valuation E (algebraMap K E x) = valuation E zE ^ n := by
          rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := E), hx]
          have hδ' := congrArg Units.val hδ; rwa [Units.val_pow_eq_pow_val] at hδ'
        have h2 := congrArg (ValuativeExtension.mapValueGroupWithZero E Kbar) h1
        rw [ValuativeExtension.mapValueGroupWithZero_valuation (A := E) (B := Kbar),
          ← IsScalarTower.algebraMap_apply K E Kbar, map_pow,
          ValuativeExtension.mapValueGroupWithZero_valuation (A := E) (B := Kbar)] at h2
        rw [← hx, ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Kbar), h2]; rfl
      have hpow_le : valuation Kbar z ^ n ≤ valuation Kbar z := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [hk, pow_succ]
        simpa [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le hlt1.le) zero_le
      obtain ⟨c, hc⟩ := h δ; rw [hδ_eq] at hc
      exact not_lt_of_ge (hγ ⟨c, rfl⟩) (hc.trans_le hpow_le)

/-- **Kuhlmann, §14.2, Example 14.13**: for `a^p - a = t` with `v_t(a) < 1`, the distance from
`a` to `𝔽_p(t)` is the Dedekind cut at multiplicative `0` (`distance a = LowerSet.Iic 0`). -/
theorem distance_artinSchreier_ratFunc_X_eq_Iic_zero (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    {a : AlgebraicClosure (RatFunc (ZMod p))}
    (ha : a ^ p - a =
      algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X)
    (hva : letI := w.1; valuation (AlgebraicClosure (RatFunc (ZMod p))) a < 1) :
    letI := w.1
    distance (K := RatFunc (ZMod p)) a = LowerSet.Iic 0 := by
  let := ratFuncValuativeRel (ZMod p)
  exact distance_eq_Iic_zero_of_forall_valuation_sub_lt w
    (exists_valuation_sub_lt_of_artinSchreier_ratFunc_X p w ha hva)

end ValuativeRel
