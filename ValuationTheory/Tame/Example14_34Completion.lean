/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CompletionBasic
public import ValuationTheory.Henselian.UniversalProperty
public import ValuationTheory.RankOne
public import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Rank-one completions and henselizations (Kuhlmann, §7.8 and §9.6)

A complete rank-at-most-one valued field is henselian. Consequently the
henselization of a rank-at-most-one field embeds into its completion, so the
base field is dense in its henselization. These facts transfer approximation
statements from a henselization back to the original field in Example 14.34.

The printed citations Corollary 15.27, Lemma 15.29 and Corollary 15.23 in
Example 14.34 are Proposition 14.17, Lemma 14.28 and Corollary 14.16.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8, Theorem 9.6,
  and §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial Filter ValuativeExtension
open scoped Topology ValuativeRel

universe u

namespace ValuativeRel

section RankOneCompletion

variable {K : Type u} [Field K] [ValuativeRel K]

/-- The completion of a rank-at-most-one field is rank-at-most-one. (Kuhlmann, Example 14.34) -/
theorem isRankLeOne_completion [IsRankLeOne K] : IsRankLeOne (Completion K) := by
  refine (isRankLeOne_iff_mulArchimedean (R := Completion K)).mpr ?_
  have : MulArchimedean (ValueGroupWithZero K) := inferInstance
  refine ⟨fun x {y} hy ↦ ?_⟩
  obtain ⟨x0, hx0⟩ :=
    mapValueGroupWithZero_completion_surjective K (x : ValueGroupWithZero (Completion K))
  obtain ⟨y0, hy0⟩ :=
    mapValueGroupWithZero_completion_surjective K (y : ValueGroupWithZero (Completion K))
  have hy0' : 1 < y0 :=
    (mapValueGroupWithZero_strictMono (A := K) (B := Completion K)).lt_iff_lt.mp
      (by rw [map_one, hy0]; exact hy)
  obtain ⟨n, hn⟩ := MulArchimedean.arch x0 hy0'
  refine ⟨n, ?_⟩
  have := (mapValueGroupWithZero_strictMono (A := K) (B := Completion K)).monotone hn
  rwa [map_pow, hx0, hy0] at this

private theorem valuation_pow_sub_le {x y : Completion K} {n : ℕ}
    (hx : valuation (Completion K) x ≤ 1) (hy : valuation (Completion K) y ≤ 1) :
    valuation (Completion K) (y ^ n - x ^ n) ≤ valuation (Completion K) (y - x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show y ^ n * y - x ^ n * x =
      y ^ n * (y - x) + x * (y ^ n - x ^ n) by ring]
    refine ((valuation (Completion K)).map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      exact mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le hy)
    · rw [map_mul]
      exact (mul_le_mul_of_nonneg_left ih zero_le).trans
        (mul_le_of_le_one_left zero_le hx)

private theorem valuation_eval_sub_le {f : (Completion K)[X]}
    (hcoeff : ∀ i, valuation (Completion K) (f.coeff i) ≤ 1)
    {x y : Completion K} (hx : valuation (Completion K) x ≤ 1)
    (hy : valuation (Completion K) y ≤ 1) :
    valuation (Completion K) (f.eval y - f.eval x) ≤
      valuation (Completion K) (y - x) := by
  rw [eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine ((valuation (Completion K)).map_sum_le fun i _ ↦ ?_)
  rw [← mul_sub, map_mul]
  exact (mul_le_mul_of_nonneg_left (valuation_pow_sub_le hx hy) zero_le).trans
    (mul_le_of_le_one_left zero_le (hcoeff i))

private noncomputable def diffQuot (f : (Completion K)[X]) (x y : Completion K) :
    Completion K :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    f.coeff i * ∑ j ∈ Finset.range i, y ^ j * x ^ (i - 1 - j)

private theorem exists_eval_sub_eq_mul (f : (Completion K)[X]) (x y : Completion K) :
    f.eval y - f.eval x = (y - x) * diffQuot f x y ∧
      (y = x → diffQuot f x y = f.derivative.eval x) := by
  refine ⟨?_, ?_⟩
  · have hpow : ∀ i : ℕ,
        (y - x) * ∑ j ∈ Finset.range i, y ^ j * x ^ (i - 1 - j) = y ^ i - x ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        have hsum : ∑ j ∈ Finset.range i, y ^ j * x ^ (i - j) =
            x * ∑ j ∈ Finset.range i, y ^ j * x ^ (i - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have := Finset.mem_range.mp hj
          rw [show i - j = (i - 1 - j) + 1 by omega, pow_succ]
          ring
        rw [hsum, mul_add, mul_left_comm, ih]
        ring
    rw [diffQuot, eval_eq_sum_range, eval_eq_sum_range, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, hpow i, mul_sub]
  · intro hyx
    subst hyx
    rcases eq_or_ne f.natDegree 0 with h0 | hpos
    · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0
      simp [diffQuot]
    · have hterm (i : ℕ) :
          ∑ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) =
            (i : Completion K) * y ^ (i - 1) := by
        have hc : ∀ j ∈ Finset.range i, y ^ j * y ^ (i - 1 - j) = y ^ (i - 1) :=
          fun j hj ↦ by
            rw [← pow_add]
            congr 1
            have := Finset.mem_range.mp hj
            omega
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      simp_rw [diffQuot, hterm]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero,
        eval_eq_sum_range' (natDegree_derivative_lt hpos)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Nat.add_sub_cancel, coeff_derivative]
        push_cast
        ring

private theorem newton_step {f : (Completion K)[X]}
    (hcoeff : ∀ i, valuation (Completion K) (f.coeff i) ≤ 1)
    {x : Completion K} (hx : valuation (Completion K) x ≤ 1)
    (hfx : valuation (Completion K) (f.eval x) < 1)
    (hdx : valuation (Completion K) (f.derivative.eval x) = 1) :
    let y := x - f.eval x / f.derivative.eval x
    valuation (Completion K) y ≤ 1 ∧
      valuation (Completion K) (f.eval y) ≤ valuation (Completion K) (f.eval x) ^ 2 ∧
      valuation (Completion K) (f.derivative.eval y) = 1 ∧
      valuation (Completion K) (y - x) = valuation (Completion K) (f.eval x) := by
  let v := valuation (Completion K)
  have hd0 : f.derivative.eval x ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hdx
    exact zero_ne_one hdx
  set y := x - f.eval x / f.derivative.eval x
  have hquot : v (f.eval x / f.derivative.eval x) = v (f.eval x) := by
    rw [map_div₀, hdx, div_one]
  have hy : v y ≤ 1 := (v.map_sub _ _).trans (max_le hx (hquot.trans_le hfx.le))
  have hyx : v (y - x) = v (f.eval x) := by
    rw [show y - x = -(f.eval x / f.derivative.eval x) by simp [y], Valuation.map_neg, hquot]
  obtain ⟨hΔ, hΔx⟩ := exists_eval_sub_eq_mul f x y
  have hfy : v (f.eval y) ≤ v (f.eval x) ^ 2 := by
    have hyx' : y - x = -(f.eval x / f.derivative.eval x) := by simp [y]
    have hf_y : f.eval y = (y - x) * (diffQuot f x y - f.derivative.eval x) := by
      rw [show f.eval y = f.eval x + (f.eval y - f.eval x) by ring, hΔ, hyx']
      field_simp [hd0]
      ring
    rw [hf_y, map_mul, hyx]
    have hΔle : v (diffQuot f x y - f.derivative.eval x) ≤ v (f.eval x) := by
      have hΔx_eq : diffQuot f x x = f.derivative.eval x :=
        (exists_eval_sub_eq_mul f x x).2 rfl
      rw [← hΔx_eq]
      simp only [diffQuot, ← Finset.sum_sub_distrib]
      refine (v.map_sum_le fun i _ ↦ ?_)
      rw [← mul_sub, map_mul]
      have hsum : v (∑ j ∈ Finset.range i, (y ^ j - x ^ j) * x ^ (i - 1 - j)) ≤
          v (y - x) := by
        refine (v.map_sum_le fun j _ ↦ ?_)
        rw [map_mul]
        exact (mul_le_mul_of_nonneg_left
          ((map_pow v x _).trans_le (pow_le_one₀ zero_le hx)) zero_le).trans
          (by simpa using valuation_pow_sub_le hx hy)
      have hre : ∑ j ∈ Finset.range i, y ^ j * x ^ (i - 1 - j) -
          ∑ j ∈ Finset.range i, x ^ j * x ^ (i - 1 - j) =
          ∑ j ∈ Finset.range i, (y ^ j - x ^ j) * x ^ (i - 1 - j) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hre]
      exact (mul_le_mul_of_nonneg_left hsum zero_le).trans
        ((mul_le_of_le_one_left zero_le (hcoeff i)).trans_eq hyx)
    simpa [pow_two] using mul_le_mul_of_nonneg_left hΔle zero_le
  have hder : v (f.derivative.eval y) = 1 := by
    have hcoeff' : ∀ i, v (f.derivative.coeff i) ≤ 1 := fun i ↦ by
      rw [coeff_derivative, map_mul]
      have hnat : v ((i + 1 : ℕ) : Completion K) ≤ 1 :=
        mem_integer_iff_valuation_le_one.mp (((i + 1 : ℕ) : 𝒪[Completion K]).2)
      exact mul_le_mul (hcoeff (i + 1)) hnat zero_le zero_le |>.trans_eq (mul_one _)
    have hlt : v (f.derivative.eval y - f.derivative.eval x) < 1 :=
      (valuation_eval_sub_le hcoeff' hx hy).trans_eq hyx |>.trans_lt hfx
    rw [← hdx]
    exact Valuation.map_eq_of_sub_lt v (by rwa [hdx])
  exact ⟨hy, hfy, hder, hyx⟩

/-- Rank-at-most-one complete fields are henselian (Kuhlmann, Theorem 9.6). -/
theorem isHenselian_completion_of_isRankLeOne [IsRankLeOne K] :
    IsHenselian (Completion K) := by
  have := isRankLeOne_completion (K := K)
  have : MulArchimedean (ValueGroupWithZero (Completion K)) := inferInstance
  refine ⟨⟨fun f hf a₀ ha₀ hderiv ↦ ?_⟩⟩
  let v := valuation (Completion K)
  let fF : (Completion K)[X] := f.map (algebraMap 𝒪[Completion K] (Completion K))
  have hcoeff : ∀ i, v (fF.coeff i) ≤ 1 := fun i ↦ by
    rw [coeff_map]
    exact mem_integer_iff_valuation_le_one.mp (f.coeff i).2
  have heval (x : 𝒪[Completion K]) :
      ((f.eval x : 𝒪[Completion K]) : Completion K) = fF.eval (x : Completion K) :=
    (eval_map_apply (algebraMap 𝒪[Completion K] (Completion K)) x).symm
  have hderiv_eval (x : 𝒪[Completion K]) :
      ((f.derivative.eval x : 𝒪[Completion K]) : Completion K) =
        fF.derivative.eval (x : Completion K) := by
    change (algebraMap 𝒪[Completion K] (Completion K)) (f.derivative.eval x) = _
    rw [← eval_map_apply, ← derivative_map]
    rfl
  have hv_unit {u : 𝒪[Completion K]} (hu : IsUnit u) : v (u : Completion K) = 1 :=
    le_antisymm (mem_integer_iff_valuation_le_one.mp u.2) (le_of_not_gt fun hlt ↦
      (IsLocalRing.mem_maximalIdeal _).mp
        (by rwa [mem_maximalIdeal_iff_valuation_lt_one]) hu)
  have ha₀v : v (a₀ : Completion K) ≤ 1 := mem_integer_iff_valuation_le_one.mp a₀.2
  have hf_a₀ : v (fF.eval (a₀ : Completion K)) < 1 := by
    rw [← heval, ← mem_maximalIdeal_iff_valuation_lt_one]
    exact ha₀
  have hf'_a₀ : v (fF.derivative.eval (a₀ : Completion K)) = 1 := by
    rw [← hderiv_eval]
    exact hv_unit hderiv
  let newton (x : Completion K) : Completion K :=
    x - fF.eval x / fF.derivative.eval x
  let seq : ℕ → Completion K := fun n ↦ newton^[n] (a₀ : Completion K)
  have hseq_succ (n : ℕ) : seq (n + 1) = newton (seq n) :=
    Function.iterate_succ_apply' newton n _
  have hinv : ∀ n, v (seq n) ≤ 1 ∧
      v (fF.eval (seq n)) ≤ v (fF.eval (a₀ : Completion K)) ^ (2 ^ n) ∧
      v (fF.derivative.eval (seq n)) = 1 := by
    intro n
    induction n with
    | zero => simp [seq, hf'_a₀, ha₀v]
    | succ n ih =>
      obtain ⟨hx, hfx, hdx⟩ := ih
      have hlt1 : v (fF.eval (seq n)) < 1 :=
        lt_of_le_of_lt hfx
          (pow_lt_one₀ zero_le hf_a₀ (pow_ne_zero _ (by decide)))
      obtain ⟨hy, hfy, hdy, -⟩ := newton_step hcoeff hx hlt1 hdx
      refine ⟨?_, ?_, ?_⟩
      · rwa [hseq_succ]
      · rw [hseq_succ]
        refine hfy.trans ?_
        have := pow_le_pow_left₀ zero_le hfx 2
        rwa [← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by rw [pow_succ, mul_comm]] at this
      · rwa [hseq_succ]
  have hstep_val (n : ℕ) :
      v (seq (n + 1) - seq n) = v (fF.eval (seq n)) := by
    obtain ⟨hx, hfx, hdx⟩ := hinv n
    have hlt1 : v (fF.eval (seq n)) < 1 :=
      lt_of_le_of_lt hfx
        (pow_lt_one₀ zero_le hf_a₀ (pow_ne_zero _ (by decide)))
    have h := (newton_step (f := fF) hcoeff hx hlt1 hdx).2.2.2
    change v (newton (seq n) - seq n) = v (fF.eval (seq n)) at h
    rwa [← hseq_succ] at h
  have hcauchy : CauchySeq seq := by
    rw [cauchySeq_iff]
    intro V hV
    rw [uniformity_eq_comap_nhds_zero, mem_comap] at hV
    obtain ⟨U, hU, hUV⟩ := hV
    obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.mp hU
    have hε0 : v (fF.eval (a₀ : Completion K)) < 1 := hf_a₀
    obtain ⟨N, hN⟩ := exists_pow_lt₀ (G := ValueGroupWithZero (Completion K))
      hε0 γ
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    apply hUV
    apply hγ
    simp only [Set.mem_ofPred_eq, sub_zero]
    wlog hkl : l ≤ k generalizing k l
    · rw [v.map_sub_swap]
      exact this l hl k hk (le_of_not_ge hkl)
    have hε1 : v (fF.eval (a₀ : Completion K)) ≤ 1 := hf_a₀.le
    have hdiff : v (seq k - seq l) ≤
        v (fF.eval (a₀ : Completion K)) ^ (2 ^ l) := by
      have htel : ∀ m, seq (l + m) - seq l =
          ∑ i ∈ Finset.range m, (seq (l + i + 1) - seq (l + i)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih, Nat.add_succ]
          ring
      have hkl' : seq k - seq l =
          ∑ i ∈ Finset.range (k - l), (seq (l + i + 1) - seq (l + i)) := by
        simpa [Nat.add_sub_of_le hkl] using htel (k - l)
      rw [hkl']
      refine (v.map_sum_le fun i _ ↦ ?_)
      rw [hstep_val]
      refine ((hinv (l + i)).2.1).trans ?_
      exact pow_le_pow_of_le_one zero_le hε1
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right l i))
    have hpow : v (fF.eval (a₀ : Completion K)) ^ (2 ^ l) ≤
        v (fF.eval (a₀ : Completion K)) ^ N :=
      pow_le_pow_of_le_one zero_le hε1
        (le_trans hl (Nat.le_of_lt (Nat.lt_two_pow_self)))
    have hlt : v (seq k - seq l) < γ := (hdiff.trans hpow).trans_lt hN
    rwa [v.map_sub_swap]
  have htend : Tendsto seq atTop (𝓝 (limUnder atTop seq)) :=
    hcauchy.tendsto_limUnder
  set a := limUnder atTop seq
  have ha_le : v a ≤ 1 := by
    have hU : {z : Completion K | v (z - a) < 1} ∈ 𝓝 a :=
      IsValuativeTopology.mem_nhds_iff'.mpr ⟨1, Set.Subset.rfl⟩
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    have hs : v (seq n) ≤ 1 := (hinv n).1
    rw [show a = seq n + (a - seq n) by ring]
    exact (v.map_add _ _).trans (max_le hs (le_of_lt (by
      simpa [v.map_sub_swap] using hn)))
  have hfa : fF.eval a = 0 := by
    by_contra hne
    have hvpos : 0 < v (fF.eval a) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hne)
    obtain ⟨N, hN⟩ := exists_pow_lt₀ (G := ValueGroupWithZero (Completion K))
      hf_a₀ (Units.mk0 (v (fF.eval a)) hvpos.ne')
    have hU : {z : Completion K | v (z - a) < v (fF.eval a)} ∈ 𝓝 a :=
      IsValuativeTopology.mem_nhds_iff'.mpr
        ⟨Units.mk0 _ hvpos.ne', Set.Subset.rfl⟩
    obtain ⟨m, hm, hmN⟩ := ((htend.eventually hU).and (eventually_ge_atTop N)).exists
    have hm' : v (a - seq m) < v (fF.eval a) := by
      simpa [v.map_sub_swap] using hm
    have hfm : v (fF.eval (seq m)) < v (fF.eval a) := by
      refine ((hinv m).2.1).trans_lt ?_
      have hle : N ≤ 2 ^ m := le_trans hmN (Nat.le_of_lt Nat.lt_two_pow_self)
      exact (pow_le_pow_of_le_one zero_le hf_a₀.le hle).trans_lt hN
    have hbound : v (fF.eval a) ≤
        max (v (a - seq m)) (v (fF.eval (seq m))) := by
      rw [show fF.eval a =
        (fF.eval a - fF.eval (seq m)) + fF.eval (seq m) by ring]
      exact (v.map_add _ _).trans (max_le_max
        (valuation_eval_sub_le hcoeff (hinv m).1 ha_le) le_rfl)
    exact (not_lt_of_ge hbound) (max_lt hm' hfm)
  have hseq_a0 (n : ℕ) : v (seq n - (a₀ : Completion K)) < 1 := by
    cases n with
    | zero => simp [seq]
    | succ n =>
      have htel : ∀ m, seq m - seq 0 =
          ∑ i ∈ Finset.range m, (seq (i + 1) - seq i) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ← ih]
          ring
      have hle : v (seq (n + 1) - seq 0) ≤
          v (fF.eval (a₀ : Completion K)) := by
        rw [htel]
        refine (v.map_sum_le fun i _ ↦ ?_)
        rw [hstep_val]
        have hpow1 : v (fF.eval (a₀ : Completion K)) ^ (2 ^ i) ≤
            v (fF.eval (a₀ : Completion K)) :=
          pow_le_of_le_one zero_le hf_a₀.le (pow_ne_zero _ (by decide))
        exact ((hinv i).2.1).trans hpow1
      have hseq0 : seq 0 = (a₀ : Completion K) := rfl
      rw [hseq0] at hle
      exact hle.trans_lt hf_a₀
  have ha_sub : v (a - (a₀ : Completion K)) < 1 := by
    have hU : {z : Completion K | v (z - a) < 1} ∈ 𝓝 a :=
      IsValuativeTopology.mem_nhds_iff'.mpr ⟨1, Set.Subset.rfl⟩
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    rw [show a - (a₀ : Completion K) =
      (a - seq n) + (seq n - (a₀ : Completion K)) by ring]
    refine (v.map_add _ _).trans_lt (max_lt ?_ (hseq_a0 n))
    simpa [v.map_sub_swap] using hn
  have haO : a ∈ 𝒪[Completion K] := mem_integer_iff_valuation_le_one.mpr ha_le
  refine ⟨⟨a, haO⟩, ?_, ?_⟩
  · apply Subtype.ext
    exact (heval ⟨a, haO⟩).trans hfa
  · rwa [mem_maximalIdeal_iff_valuation_lt_one]

/-- The henselization of a rank-at-most-one field embeds into the completion.
(Kuhlmann, Example 14.34) -/
theorem exists_henselization_algHom_completion [IsRankLeOne K]
    (w : extensions K (AlgebraicClosure K)) :
    letI := henselizationValuativeRel w
    ∃ φ : henselization w →ₐ[K] Completion K,
      ValuativeRel.comap φ.toRingHom = henselizationValuativeRel w := by
  let := henselizationValuativeRel w
  have := isHenselian_completion_of_isRankLeOne (K := K)
  exact (existsUnique_algHom_of_henselization (F := Completion K) w).exists

/-- The base field is dense in its henselization when the valuation has rank at most one.
(Kuhlmann, Example 14.34) -/
theorem exists_henselization_sub_lt [IsRankLeOne K]
    (w : extensions K (AlgebraicClosure K)) (h : henselization w)
    (γ : (ValueGroupWithZero K)ˣ) :
    letI := henselizationValuativeRel w
    haveI := henselization_valuativeExtension w
    ∃ c : K, valuation (henselization w) (h - algebraMap K (henselization w) c) <
      mapValueGroupWithZero K (henselization w) (γ : ValueGroupWithZero K) := by
  let := henselizationValuativeRel w
  have := henselization_valuativeExtension w
  obtain ⟨φ, hφ⟩ := exists_henselization_algHom_completion (K := K) w
  let : Algebra (henselization w) (Completion K) := φ.toRingHom.toAlgebra
  obtain ⟨c, hc⟩ := exists_coe_sub_lt (φ h) γ
  refine ⟨c, ?_⟩
  have hVE : ValuativeExtension (henselization w) (Completion K) := ⟨fun a b ↦ by
    have hiff := congrArg (fun r : ValuativeRel (henselization w) ↦ r.vle a b) hφ
    rw [ValuativeRel.comap_vle_iff] at hiff
    change φ a ≤ᵥ φ b ↔ a ≤ᵥ b
    exact (eq_iff_iff.mp hiff.symm).symm⟩
  have := hVE
  have : IsScalarTower K (henselization w) (Completion K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have hmap (x : henselization w) :
      valuation (Completion K) (φ x) =
        mapValueGroupWithZero (henselization w) (Completion K)
          (valuation (henselization w) x) :=
    (mapValueGroupWithZero_valuation (A := henselization w) (B := Completion K) x).symm
  have hφsub : φ (h - algebraMap K (henselization w) c) = φ h - (c : Completion K) := by
    simp [map_sub, φ.commutes, UniformSpace.Completion.algebraMap_def]
  have hltC : valuation (Completion K)
      (φ (h - algebraMap K (henselization w) c)) <
      mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K) := by
    rwa [hφsub]
  rw [hmap] at hltC
  have hγ :
      mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K) =
        mapValueGroupWithZero (henselization w) (Completion K)
          (mapValueGroupWithZero K (henselization w) (γ : ValueGroupWithZero K)) := by
    rw [← mapValueGroupWithZero_comp (K := K) (F := henselization w)
      (L := Completion K)]
    rfl
  rw [hγ] at hltC
  exact (mapValueGroupWithZero_strictMono
    (A := henselization w) (B := Completion K)).lt_iff_lt.mp hltC

end RankOneCompletion

end ValuativeRel
