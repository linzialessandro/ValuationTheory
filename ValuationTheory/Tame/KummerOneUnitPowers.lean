/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerRoots

/-!
# `p`-th powers of 1-units in henselian fields of mixed characteristic (Kuhlmann, §9.11)

We formalize Kuhlmann §9.11, Lemma 9.36 and Corollary 9.37 (parts a–d), in Mathlib's
multiplicative valuation convention.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.11 (Lemma 9.36, Corollary 9.37).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section KummerRoots

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-! ### Lemma 9.36 and Corollary 9.37 -/

/-- **Kuhlmann, §9.11, Lemma 9.36** (explicit `c` form): if `c ^ (p - 1) = -p` in a henselian field
`(K, v)` of mixed characteristic `(0, p)` and `v(b) ^ (p - 1) < v(p) ^ p`, then
`1 + b ∈ (Kˣ) ^ p`. -/
theorem exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast [IsHenselian K] [CharZero K]
    [CharP 𝓀[K] p] {c b : K} (hc : c ^ (p - 1) = -(p : K))
    (hb : valuation K b ^ (p - 1) < valuation K (p : K) ^ p) :
    ∃ x : K, x ≠ 0 ∧ x ^ p = 1 + b := by
  obtain ⟨hc0, hvc, hc1, -⟩ := kummer_root_facts hc
  have hcp_pow : valuation K (c ^ p) ^ (p - 1) = valuation K (p : K) ^ p := by
    rw [map_pow, ← pow_mul, mul_comm, pow_mul, hvc]
  have hbc : valuation K b < valuation K (c ^ p) :=
    not_le.mp fun hle ↦ (pow_le_pow_left₀ zero_le hle (p - 1)).not_gt (hcp_pow ▸ hb)
  have hc_pos : 0 < valuation K (c ^ p) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero p hc0))
  have hres0 : IsLocalRing.residue 𝒪[K]
      ⟨b / c ^ p, div_mem_integer_of_valuation_le hbc.le⟩ = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr ((mem_maximalIdeal_iff_valuation_lt_one _).mpr
      (by rw [map_div₀, div_lt_one₀ hc_pos]; exact hbc))
  obtain ⟨a, ha, -⟩ := exists_isRoot_kummerTransformedPoly_of_residue_root hc hbc.le 0
    (by simp [hres0, zero_pow hp.out.ne_zero])
  refine ⟨c * (a : K) + 1, fun h0 ↦ ?_, pow_eq_of_isRoot_kummerTransformedPoly hc hbc.le ha⟩
  have hv1 : valuation K (c * (a : K)) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le a.2).trans_lt hc1
  rw [eq_neg_of_add_eq_zero_left h0, Valuation.map_neg, map_one] at hv1
  exact lt_irrefl _ hv1

/-- **Kuhlmann, §9.11, Lemma 9.36**: if `(K, v)` is henselian of mixed characteristic `(0, p)`
containing all `p`-th roots of unity and `v(b) ^ (p - 1) < v(p) ^ p`, then `1 + b ∈ (Kˣ) ^ p`. -/
theorem exists_pow_eq_one_add [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) {b : K}
    (hb : valuation K b ^ (p - 1) < valuation K (p : K) ^ p) :
    ∃ x : K, x ≠ 0 ∧ x ^ p = 1 + b := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hdeg : (X ^ (p - 1) - Polynomial.C (-(p : K̃))).degree ≠ 0 := by
    rw [degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ hp1).ne_zero, natDegree_X_pow_sub_C]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hp1))
  obtain ⟨C, hC_root⟩ := IsAlgClosed.exists_root _ hdeg
  have hC : C ^ (p - 1) = -(p : K̃) := sub_eq_zero.mp (by simpa [IsRoot.def] using hC_root)
  obtain ⟨c, hc_eq⟩ := IntermediateField.mem_bot.mp ((mem_bot_iff_forall_pow_eq_one hC).mpr hroots)
  have hc : c ^ (p - 1) = -(p : K) := (algebraMap K K̃).injective (by simp [hc_eq, hC])
  exact exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast hc hb

/-- **Kuhlmann, §9.11, Corollary 9.37(a)**: if `v(b) < 1` and `v(c) ^ (p - 1) < v(p) ^ p`, then
`1 + b ∈ (1 + b + c) · (Kˣ) ^ p`. -/
theorem exists_one_add_eq_mul_pow_of_valuation_lt [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) {b c : K}
    (hb : valuation K b < 1) (hc : valuation K c ^ (p - 1) < valuation K (p : K) ^ p) :
    ∃ u : K, u ≠ 0 ∧ 1 + b = (1 + b + c) * u ^ p := by
  have hv1b : valuation K (1 + b) = 1 :=
    (Valuation.map_add_eq_of_lt_left (valuation K) (by rwa [map_one])).trans (map_one _)
  have h1b0 : 1 + b ≠ 0 := (Valuation.ne_zero_iff _).mp (hv1b.symm ▸ one_ne_zero)
  obtain ⟨x, hx0, hx⟩ := exists_pow_eq_one_add hroots (b := c / (1 + b))
    (by rwa [map_div₀, hv1b, div_one])
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_⟩
  have hx' : (1 + b) * x ^ p = 1 + b + c := by
    rw [hx, mul_add, mul_one, mul_div_cancel₀ _ h1b0, add_assoc]
  rw [inv_pow, ← hx', mul_assoc, mul_inv_cancel₀ (pow_ne_zero p hx0), mul_one]

/-- **Kuhlmann, §9.11, Corollary 9.37(b)**: if `v(b) < 1`, `v(c) < 1`, `1 + c ∈ (Kˣ) ^ p`, and
`v(b * c) ^ (p - 1) < v(p) ^ p`, then `1 + b ∈ (1 + b + c) · (Kˣ) ^ p`. -/
theorem exists_one_add_eq_mul_pow_of_isPow [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) {b c : K}
    (hb : valuation K b < 1) (hc : valuation K c < 1) (h1c : ∃ x : K, x ≠ 0 ∧ x ^ p = 1 + c)
    (hbc : valuation K (b * c) ^ (p - 1) < valuation K (p : K) ^ p) :
    ∃ u : K, u ≠ 0 ∧ 1 + b = (1 + b + c) * u ^ p := by
  obtain ⟨x, hx0, hx⟩ := h1c
  have hbc1 : valuation K (b * c) < 1 := by
    rw [map_mul]; exact (mul_le_of_le_one_right zero_le hc.le).trans_lt hb
  obtain ⟨v, hv0, hv⟩ := exists_one_add_eq_mul_pow_of_valuation_lt hroots
    (b := b + c + b * c) (c := -(b * c))
    (Valuation.map_add_lt (valuation K) (Valuation.map_add_lt (valuation K) hb hc) hbc1)
    (by rwa [Valuation.map_neg])
  refine ⟨v / x, div_ne_zero hv0 hx0, ?_⟩
  have hv' : (1 + b) * x ^ p = (1 + b + c) * v ^ p := by
    calc (1 + b) * x ^ p = 1 + (b + c + b * c) := by rw [hx]; ring
      _ = (1 + (b + c + b * c) + -(b * c)) * v ^ p := hv
      _ = (1 + b + c) * v ^ p := by ring
  rw [div_pow, ← mul_div_assoc, ← hv', mul_div_cancel_right₀ _ (pow_ne_zero p hx0)]

omit hp in
private theorem valuation_sum_pow_lt {ι : Type*} (s : Finset ι) (f : ι → K) {n : ℕ} (hn : n ≠ 0)
    {δ : ValueGroupWithZero K} (hδ : 0 < δ) (hf : ∀ i ∈ s, valuation K (f i) ^ n < δ) :
    valuation K (∑ i ∈ s, f i) ^ n < δ := by
  classical
  induction s using Finset.induction with
  | empty => simpa [zero_pow hn] using hδ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((valuation K).map_add _ _) n) ?_
    rcases max_choice (valuation K (f a)) (valuation K (∑ i ∈ s, f i)) with h | h <;> rw [h]
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

/-- **Kuhlmann, §9.11, Corollary 9.37(c)**: if `v(c ^ p) < v(p)`, then
`1 + c ^ p + p * c ∈ (Kˣ) ^ p`. -/
theorem exists_one_add_pow_add_mul_eq_pow [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) {c : K}
    (hc : valuation K (c ^ p) < valuation K (p : K)) :
    ∃ u : K, u ≠ 0 ∧ 1 + c ^ p + (p : K) * c = u ^ p := by
  have hvp1 : valuation K (p : K) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation K (p : K) := valuation_natCast_prime_pos
  have hc1 : valuation K c < 1 := valuation_lt_one_of_pow_lt_one' (n := p)
    (by rw [← map_pow]; exact hc.trans hvp1)
  have hb0 : valuation K (c ^ p + (p : K) * c) < valuation K (p : K) :=
    Valuation.map_add_lt (valuation K) hc (by
      rw [map_mul]; exact (mul_lt_mul_of_pos_left hc1 hvp0).trans_eq (mul_one _))
  let S : K := ∑ i ∈ Finset.Ioo 1 p, (p.choose i : K) * c ^ i
  have hS : valuation K S ^ (p - 1) < valuation K (p : K) ^ p := by
    refine valuation_sum_pow_lt _ _ (by have := hp.out.two_le; omega) (pow_pos hvp0 p)
      fun i hi ↦ ?_
    rw [Finset.mem_Ioo] at hi
    have hterm : valuation K ((p.choose i : K) * c ^ i) ≤
        valuation K (p : K) * valuation K c ^ 2 := by
      rw [map_mul, map_pow]
      exact mul_le_mul (valuation_choose_mul_le (by omega) hi.2)
        (pow_le_pow_of_le_one zero_le hc1.le (by omega)) zero_le zero_le
    refine not_le.mp fun hge ↦ not_lt_of_ge (pow_le_pow_left₀ zero_le
      (hge.trans (pow_le_pow_left₀ zero_le hterm (p - 1))) p) ?_
    calc ((valuation K (p : K) * valuation K c ^ 2) ^ (p - 1)) ^ p
        = valuation K (p : K) ^ ((p - 1) * p) * (valuation K c ^ p) ^ (2 * (p - 1)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          congr 2; ring
      _ < valuation K (p : K) ^ ((p - 1) * p) * valuation K (p : K) ^ (2 * (p - 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (pow_pos hvp0 _)
          rw [← map_pow]
          exact pow_lt_pow_left₀ hc zero_le (by have := hp.out.two_le; omega)
      _ = valuation K (p : K) ^ ((p - 1) * p + 2 * (p - 1)) := (pow_add _ _ _).symm
      _ ≤ valuation K (p : K) ^ (p * p) := pow_le_pow_of_le_one zero_le hvp1.le (by
          obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
          change (k + 2) * (k + 2) ≤ (k + 1) * (k + 2) + 2 * (k + 1); nlinarith)
      _ = (valuation K (p : K) ^ p) ^ p := pow_mul _ _ _
  obtain ⟨v, hv0, hv⟩ := exists_one_add_eq_mul_pow_of_valuation_lt hroots (hb0.trans hvp1) hS
  have h1c0 : 1 + c ≠ 0 := (Valuation.ne_zero_iff _).mp (by
    have h : valuation K (1 + c) = 1 :=
      (Valuation.map_add_eq_of_lt_left (valuation K) (by rwa [map_one])).trans (map_one _)
    exact h.symm ▸ one_ne_zero)
  refine ⟨(1 + c) * v, mul_ne_zero h1c0 hv0, ?_⟩
  have hbinom : 1 + (c ^ p + (p : K) * c) + S = (1 + c) ^ p := by
    have h := add_one_pow_eq_kummer (p := p) c
    rw [add_comm c 1] at h; dsimp only [S]; linear_combination -h
  rw [mul_pow, ← hbinom, ← hv, add_assoc]

/-- **Kuhlmann, §9.11, Corollary 9.37(d)**: if `v(b) ^ (p - 1) ≤ v(p)` and `v(c ^ p) < v(p)`,
then `1 + b - p * c ∈ (1 + b + c ^ p) · (Kˣ) ^ p`. -/
theorem exists_one_add_sub_mul_eq_mul_pow [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]
    (hroots : ∀ ζ : K̃, ζ ^ p = 1 → ζ ∈ (⊥ : IntermediateField K K̃)) {b c : K}
    (hb : valuation K b ^ (p - 1) ≤ valuation K (p : K))
    (hc : valuation K (c ^ p) < valuation K (p : K)) :
    ∃ u : K, u ≠ 0 ∧ 1 + b - (p : K) * c = (1 + b + c ^ p) * u ^ p := by
  have hvp1 : valuation K (p : K) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation K (p : K) := valuation_natCast_prime_pos
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hc1 : valuation K c < 1 := valuation_lt_one_of_pow_lt_one' (n := p)
    (by rw [← map_pow]; exact hc.trans hvp1)
  have hpc : valuation K ((p : K) * c) < valuation K (p : K) := by
    rw [map_mul]; exact (mul_lt_mul_of_pos_left hc1 hvp0).trans_eq (mul_one _)
  have hpc_pow : valuation K ((p : K) * c) ^ (p - 1) ≤ valuation K (p : K) :=
    (pow_le_of_le_one zero_le (hpc.trans hvp1).le hp1).trans hpc.le
  have hb' : valuation K (b - (p : K) * c) ^ (p - 1) ≤ valuation K (p : K) := by
    refine (pow_le_pow_left₀ zero_le ((valuation K).map_sub _ _) (p - 1)).trans ?_
    rcases max_choice (valuation K b) (valuation K ((p : K) * c)) with h | h <;> rw [h]
    · exact hb
    · exact hpc_pow
  have hc' : valuation K (c ^ p + (p : K) * c) < valuation K (p : K) :=
    Valuation.map_add_lt (valuation K) hc hpc
  obtain ⟨x, hx0, hx⟩ := exists_one_add_pow_add_mul_eq_pow hroots hc
  obtain ⟨u, hu0, hu⟩ := exists_one_add_eq_mul_pow_of_isPow hroots
    (b := b - (p : K) * c) (c := c ^ p + (p : K) * c)
    (valuation_lt_one_of_pow_lt_one' (hb'.trans_lt hvp1)) (hc'.trans hvp1)
    ⟨x, hx0, by rw [← hx, add_assoc]⟩
    (by
      rw [map_mul, mul_pow]
      calc valuation K (b - (p : K) * c) ^ (p - 1) * valuation K (c ^ p + (p : K) * c) ^ (p - 1)
          ≤ valuation K (p : K) * valuation K (c ^ p + (p : K) * c) ^ (p - 1) :=
            mul_le_mul_of_nonneg_right hb' zero_le
        _ < valuation K (p : K) * valuation K (p : K) ^ (p - 1) :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hc' zero_le hp1) hvp0
        _ = valuation K (p : K) ^ p := by
            rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le])
  refine ⟨u, hu0, ?_⟩
  calc 1 + b - (p : K) * c = 1 + (b - (p : K) * c) := by ring
    _ = (1 + (b - (p : K) * c) + (c ^ p + (p : K) * c)) * u ^ p := hu
    _ = (1 + b + c ^ p) * u ^ p := by ring

end KummerRoots

end ValuativeRel
