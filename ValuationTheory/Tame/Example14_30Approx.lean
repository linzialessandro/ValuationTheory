/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_30Immediate
public import ValuationTheory.Tame.PseudoCauchy
public import ValuationTheory.Tame.ArtinSchreierDefect

/-!
# Example 14.30: pseudo-Cauchy approximation and distance `0⁻` (Kuhlmann, §14.9)

Formalizes the pseudo-Cauchy sequence `(a_n)` (`a_n = ∑_{i=1}^n t ^ (-1 / p ^ i)`), its
pseudo-limit `ϑ` (`ϑ ^ p - ϑ = 1 / t`), and the distance `0⁻` in **Kuhlmann, *Valuation Theory*,
§14.9, Example 14.30** (pp. 375–377). In Mathlib's multiplicative convention, additive distance
`0⁻` is expressed by `distance ϑ = LowerSet.Iic 1` (`distance_example14_30`) together with the
unattained infimum `∀ b : ratFuncPerfectHull k, 1 < valuation Kbar (ϑ - algebraMap _ _ b)`
(`one_lt_valuation_sub_example14_30`).

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.30 (pp. 375–377).
-/

@[expose] public section

open IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### `t`-adic valuation helpers on `k(t)` and polymorphic GLB lemma -/

private theorem valued_ratFunc_inv_X (k : Type u) [Field k] :
    (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) RatFunc.X⁻¹ = WithZero.exp (1 : ℤ) := by
  rw [map_inv₀, valued_ratFunc_X k, ← WithZero.exp_neg, neg_neg]

private theorem one_lt_valuation_ratFunc_inv_X (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k; 1 < valuation (RatFunc k) RatFunc.X⁻¹ := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  rw [← map_one (valuation (RatFunc k)), ← not_le, ← (valuation (RatFunc k)).vle_iff_le,
    v.vle_iff_le, map_one, valued_ratFunc_inv_X k, ← WithZero.exp_zero, not_le]
  exact WithZero.exp_lt_exp.mpr (by omega : (0 : ℤ) < 1)

private theorem valuation_ratFunc_inv_X_le_of_one_lt (k : Type u) [Field k] {x : RatFunc k}
    (hx : letI := ratFuncValuativeRel k; 1 < valuation (RatFunc k) x) :
    letI := ratFuncValuativeRel k
    valuation (RatFunc k) RatFunc.X⁻¹ ≤ valuation (RatFunc k) x := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hx1 : (1 : ℤᵐ⁰) < v x := by
    rwa [← map_one v, ← not_le, ← v.vle_iff_le, (valuation (RatFunc k)).vle_iff_le, map_one, not_le]
  have hx0 : v x ≠ 0 := (lt_trans zero_lt_one hx1).ne'
  have h0 : (0 : ℤ) < WithZero.log (v x) := by
    rwa [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log hx0]
  rw [← (valuation (RatFunc k)).vle_iff_le, v.vle_iff_le, valued_ratFunc_inv_X k,
    ← WithZero.exp_log hx0]
  exact WithZero.exp_le_exp.mpr (by omega)

private theorem glb_one_of_approx {F L Lbar : Type u} [Field F] [Field L] [Field Lbar]
    [Algebra F L] [Algebra L Lbar] [Algebra F Lbar] [IsScalarTower F L Lbar]
    [ValuativeRel F] [ValuativeRel L] [ValuativeRel Lbar]
    [ValuativeExtension F L] [ValuativeExtension L Lbar] [Algebra.IsAlgebraic F Lbar]
    {p : ℕ} [hp : Fact p.Prime] {a : F} {ϑ : Lbar}
    (hmin : ∀ x : F, 1 < valuation F x → valuation F a ≤ valuation F x)
    (happrox : ∀ n : ℕ, ∃ b : L,
      valuation Lbar (ϑ - algebraMap L Lbar b) ^ (p ^ (n + 1)) =
        valuation Lbar (algebraMap F Lbar a))
    {γ : ValueGroupWithZero Lbar}
    (hγ : γ ∈ lowerBounds (Set.range fun b : L ↦ valuation Lbar (ϑ - algebraMap L Lbar b))) :
    γ ≤ 1 := by
  have : ValuativeExtension F Lbar := ⟨fun x y ↦ by
    rw [IsScalarTower.algebraMap_apply F L Lbar, IsScalarTower.algebraMap_apply F L Lbar,
      vle_iff_vle (A := L), vle_iff_vle (A := F)]⟩
  by_contra hlt; push Not at hlt; obtain ⟨z, rfl⟩ := valuation_surjective (K := Lbar) γ
  let E : IntermediateField F Lbar := F⟮z⟯
  have : FiniteDimensional F E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  let := ValuativeRel.comap (algebraMap E Lbar)
  have : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  have : ValuativeExtension E Lbar := of_comap E _
  let zE : E := ⟨z, mem_adjoin_simple_self F z⟩
  have hzE0 : zE ≠ 0 := fun h0 ↦ not_lt_of_ge zero_le (by
    rw [show z = 0 from congrArg Subtype.val h0, map_zero] at hlt; exact hlt)
  let q : valueGroupQuotient F E :=
    QuotientGroup.mk (Units.mk0 (valuation E zE) ((Valuation.ne_zero_iff _).mpr hzE0))
  have : Finite (valueGroupQuotient F E) := finite_valueGroup_quotient (K := F) (L := E)
  let r : ℕ := orderOf q; have hqr : q ^ r = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqr
  obtain ⟨δ, hδ⟩ := hqr; obtain ⟨x, hx⟩ := valuation_surjective (K := F) δ.1
  have hxr : valuation Lbar (algebraMap F Lbar x) = valuation Lbar z ^ r := by
    have h1 : valuation E (algebraMap F E x) = valuation E zE ^ r := by
      rw [← mapValueGroupWithZero_valuation (A := F) (B := E), hx]
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hδ
    have h2 := congrArg (mapValueGroupWithZero E Lbar) h1
    rwa [mapValueGroupWithZero_valuation (A := E) (B := Lbar),
      ← IsScalarTower.algebraMap_apply F E Lbar, map_pow,
      mapValueGroupWithZero_valuation (A := E) (B := Lbar)] at h2
  have hx_gt1 : 1 < valuation F x :=
    (mapValueGroupWithZero_strictMono (A := F) (B := Lbar)).lt_iff_lt.mp (by
      rw [map_one, mapValueGroupWithZero_valuation, hxr]; exact one_lt_pow₀ hlt (orderOf_pos q).ne')
  have ha_le : valuation Lbar (algebraMap F Lbar a) ≤ valuation Lbar z ^ r := by
    rw [← hxr]
    have hle := (mapValueGroupWithZero_strictMono (A := F) (B := Lbar)).monotone (hmin x hx_gt1)
    rwa [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hle
  obtain ⟨b, hb⟩ := happrox r
  exact not_lt_of_ge ((pow_le_pow_left₀ zero_le (hγ ⟨b, rfl⟩) _).trans (hb.le.trans ha_le))
    (pow_lt_pow_right₀ hlt ((Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left hp.out.two_le r)).trans
      (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self r))))

/-! ### `p`-power roots of `1 / t` and partial sums -/

/-- Every element of `ratFuncPerfectHull k` has a `p`-th root in characteristic `p`.
(Kuhlmann, Example 14.30) -/
theorem exists_pow_p_ratFuncPerfectHull (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (x : ratFuncPerfectHull k) : ∃ y : ratFuncPerfectHull k, y ^ p = x := by
  have := charP_ratFuncPerfectHull k p
  have : PerfectRing (ratFuncPerfectHull k) p := PerfectField.toPerfectRing p
  obtain ⟨y, hy⟩ := surjective_frobenius (ratFuncPerfectHull k) p x
  exact ⟨y, by rwa [frobenius_def] at hy⟩

/-- The `p ^ i`-th root `t ^ (-1 / p ^ i)` of `1 / t` in `k(t)^{1/p^∞}`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
noncomputable def invTRoot (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ℕ → ratFuncPerfectHull k
  | 0 => algebraMap (RatFunc k) (ratFuncPerfectHull k) RatFunc.X⁻¹
  | i + 1 => Classical.choose (exists_pow_p_ratFuncPerfectHull k p (invTRoot k p i))

/-- `(t ^ (-1 / p ^ (i + 1))) ^ p = t ^ (-1 / p ^ i)` (Kuhlmann, §14.9, Example 14.30). -/
theorem invTRoot_pow_p {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (i : ℕ) :
    invTRoot k p (i + 1) ^ p = invTRoot k p i :=
  Classical.choose_spec (exists_pow_p_ratFuncPerfectHull k p (invTRoot k p i))

/-- `(t ^ (-1 / p ^ i)) ^ (p ^ i) = 1 / t` (Kuhlmann, §14.9, Example 14.30). -/
theorem invTRoot_pow_p_pow {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (i : ℕ) :
    invTRoot k p i ^ (p ^ i) = algebraMap (RatFunc k) (ratFuncPerfectHull k) RatFunc.X⁻¹ := by
  induction i with
  | zero => simp [invTRoot]
  | succ i ih => rw [pow_succ', pow_mul, invTRoot_pow_p, ih]

/-- Partial sum `a_n = ∑_{i=1}^n t ^ (-1 / p ^ i)` (`a_0 = 0`) in `k(t)^{1/p^∞}`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
noncomputable def example14_30PartialSum (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) : ratFuncPerfectHull k := ∑ i ∈ Finset.range n, invTRoot k p (i + 1)

/-- Telescoping identity `a_n ^ p - a_n = 1 / t - t ^ (-1 / p ^ n)`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem example14_30PartialSum_artinSchreier (k : Type u) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] (n : ℕ) :
    example14_30PartialSum k p n ^ p - example14_30PartialSum k p n =
      algebraMap (RatFunc k) (ratFuncPerfectHull k) RatFunc.X⁻¹ - invTRoot k p n := by
  have := charP_ratFuncPerfectHull k p
  induction n with
  | zero => simp [example14_30PartialSum, invTRoot, zero_pow hp.out.ne_zero]
  | succ n ih =>
    simp only [example14_30PartialSum, Finset.sum_range_succ] at ih ⊢
    rw [add_pow_char, invTRoot_pow_p]; linear_combination ih

/-! ### Pseudo-Cauchy sequence, pseudo-limit, and distance `0⁻` -/

section Approx

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation "K₀" => ratFuncPerfectHull k
local notation "Kbar" => AlgebraicClosure (ratFuncPerfectHull k)

private theorem valuation_invTRoot_pow (i : ℕ) :
    letI := ratFuncPerfectHullValuativeRel k
    valuation K₀ (invTRoot k p i) ^ (p ^ i) =
      valuation K₀ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
  let := ratFuncPerfectHullValuativeRel k; rw [← map_pow, invTRoot_pow_p_pow]

private theorem one_lt_valuation_invTRoot (i : ℕ) :
    letI := ratFuncPerfectHullValuativeRel k; 1 < valuation K₀ (invTRoot k p i) := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k
  have h1 : 1 < valuation K₀ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
    rw [← mapValueGroupWithZero_valuation (A := RatFunc k) (B := K₀),
      ← map_one (mapValueGroupWithZero (RatFunc k) K₀)]
    exact mapValueGroupWithZero_strictMono (one_lt_valuation_ratFunc_inv_X k)
  by_contra hle; push Not at hle
  exact not_lt_of_ge (valuation_invTRoot_pow (k := k) (p := p) i ▸ pow_le_one₀ zero_le hle) h1

private theorem valuation_invTRoot_strictAnti {i j : ℕ} (hij : i < j) :
    letI := ratFuncPerfectHullValuativeRel k
    valuation K₀ (invTRoot k p j) < valuation K₀ (invTRoot k p i) := by
  let := ratFuncPerfectHullValuativeRel k; by_contra hle; push Not at hle
  have h1 := pow_le_pow_left₀ zero_le hle (p ^ i)
  rw [valuation_invTRoot_pow (k := k) (p := p)] at h1
  have h2 := pow_lt_pow_right₀ (one_lt_valuation_invTRoot (k := k) (p := p) j)
    (Nat.pow_lt_pow_right hp.out.one_lt hij)
  rw [valuation_invTRoot_pow (k := k) (p := p)] at h2; exact not_lt_of_ge h1 h2

/-- `1 < v(ϑ - a_n)` and `v(ϑ - a_n) ^ (p ^ (n + 1)) = v(1 / t)`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem valuation_sub_example14_30PartialSum_pow
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (n : ℕ) :
    letI := w.1
    1 < valuation Kbar (ϑ - algebraMap K₀ Kbar (example14_30PartialSum k p n)) ∧
      valuation Kbar (ϑ - algebraMap K₀ Kbar (example14_30PartialSum k p n)) ^ (p ^ (n + 1)) =
        valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := ratFuncPerfectHullValuativeRel k; let := w.1; have : ValuativeExtension K₀ Kbar := w.2
  have := charP_ratFuncPerfectHull k p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  have hdiff : (ϑ - algebraMap K₀ Kbar (example14_30PartialSum k p n)) ^ p -
      (ϑ - algebraMap K₀ Kbar (example14_30PartialSum k p n)) =
      algebraMap K₀ Kbar (invTRoot k p n) := by
    rw [sub_pow_char]
    have hsum := congrArg (algebraMap K₀ Kbar) (example14_30PartialSum_artinSchreier k p n)
    simp only [map_sub, map_pow] at hsum; linear_combination hϑ - hsum
  obtain ⟨h1, hp_eq⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p) (by
    rw [hdiff, ← mapValueGroupWithZero_valuation (A := K₀), ← map_one (mapValueGroupWithZero K₀ _)]
    exact mapValueGroupWithZero_strictMono (one_lt_valuation_invTRoot n))
  exact ⟨h1, by rw [pow_succ', pow_mul, hp_eq, hdiff, ← map_pow, ← map_pow, invTRoot_pow_p_pow]⟩

/-- `(a_n)` is a pseudo-Cauchy sequence in `k(t)^{1/p^∞}`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem isPseudoCauchy_example14_30PartialSum :
    letI := ratFuncPerfectHullValuativeRel k; IsPseudoCauchy (example14_30PartialSum k p) := by
  let := ratFuncPerfectHullValuativeRel k
  have hval_sub (i j : ℕ) (hij : i < j) :
      valuation K₀ (example14_30PartialSum k p i - example14_30PartialSum k p j) =
        valuation K₀ (invTRoot k p (i + 1)) := by
    rw [← neg_sub (example14_30PartialSum k p j), Valuation.map_neg]
    refine Nat.le_induction ?_ ?_ j hij
    · rw [show example14_30PartialSum k p (i + 1) = example14_30PartialSum k p i +
          invTRoot k p (i + 1) from Finset.sum_range_succ _ i, add_sub_cancel_left]
    · intro m him ih
      rw [show example14_30PartialSum k p (m + 1) = example14_30PartialSum k p m +
          invTRoot k p (m + 1) from Finset.sum_range_succ _ m,
        show example14_30PartialSum k p m + invTRoot k p (m + 1) - example14_30PartialSum k p i =
          invTRoot k p (m + 1) + (example14_30PartialSum k p m - example14_30PartialSum k p i) by
          ring, Valuation.map_add_eq_of_lt_right (valuation K₀)
          (ih.symm ▸ valuation_invTRoot_strictAnti (Nat.lt_succ_of_le him)), ih]
  intro i j l hij hjl; rw [hval_sub j l hjl, hval_sub i j hij]
  exact valuation_invTRoot_strictAnti (Nat.add_lt_add_right hij 1)

/-- Any root `ϑ` of `X^p - X - 1/t` is a pseudo-limit of `(a_n)`
(Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem isPseudoLimit_example14_30PartialSum
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := ratFuncPerfectHullValuativeRel k; letI := w.1; haveI : ValuativeExtension K₀ Kbar := w.2
    IsPseudoLimit (example14_30PartialSum k p) ϑ := by
  let := ratFuncPerfectHullValuativeRel k; let := w.1; have : ValuativeExtension K₀ Kbar := w.2
  intro i j hij; obtain ⟨-, hi_pow⟩ := valuation_sub_example14_30PartialSum_pow w hϑ i
  obtain ⟨hj1, hj_pow⟩ := valuation_sub_example14_30PartialSum_pow w hϑ j
  by_contra hle; push Not at hle
  have h1 := pow_le_pow_left₀ zero_le hle (p ^ (i + 1)); rw [hi_pow] at h1
  have h2 := pow_lt_pow_right₀ hj1 (Nat.pow_lt_pow_right hp.out.one_lt (Nat.add_lt_add_right hij 1))
  rw [hj_pow] at h2; exact not_lt_of_ge h1 h2

private theorem example14_30PartialSum_pow_mem_range {n m : ℕ} (hnm : n ≤ m) :
    ∃ s : RatFunc k, algebraMap (RatFunc k) K₀ s = example14_30PartialSum k p n ^ (p ^ m) := by
  have := charP_ratFuncPerfectHull k p
  induction n with
  | zero => exact ⟨0, by simp [example14_30PartialSum, zero_pow (pow_ne_zero m hp.out.ne_zero)]⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (Nat.le_of_succ_le hnm)
    refine ⟨s + RatFunc.X⁻¹ ^ (p ^ (m - (n + 1))), ?_⟩
    rw [show example14_30PartialSum k p (n + 1) = example14_30PartialSum k p n +
        invTRoot k p (n + 1) from Finset.sum_range_succ _ n, add_pow_char_pow, map_add, hs]
    congr 1; rw [map_pow, ← invTRoot_pow_p_pow (n + 1), ← pow_mul, ← pow_add, Nat.add_sub_of_le hnm]

/-- Unattained infimum: `1 < v(ϑ - b)` for all `b ∈ k(t)^{1/p^∞}`. Together with
`distance_example14_30`, this expresses `dist(ϑ, k(t)^{1/p^∞}) = 0⁻` in Mathlib's multiplicative
convention (Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem one_lt_valuation_sub_example14_30
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (b : K₀) :
    letI := w.1; 1 < valuation Kbar (ϑ - algebraMap K₀ Kbar b) := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k; let := w.1
  have : ValuativeExtension K₀ Kbar := w.2; have := charP_ratFunc k p
  have : ExpChar (RatFunc k) p := .prime hp.out; have := charP_ratFuncPerfectHull k p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  by_contra hle; push Not at hle
  obtain ⟨N, u, hu⟩ := IsPurelyInseparable.pow_mem (RatFunc k) p b
  obtain ⟨s, hs⟩ := example14_30PartialSum_pow_mem_range (k := k) (p := p) (le_refl N)
  let d : K₀ := b - example14_30PartialSum k p N; let c : RatFunc k := u - s
  have hsub (x y : K₀) : (x - y) ^ (p ^ N) = x ^ (p ^ N) - y ^ (p ^ N) :=
    eq_sub_of_add_eq (by rw [← add_pow_char_pow, sub_add_cancel])
  have hd : d ^ (p ^ N) = algebraMap (RatFunc k) K₀ c := by
    dsimp only [d, c]; rw [hsub, ← hu, ← hs, map_sub]; rfl
  have h1 : (ϑ - algebraMap K₀ Kbar b) ^ p - (ϑ - algebraMap K₀ Kbar b) =
      algebraMap K₀ Kbar (invTRoot k p N - (d ^ p - d)) := by
    rw [sub_pow_char]
    have hsum := congrArg (algebraMap K₀ Kbar) (example14_30PartialSum_artinSchreier k p N)
    simp only [d, map_sub, map_pow, sub_pow_char] at hsum ⊢; linear_combination hϑ - hsum
  have hpow_eq : ((ϑ - algebraMap K₀ Kbar b) ^ p - (ϑ - algebraMap K₀ Kbar b)) ^ (p ^ N) =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ - (c ^ p - c))) := by
    rw [h1, ← map_pow]; congr 1
    rw [hsub, hsub, invTRoot_pow_p_pow, ← pow_mul, mul_comm p, pow_mul, hd]
    simp only [map_sub, map_pow]
  have hle_F : valuation (RatFunc k) (RatFunc.X⁻¹ - (c ^ p - c)) ≤ 1 :=
    (mapValueGroupWithZero_strictMono (A := RatFunc k) (B := K₀)).le_iff_le.mp (by
      rw [map_one, mapValueGroupWithZero_valuation]
      refine (mapValueGroupWithZero_strictMono (A := K₀) (B := Kbar)).le_iff_le.mp ?_
      rw [map_one, mapValueGroupWithZero_valuation, ← hpow_eq, map_pow]
      exact pow_le_one₀ zero_le (Valuation.map_sub_le (valuation Kbar)
        (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hle))
  have hX1 := one_lt_valuation_ratFunc_inv_X k
  have hcp_eq : valuation (RatFunc k) (c ^ p - c) = valuation (RatFunc k) RatFunc.X⁻¹ := by
    rw [show c ^ p - c = RatFunc.X⁻¹ - (RatFunc.X⁻¹ - (c ^ p - c)) by ring]
    exact Valuation.map_sub_eq_of_lt_left (valuation (RatFunc k)) (lt_of_le_of_lt hle_F hX1)
  have hval : valuation (RatFunc k) (c ^ p) = valuation (RatFunc k) RatFunc.X⁻¹ := by
    rw [map_pow]
    exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (p := p)
      (hcp_eq.symm ▸ hX1)).2.trans hcp_eq
  have := ratFuncValuation_compatible k; let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hValued : v (c ^ p) = WithZero.exp (1 : ℤ) := by
    rw [← valued_ratFunc_inv_X k]
    exact le_antisymm (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hval.le))
      (v.vle_iff_le.mp ((valuation (RatFunc k)).vle_iff_le.mpr hval.ge))
  have hlog := congrArg WithZero.log hValued
  rw [map_pow, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at hlog
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.out.two_le
  have hle1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨WithZero.log (v c), hlog.symm⟩
  omega

/-- `distance ϑ = LowerSet.Iic 1` over `k(t)^{1/p^∞}`. Together with the unattained infimum
`one_lt_valuation_sub_example14_30`, this expresses `dist(ϑ, k(t)^{1/p^∞}) = 0⁻` in Mathlib's
multiplicative convention (Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem distance_example14_30
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := w.1; distance (K := K₀) ϑ = LowerSet.Iic 1 := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k; let := w.1
  have : ValuativeExtension K₀ Kbar := w.2
  have : Algebra.IsAlgebraic (RatFunc k) Kbar := Algebra.IsAlgebraic.trans (RatFunc k) K₀ Kbar
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨fun _ ⟨b, hb⟩ ↦ hb ▸
    (one_lt_valuation_sub_example14_30 w hϑ b).le, fun γ hγ ↦ ?_⟩).symm
  exact glb_one_of_approx (F := RatFunc k) (L := K₀) (Lbar := Kbar) (p := p) (a := RatFunc.X⁻¹)
    (ϑ := ϑ) (fun _ hx ↦ valuation_ratFunc_inv_X_le_of_one_lt k hx)
    (fun n ↦ ⟨example14_30PartialSum k p n, by
      rw [IsScalarTower.algebraMap_apply (RatFunc k) K₀]
      exact (valuation_sub_example14_30PartialSum_pow w hϑ n).2⟩) hγ

/-- `distance ϑ` is idempotent over `k(t)^{1/p^∞}` (Kuhlmann, §14.9, Example 14.30, pp. 375–377). -/
theorem isIdempotentDistance_example14_30
    (w : letI := ratFuncPerfectHullValuativeRel k; extensions K₀ Kbar) {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := w.1; IsIdempotentDistance (K := K₀) p ϑ := by
  let := w.1; intro γ hγ; rw [distance_example14_30 w hϑ] at hγ ⊢
  exact pow_le_one₀ zero_le (Set.mem_Iic.mp hγ)

end Approx

end ValuativeRel
