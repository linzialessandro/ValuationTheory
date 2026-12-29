/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_30Approx

/-!
# Example 14.30: closing remark on polynomial limits (Kuhlmann, §14.9)

Formalizes the closing remark of **Kuhlmann, *Valuation Theory*, §14.9, Example 14.30**
(pp. 376–377). In the setting of that example, `K = k(t)^{1/p^∞}` is the perfect hull of
`k(t)` with the unique extension of the `t`-adic valuation.

* For every `n`, a root of `X^p - X - 1/t^{p^{n+1}}` generates a nontrivial immediate
  extension of `K`. The argument is the reduction `ϑ ↦ ϑ - t^{-p^n}`, which lowers the
  exponent until the already-treated equation `X^p - X = 1/t` is reached.
* For every `n`, a root of `Y^p - t^{n(p-1)} Y - 1/t` likewise generates a nontrivial
  immediate extension of `K`. The substitution `Y = t^n Z` rewrites the equation as
  `Z^p - Z = t^{-(np+1)}`, and `p` does not divide `np+1`.
* The limit polynomial `Y^p - 1/t` does not induce a nontrivial extension of `K`, because
  `K` is perfect.

Immediacy uses `[IsAlgClosed k]`, matching the existing Example 14.30 files: that
hypothesis makes the residue field of `K` algebraically closed.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.30 (pp. 376–377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel RatFunc

universe u

namespace ValuativeRel

section Example14_30Remark

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation "K" => ratFuncPerfectHull k
local notation "Kbar" => AlgebraicClosure (ratFuncPerfectHull k)

/-- The image of `t` in `K = k(t)^{1/p^∞}` (Kuhlmann, §14.9, Example 14.30). -/
noncomputable def ratFuncPerfectHullT : K :=
  algebraMap (RatFunc k) K RatFunc.X

private theorem example14_30r_t_ne_zero : ratFuncPerfectHullT (k := k) ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap (RatFunc k) K).injective).mpr RatFunc.X_ne_zero

private theorem example14_30r_t_pow_ne_zero (n : ℕ) :
    ratFuncPerfectHullT (k := k) ^ n ≠ 0 :=
  pow_ne_zero n example14_30r_t_ne_zero

private theorem example14_30r_inv_t :
    (ratFuncPerfectHullT (k := k))⁻¹ = algebraMap (RatFunc k) K RatFunc.X⁻¹ := by
  rw [ratFuncPerfectHullT, map_inv₀]

private theorem example14_30r_inv_t_pow (m : ℕ) :
    (ratFuncPerfectHullT (k := k))⁻¹ ^ m =
      algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m) := by
  rw [example14_30r_inv_t, ← map_pow]

private theorem example14_30r_not_dvd_np_add_one (n : ℕ) : ¬ p ∣ n * p + 1 := by
  intro h
  have hnp : p ∣ n * p := dvd_mul_left p n
  exact hp.out.not_dvd_one ((Nat.dvd_add_iff_right hnp).mpr h)

/-- The Artin–Schreier root `Z = t^{-n} Y` attached to a root of
`Y^p - t^{n(p-1)} Y - 1/t` (Kuhlmann, §14.9, Example 14.30). -/
noncomputable def example14_30RemarkScaledRoot (n : ℕ) (ϑ : Kbar) : Kbar :=
  ϑ / algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ n)

private theorem example14_30r_scaledRoot_mul (n : ℕ) (ϑ : Kbar) :
    example14_30RemarkScaledRoot (k := k) n ϑ *
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ n) = ϑ :=
  div_mul_cancel₀ ϑ ((map_ne_zero_iff _ (algebraMap K Kbar).injective).mpr
    (example14_30r_t_pow_ne_zero n))

omit [CharP k p] in
/-- The substitution `Y = t^n Z` turns `Y^p - t^{n(p-1)} Y = 1/t` into
`Z^p - Z = t^{-(np+1)}` (Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem example14_30RemarkScaledRoot_artinSchreier {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p -
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ (n * (p - 1))) * ϑ =
      algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    example14_30RemarkScaledRoot (k := k) n ϑ ^ p -
        example14_30RemarkScaledRoot (k := k) n ϑ =
      algebraMap K Kbar
        (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (n * p + 1))) := by
  let tK := ratFuncPerfectHullT (k := k)
  let ζ := example14_30RemarkScaledRoot (k := k) n ϑ
  have hϑζ : ϑ = ζ * algebraMap K Kbar (tK ^ n) :=
    (example14_30r_scaledRoot_mul n ϑ).symm
  have hpow : n * (p - 1) + n = n * p := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_lt.le]
  have hcoeff :
      algebraMap K Kbar (tK ^ (n * (p - 1))) * algebraMap K Kbar (tK ^ n) =
        algebraMap K Kbar (tK ^ (n * p)) := by
    rw [← map_mul, ← pow_add, hpow]
  have hmain : (ζ ^ p - ζ) * algebraMap K Kbar (tK ^ (n * p)) =
      algebraMap K Kbar tK⁻¹ := by
    calc (ζ ^ p - ζ) * algebraMap K Kbar (tK ^ (n * p))
        _ = ζ ^ p * algebraMap K Kbar (tK ^ (n * p)) -
              ζ * algebraMap K Kbar (tK ^ (n * p)) := by ring
        _ = ϑ ^ p - algebraMap K Kbar (tK ^ (n * (p - 1))) * ϑ := by
              rw [hϑζ, mul_pow, ← map_pow (algebraMap K Kbar), ← pow_mul, ← hcoeff]
              ring
        _ = algebraMap K Kbar tK⁻¹ := hϑ
  have htnp : algebraMap K Kbar (tK ^ (n * p)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K Kbar).injective).mpr
      (example14_30r_t_pow_ne_zero (n * p))
  have hζ : ζ ^ p - ζ =
      algebraMap K Kbar tK⁻¹ / algebraMap K Kbar (tK ^ (n * p)) :=
    (eq_div_iff htnp).mpr hmain
  have hdiv : tK⁻¹ / tK ^ (n * p) = tK⁻¹ ^ (n * p + 1) := by
    rw [div_eq_mul_inv, ← inv_pow, pow_succ']
  rw [hζ, ← map_div₀, hdiv, example14_30r_inv_t_pow]

private theorem example14_30r_adjoin_scaledRoot_eq {n : ℕ} {ϑ : Kbar} :
    K⟮ϑ⟯ = K⟮example14_30RemarkScaledRoot (k := k) n ϑ⟯ := by
  refine le_antisymm ?_ ?_
  · refine adjoin_simple_le_iff.mpr ?_
    have hmem : example14_30RemarkScaledRoot (k := k) n ϑ *
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ n) ∈
        K⟮example14_30RemarkScaledRoot (k := k) n ϑ⟯ :=
      mul_mem (mem_adjoin_simple_self K _) (IntermediateField.algebraMap_mem _ _)
    rwa [example14_30r_scaledRoot_mul] at hmem
  · rw [adjoin_simple_le_iff]
    exact div_mem (mem_adjoin_simple_self K ϑ) (IntermediateField.algebraMap_mem _ _)

/-! ### The family `X^p - X - 1/t^{p^{n+1}}` -/

omit hp [CharP k p] in
private theorem example14_30r_inv_pow_p (m : ℕ) :
    (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m)) ^ p =
      algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (m * p)) := by
  rw [← map_pow, ← pow_mul]

private theorem example14_30r_pow_p_shift {m : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (m * p)))) :
    (ϑ - algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m))) ^ p -
        (ϑ - algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m))) =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m)) := by
  have := charP_ratFuncPerfectHull k p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K Kbar).injective p
  set a : K := algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ m)
  have ha : a ^ p = algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (m * p)) :=
    example14_30r_inv_pow_p m
  rw [sub_pow_char]
  have hmap : algebraMap K Kbar a ^ p =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (m * p))) := by
    rw [← map_pow, ha]
  linear_combination hϑ - hmap

private theorem example14_30r_adjoin_sub_mem {ϑ : Kbar} (a : K) :
    K⟮ϑ - algebraMap K Kbar a⟯ = K⟮ϑ⟯ := by
  refine le_antisymm ?_ ?_
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self K ϑ) (IntermediateField.algebraMap_mem _ _)
  · refine adjoin_simple_le_iff.mpr ?_
    have hmem : (ϑ - algebraMap K Kbar a) + algebraMap K Kbar a ∈
        K⟮ϑ - algebraMap K Kbar a⟯ :=
      add_mem (mem_adjoin_simple_self K _) (IntermediateField.algebraMap_mem _ _)
    convert hmem using 1
    ring

/-- After shifts, a root of `X^p - X = 1/t^{p^{n+1}}` yields a root of
`X^p - X = 1/t` generating the same extension (Kuhlmann, §14.9, Example 14.30). -/
theorem exists_artinSchreier_root_of_example14_30RemarkPow {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1))))) :
    ∃ η : Kbar,
      η ^ p - η = algebraMap K Kbar (algebraMap (RatFunc k) K RatFunc.X⁻¹) ∧
        K⟮η⟯ = K⟮ϑ⟯ := by
  induction n generalizing ϑ with
  | zero =>
    let a : K := algebraMap (RatFunc k) K RatFunc.X⁻¹
    let η : Kbar := ϑ - algebraMap K Kbar a
    have hshift := example14_30r_pow_p_shift (m := 1) (ϑ := ϑ) (by
      simpa [pow_one] using hϑ)
    refine ⟨η, ?_, example14_30r_adjoin_sub_mem a⟩
    simpa [η, a, pow_one] using hshift
  | succ n ih =>
    let a : K := algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1)))
    let ϑ' : Kbar := ϑ - algebraMap K Kbar a
    have hexp : p ^ (n + 1 + 1) = p ^ (n + 1) * p := pow_succ _ _
    have hϑ' : ϑ' ^ p - ϑ' =
        algebraMap K Kbar
          (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1)))) :=
      example14_30r_pow_p_shift (m := p ^ (n + 1)) (ϑ := ϑ) (by
        simpa [hexp] using hϑ)
    obtain ⟨η, hη, hadj⟩ := ih hϑ'
    exact ⟨η, hη, hadj.trans (example14_30r_adjoin_sub_mem a)⟩

/-- A root of `X^p - X - 1/t^{p^{n+1}}` does not lie in `K`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem not_mem_ratFuncPerfectHull_of_example14_30RemarkPow {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1))))) :
    ϑ ∉ (⊥ : IntermediateField K Kbar) := by
  obtain ⟨η, hη, hadj⟩ := exists_artinSchreier_root_of_example14_30RemarkPow hϑ
  intro hmem
  have hηK : η ∈ (⊥ : IntermediateField K Kbar) := by
    have : η ∈ K⟮ϑ⟯ := by
      rw [← hadj]
      exact mem_adjoin_simple_self K η
    rwa [adjoin_simple_eq_bot_iff.mpr hmem] at this
  exact not_mem_ratFuncPerfectHull_of_artinSchreier_inv_pow (m := 1)
    hp.out.not_dvd_one (by simpa using hη) hηK

/-- `[K(ϑ) : K] = p` for a root `ϑ` of `X^p - X - 1/t^{p^{n+1}}`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem finrank_ratFuncPerfectHull_example14_30RemarkPow {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1))))) :
    Module.finrank K K⟮ϑ⟯ = p := by
  obtain ⟨η, hη, hadj⟩ := exists_artinSchreier_root_of_example14_30RemarkPow hϑ
  rw [← hadj]
  exact finrank_ratFuncPerfectHull_artinSchreier_inv_pow (m := 1)
    hp.out.not_dvd_one (by simpa using hη)

/-- The `t`-adic valuation of `K` extends uniquely to `K(ϑ)` for a root `ϑ` of
`X^p - X - 1/t^{p^{n+1}}` (Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem subsingleton_extensions_ratFuncPerfectHull_example14_30RemarkPow {n : ℕ}
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1))))) :
    letI := ratFuncPerfectHullValuativeRel k; Subsingleton (extensions K K⟮ϑ⟯) := by
  obtain ⟨η, hη, hadj⟩ := exists_artinSchreier_root_of_example14_30RemarkPow hϑ
  rw [← hadj]
  exact subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow (m := 1)
    hp.out.not_dvd_one (by simpa using hη)

/-- Over `K = k(t)^{1/p^∞}` with `k` algebraically closed, adjoining a root of
`X^p - X - 1/t^{p^{n+1}}` is immediate (Kuhlmann, §14.9, Example 14.30, pp. 376–377).
The hypothesis `[IsAlgClosed k]` is the same extra hypothesis used by the existing
Example 14.30 immediacy theorems. -/
theorem isImmediate_ratFuncPerfectHull_example14_30RemarkPow [IsAlgClosed k] {n : ℕ}
    {ϑ : Kbar}
    (hϑ : ϑ ^ p - ϑ =
      algebraMap K Kbar (algebraMap (RatFunc k) K (RatFunc.X⁻¹ ^ (p ^ (n + 1)))))
    (v : letI := ratFuncPerfectHullValuativeRel k; extensions K K⟮ϑ⟯) :
    letI := ratFuncPerfectHullValuativeRel k; letI := v.1
    haveI : ValuativeExtension K K⟮ϑ⟯ := v.2
    ValuativeExtension.IsImmediate K K⟮ϑ⟯ := by
  obtain ⟨η, hη, hadj⟩ := exists_artinSchreier_root_of_example14_30RemarkPow hϑ
  let := ratFuncPerfectHullValuativeRel k
  revert v
  rw [← hadj]
  intro v
  exact isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow (m := 1)
    hp.out.not_dvd_one (by simpa using hη) v

/-! ### The family `Y^p - t^{n(p-1)} Y - 1/t` -/

/-- A root of `Y^p - t^{n(p-1)} Y - 1/t` does not lie in `K`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem not_mem_ratFuncPerfectHull_of_example14_30Remark {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p -
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ (n * (p - 1))) * ϑ =
      algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    ϑ ∉ (⊥ : IntermediateField K Kbar) := by
  intro hmem
  have hζ : example14_30RemarkScaledRoot (k := k) n ϑ ∈
      (⊥ : IntermediateField K Kbar) :=
    div_mem hmem (IntermediateField.algebraMap_mem _ _)
  exact not_mem_ratFuncPerfectHull_of_artinSchreier_inv_pow
    (example14_30r_not_dvd_np_add_one n)
    (example14_30RemarkScaledRoot_artinSchreier hϑ) hζ

/-- `[K(ϑ) : K] = p` for a root `ϑ` of `Y^p - t^{n(p-1)} Y - 1/t`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem finrank_ratFuncPerfectHull_example14_30Remark {n : ℕ} {ϑ : Kbar}
    (hϑ : ϑ ^ p -
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ (n * (p - 1))) * ϑ =
      algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    Module.finrank K K⟮ϑ⟯ = p := by
  rw [example14_30r_adjoin_scaledRoot_eq (n := n) (ϑ := ϑ)]
  exact finrank_ratFuncPerfectHull_artinSchreier_inv_pow
    (example14_30r_not_dvd_np_add_one n)
    (example14_30RemarkScaledRoot_artinSchreier hϑ)

/-- The `t`-adic valuation of `K` extends uniquely to `K(ϑ)` for a root `ϑ` of
`Y^p - t^{n(p-1)} Y - 1/t` (Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem subsingleton_extensions_ratFuncPerfectHull_example14_30Remark {n : ℕ}
    {ϑ : Kbar}
    (hϑ : ϑ ^ p -
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ (n * (p - 1))) * ϑ =
      algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    letI := ratFuncPerfectHullValuativeRel k; Subsingleton (extensions K K⟮ϑ⟯) := by
  rw [example14_30r_adjoin_scaledRoot_eq (n := n) (ϑ := ϑ)]
  exact subsingleton_extensions_ratFuncPerfectHull_artinSchreier_inv_pow
    (example14_30r_not_dvd_np_add_one n)
    (example14_30RemarkScaledRoot_artinSchreier hϑ)

/-- Over `K = k(t)^{1/p^∞}` with `k` algebraically closed, adjoining a root of
`Y^p - t^{n(p-1)} Y - 1/t` is immediate
(Kuhlmann, §14.9, Example 14.30, pp. 376–377).
The hypothesis `[IsAlgClosed k]` is the same extra hypothesis used by the existing
Example 14.30 immediacy theorems. -/
theorem isImmediate_ratFuncPerfectHull_example14_30Remark [IsAlgClosed k] {n : ℕ}
    {ϑ : Kbar}
    (hϑ : ϑ ^ p -
        algebraMap K Kbar (ratFuncPerfectHullT (k := k) ^ (n * (p - 1))) * ϑ =
      algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹)
    (v : letI := ratFuncPerfectHullValuativeRel k; extensions K K⟮ϑ⟯) :
    letI := ratFuncPerfectHullValuativeRel k; letI := v.1
    haveI : ValuativeExtension K K⟮ϑ⟯ := v.2
    ValuativeExtension.IsImmediate K K⟮ϑ⟯ := by
  let := ratFuncPerfectHullValuativeRel k
  have heq := example14_30r_adjoin_scaledRoot_eq (k := k) (n := n) (ϑ := ϑ)
  revert v
  rw [heq]
  intro v
  exact isImmediate_ratFuncPerfectHull_artinSchreier_inv_pow
    (example14_30r_not_dvd_np_add_one n)
    (example14_30RemarkScaledRoot_artinSchreier hϑ) v

/-! ### The perfect limit `Y^p - 1/t` -/

/-- Every root of `Y^p - 1/t` lies in `K = k(t)^{1/p^∞}`, since `K` is perfect
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem mem_ratFuncPerfectHull_of_pow_eq_inv_t {ϑ : Kbar}
    (hϑ : ϑ ^ p = algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    ϑ ∈ (⊥ : IntermediateField K Kbar) :=
  not_exists_purelyInseparable_ratFuncPerfectHull ϑ ⟨_, hϑ.symm⟩

/-- Adjoining a root of `Y^p - 1/t` yields the trivial extension of `K`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem adjoin_eq_bot_of_pow_eq_inv_t {ϑ : Kbar}
    (hϑ : ϑ ^ p = algebraMap K Kbar (ratFuncPerfectHullT (k := k))⁻¹) :
    K⟮ϑ⟯ = ⊥ :=
  adjoin_simple_eq_bot_iff.mpr (mem_ratFuncPerfectHull_of_pow_eq_inv_t hϑ)

/-- The limit polynomial `Y^p - 1/t` has a root already in `K`
(Kuhlmann, §14.9, Example 14.30, pp. 376–377). -/
theorem exists_mem_ratFuncPerfectHull_pow_eq_inv_t :
    ∃ y : K, y ^ p = (ratFuncPerfectHullT (k := k))⁻¹ :=
  exists_pow_p_ratFuncPerfectHull k p _

end Example14_30Remark

end ValuativeRel
