/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Eta
public import ValuationTheory.Tame.ArtinSchreierDefect
public import ValuationTheory.Defect.Basic

/-!
# Example 14.32: Dependent Artin–Schreier defect extension over `K = K₀(x)` (Kuhlmann, §14.9)

Formalizes the dependent Artin–Schreier defect extension `X^p - X - (η/x)^p` over
`K = K₀(x)` in **Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377):
`ApproxEquiv ϑ (η/x)`, `dist(ϑ, K) = (-vx + vK₀)⁺`, `¬ IsIdempotentDistance p ϑ`,
and the closing remark that `dist(ϑ, K)` in `vK̃` is neither `H'⁻` nor `H'⁺` for any
subgroup `H'`. Unique valuation extension (`subsingleton_extensions_example14_32_theta`)
is proved in `Example14_32Composite.lean`, while `IsImmediate`, `defect = p`, and the
`vK` cut equality are proved in `Example14_32Immediate.lean`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_32Theta

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

private theorem example14_32_ratFunc_X_ne_zero (k : Type u) [Field k] :
    (RatFunc.X : RatFunc (example14_32Base k)) ≠ 0 :=
  fun h0 ↦ WithZero.exp_ne_zero (by rw [← valued_ratFunc_X (example14_32Base k), h0, map_zero])

omit hp [CharP k p] in
/-- `(η / x) ^ p = (1 / t) * x⁻¹ ^ p` lies in `K₁ = K₀(x)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem example14_32Theta_rhs_eq {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) :
    (η / algebraMap K₁ Kbar RatFunc.X) ^ p =
      algebraMap K₁ Kbar
        (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) * RatFunc.X⁻¹ ^ p) := by
  rw [div_pow, hη, map_mul, map_pow, div_eq_mul_inv, ← inv_pow, ← map_inv₀]

private theorem example14_32_mem_baseSubgroup_lt_valuation_inv_X
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar)
    {β : letI := w.1; (ValueGroupWithZero Kbar)ˣ}
    (hβ : letI := w.1; β ∈ example14_32BaseSubgroup (k := k) w) :
    letI := w.1
    (β : ValueGroupWithZero Kbar) < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  obtain ⟨a, ha0, ha⟩ :=
    (example14_32_mem_baseSubgroup_iff w β⁻¹).mp (Subgroup.inv_mem _ hβ)
  have hlt : valuation Kbar (algebraMap K₁ Kbar RatFunc.X) < (β⁻¹ : ValueGroupWithZero Kbar) := by
    rw [← Units.val_inv_eq_inv_val, ← ha,
      ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
      ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
    exact mapValueGroupWithZero_strictMono (valuation_ratFunc_X_lt_of_mem_base k ha0)
  have h1 := mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr β.ne_zero)
  rw [mul_inv_cancel₀ β.ne_zero] at h1
  have hvXinv_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))))
  have h2 := mul_lt_mul_of_pos_right h1 hvXinv_pos
  rw [mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel₀ (example14_32_ratFunc_X_ne_zero k),
    map_one, map_one, mul_one, one_mul] at h2
  exact h2

private theorem example14_32_valuation_theta_eq
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := w.1
    valuation Kbar ϑ =
      valuation Kbar η * valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) := by
  let := w.1
  obtain ⟨hne, hη_mem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη 0
  let uη : (ValueGroupWithZero Kbar)ˣ :=
    Units.mk0 (valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ 0)))
      ((Valuation.ne_zero_iff _).mpr hne)
  have huη_mem : uη ∈ example14_32BaseSubgroup (k := k) w := hη_mem
  have huη_val : (uη : ValueGroupWithZero Kbar) = valuation Kbar η := by simp [uη]
  have hlt_inv := example14_32_mem_baseSubgroup_lt_valuation_inv_X w (Subgroup.inv_mem _ huη_mem)
  have hgt1 : 1 < valuation Kbar (η / algebraMap K₁ Kbar RatFunc.X) := by
    have h1 := mul_lt_mul_of_pos_left hlt_inv (zero_lt_iff.mpr uη.ne_zero)
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, huη_val,
      ← map_mul, map_inv₀ (algebraMap K₁ Kbar), ← div_eq_mul_inv] at h1
    exact h1
  have hpow_gt1 : 1 < valuation Kbar (ϑ ^ p - ϑ) := by
    rw [hϑ, map_pow]
    exact one_lt_pow₀ hgt1 hp.out.ne_zero
  have hpow_eq := (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier hpow_gt1).2
  rw [hϑ, map_pow] at hpow_eq
  have heq := (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp hpow_eq
  rw [heq, div_eq_mul_inv, ← map_inv₀ (algebraMap K₁ Kbar), map_mul]

/-- `v(ϑ - η / x) < v(x⁻¹) * β` for every `β ∈ H` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuation_theta_sub_eta_div_X_lt
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    {β : letI := w.1; (ValueGroupWithZero Kbar)ˣ}
    (hβ : letI := w.1; β ∈ example14_32BaseSubgroup (k := k) w) :
    letI := w.1
    valuation Kbar (ϑ - η / algebraMap K₁ Kbar RatFunc.X) <
      valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) * (β : ValueGroupWithZero Kbar) := by
  let := w.1
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₁ Kbar).injective p
  have hdiff_pow : (ϑ - η / algebraMap K₁ Kbar RatFunc.X) ^ p = ϑ := by
    rw [sub_pow_char]; linear_combination hϑ
  obtain ⟨hne, hη_mem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη 0
  let uη : (ValueGroupWithZero Kbar)ˣ :=
    Units.mk0 (valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ 0)))
      ((Valuation.ne_zero_iff _).mpr hne)
  have huη_val : (uη : ValueGroupWithZero Kbar) = valuation Kbar η := by simp [uη]
  let vXinv : ValueGroupWithZero Kbar := valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹)
  have hvXinv_gt1 : 1 < vXinv := by
    simpa [vXinv] using example14_32_mem_baseSubgroup_lt_valuation_inv_X w (Subgroup.one_mem _)
  have hvXinv_le : vXinv ≤ vXinv ^ (p - 1) := by
    rcases eq_or_lt_of_le hp.out.two_le with hp2 | hp2
    · rw [← hp2]; simp
    · exact (lt_self_pow₀ hvXinv_gt1 (by omega)).le
  have hγ_mem : uη * (β ^ p)⁻¹ ∈ example14_32BaseSubgroup (k := k) w :=
    Subgroup.mul_mem _ hη_mem (Subgroup.inv_mem _ (Subgroup.pow_mem _ hβ p))
  have h1 : ((uη * (β ^ p)⁻¹ : (ValueGroupWithZero Kbar)ˣ) : ValueGroupWithZero Kbar) <
      vXinv ^ (p - 1) :=
    (example14_32_mem_baseSubgroup_lt_valuation_inv_X w hγ_mem).trans_le hvXinv_le
  have h2 := mul_lt_mul_of_pos_right h1 (zero_lt_iff.mpr (β ^ p).ne_zero)
  rw [← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one, huη_val,
    Units.val_pow_eq_pow_val] at h2
  have h3 := mul_lt_mul_of_pos_left h2 (lt_trans zero_lt_one hvXinv_gt1)
  have hpow_lt : valuation Kbar (ϑ - η / algebraMap K₁ Kbar RatFunc.X) ^ p <
      (vXinv * (β : ValueGroupWithZero Kbar)) ^ p := by
    rw [← map_pow, hdiff_pow, example14_32_valuation_theta_eq w hη hϑ,
      mul_comm (valuation Kbar η), mul_pow]
    rwa [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.one_le] at h3
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge p) hpow_lt

private theorem example14_32_exists_baseSubgroup_le_valuation_eta_sub
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (g : K₁) :
    letI := w.1
    ∃ β : (ValueGroupWithZero Kbar)ˣ, β ∈ example14_32BaseSubgroup (k := k) w ∧
      (β : ValueGroupWithZero Kbar) ≤ valuation Kbar (η - algebraMap K₁ Kbar g) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  rcases example14_32_ratFunc_trichotomy k g with hgt | ⟨c, hlt_c⟩
  · obtain ⟨_, hη_mem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη 0
    obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w _).mp hη_mem
    have hlt : valuation Kbar η < valuation Kbar (algebraMap K₁ Kbar g) := by
      have ha' : valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ a)) = valuation Kbar η := by
        simpa using ha
      rw [← ha', ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
      exact mapValueGroupWithZero_strictMono (hgt a ha0)
    have heq : valuation Kbar (η - algebraMap K₁ Kbar g) =
        valuation Kbar (algebraMap K₁ Kbar g) := by
      rw [← neg_sub (algebraMap K₁ Kbar g) η, Valuation.map_neg]
      exact Valuation.map_sub_eq_of_lt_left (valuation Kbar) hlt
    exact ⟨_, hη_mem, by simpa [heq] using hlt.le⟩
  · obtain ⟨_, hmem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη c
    obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w _).mp hmem
    rw [Units.val_mk0] at ha
    have hlt : valuation Kbar (algebraMap K₁ Kbar (g - algebraMap K₀ K₁ c)) <
        valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) := by
      rw [← ha, ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
      exact mapValueGroupWithZero_strictMono (hlt_c a ha0)
    have heq : valuation Kbar (η - algebraMap K₁ Kbar g) =
        valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) := by
      rw [show η - algebraMap K₁ Kbar g =
          (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) -
            algebraMap K₁ Kbar (g - algebraMap K₀ K₁ c) by rw [map_sub]; ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation Kbar) hlt
    exact ⟨_, hmem, by rw [Units.val_mk0, heq]⟩

/-- For every `f ∈ K₁`, `v(ϑ - f) = v(x⁻¹) * v(η - x * f)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuation_sub_example14_32Theta_eq
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) (f : K₁) :
    letI := w.1
    valuation Kbar (ϑ - algebraMap K₁ Kbar f) =
      valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) *
        valuation Kbar (η - algebraMap K₁ Kbar (RatFunc.X * f)) := by
  let := w.1
  have hXbar0 : algebraMap K₁ Kbar RatFunc.X ≠ 0 :=
    (_root_.map_ne_zero _).mpr (example14_32_ratFunc_X_ne_zero k)
  have hsplit : η / algebraMap K₁ Kbar RatFunc.X - algebraMap K₁ Kbar f =
      algebraMap K₁ Kbar RatFunc.X⁻¹ * (η - algebraMap K₁ Kbar (RatFunc.X * f)) := by
    rw [map_inv₀, map_mul, mul_sub, inv_mul_cancel_left₀ hXbar0, div_eq_inv_mul]
  have hv_eq : valuation Kbar (η / algebraMap K₁ Kbar RatFunc.X - algebraMap K₁ Kbar f) =
      valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) *
        valuation Kbar (η - algebraMap K₁ Kbar (RatFunc.X * f)) := by
    rw [hsplit, map_mul]
  obtain ⟨β, hβ, hβle⟩ :=
    example14_32_exists_baseSubgroup_le_valuation_eta_sub w hη (RatFunc.X * f)
  have hvXinv_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))))
  have hlt : valuation Kbar (ϑ - η / algebraMap K₁ Kbar RatFunc.X) <
      valuation Kbar (η / algebraMap K₁ Kbar RatFunc.X - algebraMap K₁ Kbar f) := by
    rw [hv_eq]
    rcases eq_or_lt_of_le hβle with hEq | hLt
    · rw [← hEq]; exact valuation_theta_sub_eta_div_X_lt w hη hϑ hβ
    · exact (valuation_theta_sub_eta_div_X_lt w hη hϑ hβ).trans
        (mul_lt_mul_of_pos_left hLt hvXinv_pos)
  rw [← hv_eq, show ϑ - algebraMap K₁ Kbar f =
      (ϑ - η / algebraMap K₁ Kbar RatFunc.X) +
        (η / algebraMap K₁ Kbar RatFunc.X - algebraMap K₁ Kbar f) by ring]
  exact Valuation.map_add_eq_of_lt_right (valuation Kbar) hlt

/-- `ϑ ∉ K₁` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem not_mem_example14_32_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    ϑ ∉ (⊥ : IntermediateField K₁ Kbar) := by
  intro hmem
  obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hmem
  let := example14_32ValuativeRel k
  let w : extensions K₁ Kbar := Classical.choice (instNonemptyExtensions K₁ Kbar)
  let := w.1
  have h0 : valuation Kbar (ϑ - algebraMap K₁ Kbar f) = 0 := by rw [hf, sub_self, map_zero]
  rw [valuation_sub_example14_32Theta_eq w hη hϑ f] at h0
  obtain ⟨β, -, hβle⟩ :=
    example14_32_exists_baseSubgroup_le_valuation_eta_sub w hη (RatFunc.X * f)
  rcases mul_eq_zero.mp h0 with h1 | h2
  · exact (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))
      ((_root_.map_eq_zero _).mp ((Valuation.zero_iff _).mp h1))
  · rw [h2] at hβle
    exact not_lt_of_ge hβle (zero_lt_iff.mpr β.ne_zero)

/-- `[K₁(ϑ) : K₁] = p` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem finrank_example14_32_theta {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    Module.finrank K₁ K₁⟮ϑ⟯ = p := by
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  exact (finrank_adjoin_eq_prime_of_artinSchreier
    (hϑ.trans (example14_32Theta_rhs_eq hη))
    (not_mem_example14_32_theta hη hϑ)).1

/-- The shifted cut `(-vx + vK₀)⁺` in Mathlib's multiplicative notation
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
noncomputable def example14_32ThetaCut
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) :
    letI := w.1; LowerSet (ValueGroupWithZero Kbar) :=
  letI := w.1
  { carrier := { γ | ∀ β ∈ example14_32BaseSubgroup (k := k) w,
      γ < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) * (β : ValueGroupWithZero Kbar) }
    lower' := fun _ _ hle h β hβ ↦ lt_of_le_of_lt hle (h β hβ) }

/-- Helper for Kuhlmann Example 14.32. -/
@[simp]
theorem mem_example14_32ThetaCut_iff
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar)
    {γ : letI := w.1; ValueGroupWithZero Kbar} :
    letI := w.1
    γ ∈ example14_32ThetaCut (k := k) w ↔
      ∀ β ∈ example14_32BaseSubgroup (k := k) w,
        γ < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) * (β : ValueGroupWithZero Kbar) :=
  Iff.rfl

/-- `dist(ϑ, K₁) = (-vx + vK₀)⁺` in Mathlib's multiplicative convention
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem distance_example14_32Theta [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := w.1
    distance (K := K₁) ϑ = example14_32ThetaCut (k := k) w := by
  let := w.1
  have hvXinv_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))))
  refine le_antisymm ?_ ?_
  · intro γ hγ β hβ
    obtain ⟨c, hc⟩ := exists_valuation_eta_sub_lt_of_mem_baseSubgroup w hη hβ
    have hmul : RatFunc.X * (RatFunc.X⁻¹ * algebraMap K₀ K₁ c) = algebraMap K₀ K₁ c := by
      rw [← mul_assoc, mul_inv_cancel₀ (example14_32_ratFunc_X_ne_zero k), one_mul]
    have hle := hγ (RatFunc.X⁻¹ * algebraMap K₀ K₁ c)
    rw [valuation_sub_example14_32Theta_eq w hη hϑ, hmul] at hle
    exact hle.trans_lt (mul_lt_mul_of_pos_left hc hvXinv_pos)
  · intro γ hγ f
    rw [valuation_sub_example14_32Theta_eq w hη hϑ]
    obtain ⟨β, hβ, hβle⟩ :=
      example14_32_exists_baseSubgroup_le_valuation_eta_sub w hη (RatFunc.X * f)
    rcases eq_or_lt_of_le hβle with hEq | hLt
    · rw [← hEq]; exact (hγ β hβ).le
    · exact ((hγ β hβ).trans (mul_lt_mul_of_pos_left hLt hvXinv_pos)).le

/-- `ϑ ~_{K₁} η / x` (Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem approxEquiv_example14_32Theta [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := w.1
    ApproxEquiv (K := K₁) ϑ (η / algebraMap K₁ Kbar RatFunc.X) := by
  let := w.1
  have hvXinv_pos : 0 < valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero (example14_32_ratFunc_X_ne_zero k))))
  refine ⟨?_, fun f ↦ ?_⟩
  · rw [distance_example14_32Theta w hη hϑ]
    intro β hβ
    exact valuation_theta_sub_eta_div_X_lt w hη hϑ hβ
  · rw [valuation_sub_example14_32Theta_eq w hη hϑ]
    obtain ⟨β, hβ, hβle⟩ :=
      example14_32_exists_baseSubgroup_le_valuation_eta_sub w hη (RatFunc.X * f)
    rcases eq_or_lt_of_le hβle with hEq | hLt
    · rw [← hEq]; exact valuation_theta_sub_eta_div_X_lt w hη hϑ hβ
    · exact (valuation_theta_sub_eta_div_X_lt w hη hϑ hβ).trans
        (mul_lt_mul_of_pos_left hLt hvXinv_pos)

/-- `dist(ϑ, K₁)` is not idempotent (`p · dist ≠ dist` additively;
Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem not_isIdempotentDistance_example14_32Theta [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p) :
    letI := w.1
    ¬ IsIdempotentDistance (K := K₁) p ϑ := by
  let := w.1
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₁ Kbar).injective p
  intro hidem
  have hpow_mem := hidem _ (approxEquiv_example14_32Theta w hη hϑ).1
  rw [distance_example14_32Theta w hη hϑ] at hpow_mem
  obtain ⟨_, hη_mem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη 0
  have hlt := hpow_mem _ hη_mem
  have hpow_eq : valuation Kbar (ϑ - η / algebraMap K₁ Kbar RatFunc.X) ^ p =
      valuation Kbar (algebraMap K₁ Kbar RatFunc.X⁻¹) * valuation Kbar η := by
    rw [← map_pow, show (ϑ - η / algebraMap K₁ Kbar RatFunc.X) ^ p = ϑ by
      rw [sub_pow_char]; linear_combination hϑ,
      example14_32_valuation_theta_eq w hη hϑ, mul_comm]
  rw [hpow_eq] at hlt
  simp at hlt

/-- Closing remark of Example 14.32: `dist(ϑ, K₁)` is not `H'⁻` for any subgroup `H'` of `vKbar`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem distance_example14_32Theta_ne_cutLower [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (H' : letI := w.1; Subgroup (ValueGroupWithZero Kbar)ˣ) :
    letI := w.1
    distance (K := K₁) ϑ ≠ convexSubgroupCutLower H' := by
  let := w.1
  intro heq
  refine not_isIdempotentDistance_example14_32Theta w hη hϑ fun γ hγ ↦ ?_
  rw [heq, mem_convexSubgroupCutLower_iff] at hγ ⊢
  obtain ⟨β, hβ, hγβ⟩ := hγ
  exact ⟨β ^ p, Subgroup.pow_mem _ hβ p, by
    simpa [Units.val_pow_eq_pow_val] using pow_le_pow_left₀ zero_le hγβ p⟩

/-- Closing remark of Example 14.32: `dist(ϑ, K₁)` is not `H'⁺` for any subgroup `H'` of `vKbar`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem distance_example14_32Theta_ne_cutUpper [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η ϑ : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (hϑ : ϑ ^ p - ϑ = (η / algebraMap K₁ Kbar RatFunc.X) ^ p)
    (H' : letI := w.1; Subgroup (ValueGroupWithZero Kbar)ˣ) :
    letI := w.1
    distance (K := K₁) ϑ ≠ convexSubgroupCutUpper H' := by
  let := w.1
  intro heq
  refine not_isIdempotentDistance_example14_32Theta w hη hϑ fun γ hγ ↦ ?_
  rw [heq, mem_convexSubgroupCutUpper_iff] at hγ ⊢
  intro β hβ
  have hγ1 : γ < 1 := by simpa using hγ 1 (Subgroup.one_mem H')
  rcases eq_or_ne γ 0 with rfl | hγ0
  · rw [zero_pow hp.out.ne_zero]; exact zero_lt_iff.mpr β.ne_zero
  · exact (pow_lt_self_of_lt_one₀ (zero_lt_iff.mpr hγ0) hγ1 hp.out.one_lt).trans (hγ β hβ)

end Example14_32Theta

end ValuativeRel
