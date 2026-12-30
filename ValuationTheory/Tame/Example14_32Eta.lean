/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_32Field

/-!
# Example 14.32: Distance `dist(η, K) = (vK₀)⁺` and non-completion (Kuhlmann, §14.9)

Formalizes `dist(η, K) = (vK₀)⁺` and `¬ InCompletion K η` for `K = K₀(x)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.32** (p. 377).

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.32 (p. 377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_32Eta

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation "K₀" => example14_32Base k
local notation "K₁" => RatFunc (example14_32Base k)
local notation "Kbar" => AlgebraicClosure (RatFunc (example14_32Base k))

/-- Helper for Kuhlmann Example 14.32. -/
theorem example14_32_eta_sub_base_mem_baseSubgroup
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (c : K₀) :
    letI := w.1
    ∃ hne : η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c) ≠ 0,
      Units.mk0 (valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)))
        ((Valuation.ne_zero_iff _).mpr hne) ∈ example14_32BaseSubgroup (k := k) w := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₁ Kbar).injective p
  let a : K₀ := algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ - c ^ p
  have ha0 : a ≠ 0 := by
    intro h0
    have hcp : c ^ p = algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ := (sub_eq_zero.mp h0).symm
    have hη₀ : (algebraMap K₀ (AlgebraicClosure K₀) c) ^ p =
        algebraMap K₀ (AlgebraicClosure K₀) (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
      rw [← map_pow, hcp]
    exact not_mem_example14_32Base_of_pow_eq_inv_X hη₀
      (IntermediateField.mem_bot.mpr ⟨c, rfl⟩)
  have hpow : (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) ^ p =
      algebraMap K₁ Kbar (algebraMap K₀ K₁ a) := by
    rw [sub_pow_char, hη, ← map_pow, ← map_pow, ← map_sub, ← map_sub]
  have hne : η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.out.ne_zero] at hpow
    exact ha0 ((_root_.map_eq_zero _).mp ((_root_.map_eq_zero _).mp hpow.symm))
  refine ⟨hne, example14_32_mem_baseSubgroup_of_pow_mem w hp.out.ne_zero ?_⟩
  refine (example14_32_mem_baseSubgroup_iff w _).mpr ⟨a, ha0, ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hpow]

/-- Every `γ ∈ (vK₀)⁺` satisfies `γ < v(η - f)` for all `f ∈ K₁ = K₀(x)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem valuation_eta_sub_gt_of_mem_cutUpper
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    (f : K₁) {γ : letI := w.1; ValueGroupWithZero Kbar}
    (hγ : letI := w.1; γ ∈ convexSubgroupCutUpper (example14_32BaseSubgroup (k := k) w)) :
    letI := w.1; γ < valuation Kbar (η - algebraMap K₁ Kbar f) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  rcases example14_32_ratFunc_trichotomy k f with hgt | ⟨c, hlt_c⟩
  · obtain ⟨_, hη_mem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη 0
    obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w _).mp hη_mem
    have hlt : valuation Kbar η < valuation Kbar (algebraMap K₁ Kbar f) := by
      have ha' : valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ a)) = valuation Kbar η := by
        simpa using ha
      rw [← ha', ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
      exact mapValueGroupWithZero_strictMono (hgt a ha0)
    have heq : valuation Kbar (η - algebraMap K₁ Kbar f) =
        valuation Kbar (algebraMap K₁ Kbar f) := by
      rw [← neg_sub (algebraMap K₁ Kbar f) η, Valuation.map_neg]
      exact Valuation.map_sub_eq_of_lt_left (valuation Kbar) hlt
    rw [heq]
    exact (hγ _ hη_mem).trans (by simpa using hlt)
  · obtain ⟨_, hmem⟩ := example14_32_eta_sub_base_mem_baseSubgroup w hη c
    obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w _).mp hmem
    rw [Units.val_mk0] at ha
    have hlt : valuation Kbar (algebraMap K₁ Kbar (f - algebraMap K₀ K₁ c)) <
        valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) := by
      rw [← ha, ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
        ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
      exact mapValueGroupWithZero_strictMono (hlt_c a ha0)
    have heq : valuation Kbar (η - algebraMap K₁ Kbar f) =
        valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) := by
      rw [show η - algebraMap K₁ Kbar f =
          (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) -
            algebraMap K₁ Kbar (f - algebraMap K₀ K₁ c) by rw [map_sub]; ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation Kbar) hlt
    rw [heq]
    exact hγ _ hmem

/-- When `k` is algebraically closed, for every `β ∈ H` there exists `c ∈ K₀` with `v(η - c) < β`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem exists_valuation_eta_sub_lt_of_mem_baseSubgroup [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)))
    {β : letI := w.1; (ValueGroupWithZero Kbar)ˣ}
    (hβ : letI := w.1; β ∈ example14_32BaseSubgroup (k := k) w) :
    letI := w.1
    ∃ c : K₀, valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) <
      (β : ValueGroupWithZero Kbar) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  have := isHenselian_example14_32Base k
  have := charP_example14_32Base k p
  have := charP_ratFunc K₀ p
  have : CharP Kbar p := charP_of_injective_algebraMap (algebraMap K₁ Kbar).injective p
  obtain ⟨u, hu⟩ := hβ
  let φ : AlgebraicClosure K₀ →ₐ[K₀] Kbar := IsAlgClosed.lift
  let tInv : AlgebraicClosure K₀ :=
    algebraMap K₀ (AlgebraicClosure K₀) (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)
  obtain ⟨η₀, hη₀'⟩ := IsAlgClosed.exists_root (X ^ p - C tInv) (by
    rw [degree_eq_natDegree (monic_X_pow_sub_C tInv hp.out.ne_zero).ne_zero,
      natDegree_X_pow_sub_C]
    exact_mod_cast hp.out.ne_zero)
  have hη₀ : η₀ ^ p = tInv := sub_eq_zero.mp (by simpa [IsRoot.def] using hη₀')
  have hφη₀ : φ η₀ = η := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := p)
    rw [sub_pow_char, ← map_pow, hη₀, φ.commutes, IsScalarTower.algebraMap_apply K₀ K₁ Kbar, hη]
    exact sub_self _
  have hK₀Kbar : ValuativeExtension K₀ Kbar := ⟨fun a b ↦ by
    rw [IsScalarTower.algebraMap_apply K₀ K₁ Kbar, IsScalarTower.algebraMap_apply K₀ K₁ Kbar,
      vle_iff_vle (A := K₁), vle_iff_vle (A := K₀)]⟩
  let w₀ : ValuativeRel (AlgebraicClosure K₀) :=
    @ValuativeRel.comap (AlgebraicClosure K₀) Kbar _ _ w.1 φ.toRingHom
  have hw₀ : letI := w₀; ValuativeExtension K₀ (AlgebraicClosure K₀) := ⟨fun a b ↦ by
    rw [@comap_vle_iff (AlgebraicClosure K₀) Kbar _ _ w.1]
    change φ (algebraMap K₀ _ a) ≤ᵥ φ (algebraMap K₀ _ b) ↔ a ≤ᵥ b
    rw [φ.commutes, φ.commutes]
    exact hK₀Kbar.vle_iff_vle a b⟩
  have := IsHenselian.subsingleton_extensions (K := K₀) (L := AlgebraicClosure K₀)
  have hw₀_eq : w₀ = absoluteValuativeRel K₀ :=
    congrArg Subtype.val (Subsingleton.elim
      (⟨w₀, mem_extensions.mpr hw₀⟩ : extensions K₀ (AlgebraicClosure K₀))
      ⟨absoluteValuativeRel K₀, mem_extensions.mpr (absoluteValuativeExtension K₀)⟩)
  obtain ⟨c, hc⟩ := inCompletion_example14_32Base_eta hη₀ u
  obtain ⟨a, ha⟩ := valuation_surjective (K := K₀) (u : ValueGroupWithZero K₀)
  have hnvle : ¬ (absoluteValuativeRel K₀).vle (algebraMap K₀ (AlgebraicClosure K₀) a)
      (η₀ - algebraMap K₀ (AlgebraicClosure K₀) c) := by
    let := absoluteValuativeRel K₀
    have := absoluteValuativeExtension K₀
    rw [← ha, mapValueGroupWithZero_valuation] at hc
    exact fun h ↦ not_le_of_gt hc ((valuation (AlgebraicClosure K₀)).vle_iff_le.mp h)
  rw [← hw₀_eq, @comap_vle_iff (AlgebraicClosure K₀) Kbar _ _ w.1] at hnvle
  have hlt : valuation Kbar (η - algebraMap K₁ Kbar (algebraMap K₀ K₁ c)) <
      valuation Kbar (algebraMap K₁ Kbar (algebraMap K₀ K₁ a)) :=
    lt_of_not_ge fun hle ↦ hnvle ((valuation Kbar).vle_iff_le.mpr (by
      simpa [map_sub, φ.commutes, IsScalarTower.algebraMap_apply K₀ K₁ Kbar, hφη₀] using hle))
  refine ⟨c, hlt.trans_eq ?_⟩
  rw [← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
    ← mapValueGroupWithZero_valuation (A := K₀) (B := K₁), ha]
  exact congrArg Units.val hu

/-- `dist(η, K₁) = (vK₀)⁺` in Mathlib's multiplicative convention
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem distance_example14_32Eta [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) :
    letI := w.1
    distance (K := K₁) η = convexSubgroupCutUpper (example14_32BaseSubgroup (k := k) w) := by
  let := w.1
  refine le_antisymm ?_ ?_
  · intro γ hγ β hβ
    obtain ⟨c, hc⟩ := exists_valuation_eta_sub_lt_of_mem_baseSubgroup w hη hβ
    exact (hγ (algebraMap K₀ K₁ c)).trans_lt hc
  · intro γ hγ f
    exact (valuation_eta_sub_gt_of_mem_cutUpper w hη f hγ).le

/-- `η` does not lie in the completion of `(K₁, v_x ∘ v_t)`
(Kuhlmann, §14.9, Example 14.32, p. 377). -/
theorem not_inCompletion_example14_32Eta [IsAlgClosed k]
    (w : letI := example14_32ValuativeRel k; extensions K₁ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₁ Kbar (algebraMap K₀ K₁ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))) :
    letI := w.1
    ¬ ∀ γ : (ValueGroupWithZero Kbar)ˣ, ∃ f : K₁,
      valuation Kbar (η - algebraMap K₁ Kbar f) < (γ : ValueGroupWithZero Kbar) := by
  let := example14_32BaseValuativeRel k
  let := example14_32ValuativeRel k
  have := valuativeExtension_example14_32Base_ratFunc k
  let := w.1
  have : ValuativeExtension K₁ Kbar := w.2
  have hX0 : (RatFunc.X : K₁) ≠ 0 := fun h0 ↦
    WithZero.exp_ne_zero (by rw [← valued_ratFunc_X K₀, h0, map_zero])
  have hXbar0 : algebraMap K₁ Kbar RatFunc.X ≠ 0 := (_root_.map_ne_zero _).mpr hX0
  intro hcomp
  obtain ⟨f, hf⟩ := hcomp (Units.mk0 (valuation Kbar (algebraMap K₁ Kbar RatFunc.X))
    ((Valuation.ne_zero_iff _).mpr hXbar0))
  have hXmem : valuation Kbar (algebraMap K₁ Kbar RatFunc.X) ∈
      convexSubgroupCutUpper (example14_32BaseSubgroup (k := k) w) := by
    intro β hβ
    obtain ⟨a, ha0, ha⟩ := (example14_32_mem_baseSubgroup_iff w β).mp hβ
    rw [← ha, ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar),
      ← mapValueGroupWithZero_valuation (A := K₁) (B := Kbar)]
    exact mapValueGroupWithZero_strictMono (valuation_ratFunc_X_lt_of_mem_base k ha0)
  exact lt_asymm (valuation_eta_sub_gt_of_mem_cutUpper w hη f hXmem) (by simpa using hf)

end Example14_32Eta

end ValuativeRel
