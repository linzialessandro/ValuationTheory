/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Immediate
public import ValuationTheory.Tame.Example14_33Theta

/-!
# Example 14.34: a dependent Artin–Schreier defect extension of `L`

The same generator `ϑ` as in Example 14.33, with
`ϑ ^ p - ϑ = (η / t) ^ p`, remains a dependent Artin–Schreier defect
generator over the maximal field `L`. The printed citation
Corollary 15.27 is Proposition 14.17.

Immediacy and `defect = p` of `L(ϑ) / L` are proved in
`Example14_34ThetaDefect.lean`; the closing paragraph on the perfect hull
`L^{1/p^∞}` and Lemma 14.28 (printed as Lemma 15.29) is in
`Example14_34PerfectHull.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Dependent

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

/-- Helper for Kuhlmann Example 14.34. -/
noncomputable def example14_34ThetaRhs : Kbar :=
  (example14_34Eta k p /
    algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p

/-- A root of `X ^ p - X - (η / t) ^ p` in the algebraic closure. (Kuhlmann, Example 14.34) -/
noncomputable def example14_34Theta : Kbar :=
  Classical.choose <| IsAlgClosed.exists_root
    (artinSchreierPoly p (example14_34ThetaRhs (k := k) (p := p)))
    (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero,
        artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero)

/-- Helper for Kuhlmann Example 14.34. -/
theorem example14_34Theta_artinSchreier :
    example14_34Theta ^ p - example14_34Theta =
      example14_34ThetaRhs (k := k) (p := p) := by
  have h := Classical.choose_spec <| IsAlgClosed.exists_root
    (artinSchreierPoly p (example14_34ThetaRhs (k := k) (p := p)))
    (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero,
        artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero)
  simpa [IsRoot, example14_34Theta, artinSchreierPoly, sub_eq_zero] using h

/-- Helper for Kuhlmann Example 14.34. -/
theorem one_lt_valuation_inv_X_example14_34 :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    1 < valuation Kbar
      (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := ratFuncValuativeRel k
  let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  let := (example14_34Extension k p).1
  have : ValuativeExtension K₀ Kbar := (example14_34Extension k p).2
  rw [← mapValueGroupWithZero_valuation (A := K₀) (B := Kbar),
    ← mapValueGroupWithZero_valuation (A := RatFunc k) (B := K₀),
    ← map_one (mapValueGroupWithZero K₀ Kbar),
    ← map_one (mapValueGroupWithZero (RatFunc k) K₀)]
  exact mapValueGroupWithZero_strictMono
    (mapValueGroupWithZero_strictMono
      (ratFunc_inv_X_val_props k (p := p)).1)

/-- For every `b ∈ L`, `v(1 / t) < v(ϑ - b)`. (Kuhlmann, Example 14.34) -/
theorem inv_X_lt_valuation_sub_example14_34Theta
    (b : example14_34MaximalField k p) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    valuation Kbar
        (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
      valuation Kbar (example14_34Theta - b.1) := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have := w.2
  let t : Kbar :=
    algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)
  have ht0 : t ≠ 0 :=
    (_root_.map_ne_zero _).mpr
      ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  let tb : example14_34MaximalField k p :=
    ⟨t * b.1, mul_mem
      ((example14_34MaximalField k p).algebraMap_mem
        (algebraMap (RatFunc k) K₀ RatFunc.X)) b.2⟩
  have hmul :
      example14_34Eta k p / t - b.1 =
        algebraMap K₀ Kbar
            (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
          (example14_34Eta k p - tb.1) := by
    change example14_34Eta k p / t - b.1 =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
        (example14_34Eta k p - t * b.1)
    have htinv : t * algebraMap K₀ Kbar
        (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ RatFunc.X_ne_zero,
        map_one, map_one]
    rw [div_eq_mul_inv]
    have hinv : t⁻¹ =
        algebraMap K₀ Kbar
          (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
      rw [map_inv₀, map_inv₀]
    rw [hinv]
    apply mul_left_cancel₀ ht0
    simp only [mul_sub, ← mul_assoc]
    rw [mul_right_comm t, htinv, one_mul]
    ring
  have hright :
      valuation Kbar
          (algebraMap K₀ Kbar
            (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
        valuation Kbar (example14_34Eta k p / t - b.1) := by
    rw [hmul, map_mul]
    have hη := example14_34MaximalField_admissible.2.2 tb
    have hu := one_lt_valuation_inv_X_example14_34 (k := k) (p := p)
    simpa [mul_one] using
      mul_lt_mul_of_pos_left hη (lt_trans zero_lt_one hu)
  have hlt := valuation_theta_sub_eta_div_X_lt_inv_X w
    example14_34Eta_pow
    (example14_34Theta_artinSchreier (k := k) (p := p))
  have hsplit : example14_34Theta - b.1 =
      (example14_34Theta - example14_34Eta k p / t) +
        (example14_34Eta k p / t - b.1) := by
    ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar)
    (hlt.trans hright)]
  exact hright

/-- Helper for Kuhlmann Example 14.34. -/
theorem not_mem_example14_34MaximalField_theta :
    example14_34Theta ∉ example14_34MaximalField k p := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  intro h
  have hlt := inv_X_lt_valuation_sub_example14_34Theta
    (k := k) (p := p) ⟨_, h⟩
  rw [sub_self, map_zero] at hlt
  exact not_lt_of_ge zero_le hlt

/-- Helper for Kuhlmann Example 14.34. -/
theorem approxEquivOver_example14_34Theta :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    ApproxEquivOver (example14_34MaximalField k p)
      example14_34Theta
      (example14_34Eta k p /
        algebraMap K₀ Kbar
          (algebraMap (RatFunc k) K₀ RatFunc.X)) := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have := w.2
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · exact (valuation_theta_sub_eta_div_X_lt_inv_X w
      example14_34Eta_pow example14_34Theta_artinSchreier).le.trans
      (inv_X_lt_valuation_sub_example14_34Theta b).le
  · exact (valuation_theta_sub_eta_div_X_lt_inv_X w
      example14_34Eta_pow example14_34Theta_artinSchreier).trans
      (inv_X_lt_valuation_sub_example14_34Theta b)

/-- Helper for Kuhlmann Example 14.34. -/
theorem not_mem_example14_34MaximalField_eta_div_X :
    example14_34Eta k p /
        algebraMap K₀ Kbar
          (algebraMap (RatFunc k) K₀ RatFunc.X) ∉
      example14_34MaximalField k p := by
  intro h
  have ht : algebraMap K₀ Kbar
      (algebraMap (RatFunc k) K₀ RatFunc.X) ∈
        example14_34MaximalField k p :=
    (example14_34MaximalField k p).algebraMap_mem _
  have : example14_34Eta k p ∈ example14_34MaximalField k p := by
    have ht0 : algebraMap K₀ Kbar
        (algebraMap (RatFunc k) K₀ RatFunc.X) ≠ 0 :=
      (_root_.map_ne_zero _).mpr
        ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
    rw [← mul_div_cancel₀ (example14_34Eta k p) ht0, mul_comm]
    exact mul_mem h ht
  exact not_mem_example14_34MaximalField_eta this

/-- Helper for Kuhlmann Example 14.34. -/
theorem adjoin_eta_div_X_eq_adjoin_eta :
    (example14_34MaximalField k p)⟮
        example14_34Eta k p /
          algebraMap K₀ Kbar
            (algebraMap (RatFunc k) K₀ RatFunc.X)⟯ =
      (example14_34MaximalField k p)⟮example14_34Eta k p⟯ := by
  let L := example14_34MaximalField k p
  let t : Kbar :=
    algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)
  have ht : t ∈ L := L.algebraMap_mem _
  have ht0 : t ≠ 0 :=
    (_root_.map_ne_zero _).mpr
      ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  apply le_antisymm
  · refine adjoin_simple_le_iff.mpr ?_
    exact div_mem (mem_adjoin_simple_self L _)
      ((L⟮example14_34Eta k p⟯).algebraMap_mem ⟨t, ht⟩)
  · refine adjoin_simple_le_iff.mpr ?_
    have hmem : example14_34Eta k p / t * t ∈
        (L⟮example14_34Eta k p / t⟯ : IntermediateField L Kbar) :=
      mul_mem (mem_adjoin_simple_self L (example14_34Eta k p / t))
        ((L⟮example14_34Eta k p / t⟯).algebraMap_mem ⟨t, ht⟩)
    rwa [div_mul_cancel₀ _ ht0] at hmem

/-- When `k` is algebraically closed, `L` admits a dependent
Artin–Schreier defect extension generated by `ϑ`
(Kuhlmann, §14.9, Example 14.34; Proposition 14.17). -/
theorem isDependent_example14_34MaximalField_theta [IsAlgClosed k] :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    IsDependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_34MaximalField k p) example14_34Theta := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := (example14_34Extension k p).2
  refine ⟨example14_34Eta k p /
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X),
    not_mem_example14_34MaximalField_eta_div_X, ?_, ?_,
    approxEquivOver_example14_34Theta⟩
  · rw [example14_33Theta_rhs_eq example14_34Eta_pow]
    exact (example14_34MaximalField k p).algebraMap_mem _
  · have : ValuativeExtension K₀ Kbar := (example14_34Extension k p).2
    exact isImmediateAdjoinFixed_of_adjoin_eq
      adjoin_eta_div_X_eq_adjoin_eta
      (isImmediateAdjoinFixed_example14_34MaximalField_eta
        (k := k) (p := p))

end Dependent

end ValuativeRel
