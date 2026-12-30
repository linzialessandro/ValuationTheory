/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_10
public import ValuationTheory.Tame.FiniteInseparability
public import ValuationTheory.Defect.Tower
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.Valuation.ValuativeRel.Trivial

/-!
# The `t`-adic valuation on rational functions and Laurent series

This file equips a field `k`, the rational function field `k(t)`, and the Laurent
series field `k((t))` with the valuations used in **Kuhlmann, §14.2, Corollary 14.11**
and **§14.9**. The constant field carries the trivial valuation, while `k(t)` and
`k((t))` carry the `X`-adic valuation of Mathlib.

## Main declarations

* `ValuativeRel.trivialValuativeRel`: the trivial valuative relation on a field.
* `ValuativeRel.ratFuncValuativeRel`, `ValuativeRel.laurentSeriesValuativeRel`:
  the `t`-adic valuative relations.
* `ValuativeRel.isStandardValuationIndependent_ratFuncX`: `{t}` is a standard
  valuation independent set over the trivially valued constant field.
* `ValuativeRel.PerfectField.isInseparablyDefectless`: every perfect valued field
  is inseparably defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.11.
-/

@[expose] public section

open Polynomial ValuativeExtension IsDedekindDomain.HeightOneSpectrum
open scoped ValuativeRel WithZero RatFunc LaurentSeries

universe u

namespace ValuativeRel

/-! ### The trivial valuation on a field -/

/-- The trivial valuative relation on a field, induced by the trivial valuation.
(Kuhlmann, Corollary 14.11) -/
@[instance_reducible]
noncomputable def trivialValuativeRel (k : Type u) [Field k] : ValuativeRel k :=
  letI := Classical.decEq k
  .ofValuation (1 : Valuation k ℤᵐ⁰)

section Trivial

variable (k : Type u) [Field k]

/-- The trivial valuation is compatible with `trivialValuativeRel`. (Kuhlmann, Corollary 14.11) -/
theorem trivialValuation_compatible :
    letI := Classical.decEq k
    letI := trivialValuativeRel k
    Valuation.Compatible (1 : Valuation k ℤᵐ⁰) :=
  letI := Classical.decEq k
  letI := trivialValuativeRel k
  Valuation.Compatible.ofValuation _

/-- Nonzero elements have trivial-valuation value `1`. (Kuhlmann, Corollary 14.11) -/
theorem trivialValuation_eq_one {x : k} (hx : x ≠ 0) :
    letI := Classical.decEq k
    (1 : Valuation k ℤᵐ⁰) x = 1 :=
  letI := Classical.decEq k
  Valuation.one_apply_of_ne_zero hx

/-- Under the trivial valuation, the canonical valuation of a nonzero element is `1`.
(Kuhlmann, Corollary 14.11) -/
theorem valuation_eq_one_of_trivial {x : k} (hx : x ≠ 0) :
    letI := trivialValuativeRel k
    valuation k x = 1 := by
  let := Classical.decEq k
  let := trivialValuativeRel k
  have := trivialValuation_compatible k
  have hle : x ≤ᵥ (1 : k) :=
    (Valuation.vle_iff_le (v := (1 : Valuation k ℤᵐ⁰))).mpr
      (by simp [trivialValuation_eq_one k hx])
  have hge : (1 : k) ≤ᵥ x :=
    (Valuation.vle_iff_le (v := (1 : Valuation k ℤᵐ⁰))).mpr
      (by simp [trivialValuation_eq_one k hx])
  exact le_antisymm ((Valuation.vle_iff_le (v := valuation k)).mp hle)
    ((Valuation.vle_iff_le (v := valuation k)).mp hge)

end Trivial

/-! ### The `t`-adic valuation on `k(t)` and `k((t))` -/

/-- The `t`-adic valuative relation on the rational function field `k(t)`.
(Kuhlmann, Corollary 14.11) -/
@[instance_reducible]
noncomputable def ratFuncValuativeRel (k : Type u) [Field k] :
    ValuativeRel (RatFunc k) :=
  .ofValuation (Valued.v : Valuation (RatFunc k) ℤᵐ⁰)

/-- The `t`-adic valuative relation on the Laurent series field `k((t))`.
(Kuhlmann, Corollary 14.11) -/
@[instance_reducible]
noncomputable def laurentSeriesValuativeRel (k : Type u) [Field k] :
    ValuativeRel (LaurentSeries k) :=
  .ofValuation (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)

section RatFuncTAdic

variable (k : Type u) [Field k]

/-- The `t`-adic valuation is compatible with `ratFuncValuativeRel`. (Kuhlmann, Corollary 14.11) -/
theorem ratFuncValuation_compatible :
    letI := ratFuncValuativeRel k
    Valuation.Compatible (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) :=
  letI := ratFuncValuativeRel k
  Valuation.Compatible.ofValuation _

/-- The `t`-adic valuation on Laurent series is compatible with
`laurentSeriesValuativeRel`. (Kuhlmann, Corollary 14.11) -/
theorem laurentSeriesValuation_compatible :
    letI := laurentSeriesValuativeRel k
    Valuation.Compatible (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰) :=
  letI := laurentSeriesValuativeRel k
  Valuation.Compatible.ofValuation _

/-- The indeterminate has `t`-adic value `exp (-1)`. (Kuhlmann, Corollary 14.11) -/
theorem valued_ratFunc_X :
    (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) RatFunc.X = WithZero.exp (-1 : ℤ) := by
  rw [RatFunc.v_def, Polynomial.valuation_X_eq_neg_one]

/-- Nonzero constants have `t`-adic value `1` in `k(t)`. (Kuhlmann, Corollary 14.11) -/
theorem valued_ratFunc_C {c : k} (hc : c ≠ 0) :
    (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) (RatFunc.C c) = 1 := by
  have hC : (RatFunc.C c : RatFunc k) = algebraMap k[X] (RatFunc k) (C c) := by
    simp
  rw [RatFunc.v_def, hC, (idealX k).valuation_of_algebraMap,
    intValuation_eq_one_iff, idealX_span, Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  simpa using hc

/-- Comparison of the canonical valuation on `k(t)` with Mathlib's `t`-adic valuation.
(Kuhlmann, Corollary 14.11) -/
theorem valuation_ratFunc_eq_one_iff (x : RatFunc k) :
    letI := ratFuncValuativeRel k
    valuation (RatFunc k) x = 1 ↔
      (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) x = 1 := by
  let := ratFuncValuativeRel k
  have := ratFuncValuation_compatible k
  constructor
  · intro hx
    have hle : x ≤ᵥ (1 : RatFunc k) :=
      (Valuation.vle_iff_le (v := valuation (RatFunc k))).mpr (by simp [hx])
    have hge : (1 : RatFunc k) ≤ᵥ x :=
      (Valuation.vle_iff_le (v := valuation (RatFunc k))).mpr (by simp [hx])
    have hle' :=
      (Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc k) ℤᵐ⁰))).mp hle
    have hge' :=
      (Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc k) ℤᵐ⁰))).mp hge
    exact le_antisymm (by simpa using hle') (by simpa using hge')
  · intro hx
    have hle : x ≤ᵥ (1 : RatFunc k) :=
      (Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc k) ℤᵐ⁰))).mpr
        (by simp [hx])
    have hge : (1 : RatFunc k) ≤ᵥ x :=
      (Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc k) ℤᵐ⁰))).mpr
        (by simp [hx])
    exact le_antisymm ((Valuation.vle_iff_le (v := valuation (RatFunc k))).mp hle)
      ((Valuation.vle_iff_le (v := valuation (RatFunc k))).mp hge)

/-- `k(t)` with the `t`-adic valuation is a valuative extension of the
trivially valued constant field. (Kuhlmann, Corollary 14.11) -/
theorem valuativeExtension_ratFunc :
    letI := trivialValuativeRel k
    letI := ratFuncValuativeRel k
    ValuativeExtension k (RatFunc k) := by
  let := Classical.decEq k
  let := trivialValuativeRel k
  let := ratFuncValuativeRel k
  have := trivialValuation_compatible k
  have := ratFuncValuation_compatible k
  refine ⟨fun a b ↦ ?_⟩
  rw [Valuation.vle_iff_le (v := (1 : Valuation k ℤᵐ⁰)),
    Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc k) ℤᵐ⁰))]
  simp only [RatFunc.algebraMap_eq_C]
  by_cases hb : b = 0
  · subst hb
    simp
  · have hbC := valued_ratFunc_C k hb
    have hb1 := trivialValuation_eq_one k hb
    by_cases ha : a = 0
    · simp [ha, hbC, hb1]
    · simp [valued_ratFunc_C k ha, trivialValuation_eq_one k ha, hbC, hb1]

/-- `{t}` is a standard algebraically valuation independent set over the
trivially valued constant field (Kuhlmann, §6.4). -/
theorem isStandardValuationIndependent_ratFuncX :
    letI := trivialValuativeRel k
    letI := ratFuncValuativeRel k
    haveI := valuativeExtension_ratFunc k
    IsStandardValuationIndependent (K := k)
      (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc k))
      (fun i : Fin 0 ↦ nomatch i) := by
  let := Classical.decEq k
  let := trivialValuativeRel k
  let := ratFuncValuativeRel k
  have := valuativeExtension_ratFunc k
  have := trivialValuation_compatible k
  have := ratFuncValuation_compatible k
  refine
    { values_indep := ?_
      val_eq_one := fun j ↦ nomatch j
      residues_indep := algebraicIndependent_empty_type }
  intro n hn
  obtain ⟨γ, hγ⟩ := hn
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hvalX : valuation (RatFunc k) (RatFunc.X : RatFunc k) ≠ 1 := by
    intro h1
    have := (valuation_ratFunc_eq_one_iff k _).mp h1
    rw [valued_ratFunc_X, WithZero.exp_eq_one] at this
    exact (by norm_num : (-1 : ℤ) ≠ 0) this
  have hprod :
      (n.prod fun i z ↦
        valuation (RatFunc k) ((fun _ : Fin 1 ↦ (RatFunc.X : RatFunc k)) i) ^ z) =
        valuation (RatFunc k) (RatFunc.X : RatFunc k) ^ n 0 := by
    simp [Finsupp.prod_fintype]
  rw [hprod] at hγ
  have hn0 : n 0 = 0 := by
    by_cases hγ0 : γ = 0
    · rw [hγ0, map_zero] at hγ
      exact (zpow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hX0) hγ.symm).elim
    · have hγ1 : γ = 1 := by
        have hunit : IsUnit γ := isUnit_iff_ne_zero.mpr hγ0
        have hsub : Subsingleton (ValueGroupWithZero k)ˣ :=
          ValuativeRel.subsingleton_units_valueGroupWithZero_of_trivialRel k ℤᵐ⁰
        simpa [hunit.unit_spec] using
          congrArg Units.val (hsub.elim hunit.unit 1)
      rw [hγ1, map_one] at hγ
      exact (zpow_eq_one_iff_right₀
        (zero_le (a := valuation (RatFunc k) (RatFunc.X : RatFunc k)))
        hvalX).mp hγ.symm
  exact Finsupp.ext fun i ↦ by
    fin_cases i
    exact hn0

/-- `{t}` generates `k(t)` over the constant field. (Kuhlmann, Corollary 14.11) -/
theorem adjoin_ratFuncX_eq_top :
    IntermediateField.adjoin k
      (Set.range (Sum.elim (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc k))
        (fun i : Fin 0 ↦ nomatch i))) = ⊤ := by
  have hrange :
      Set.range (Sum.elim (fun _ : Fin 1 ↦ (RatFunc.X : RatFunc k))
        (fun i : Fin 0 ↦ nomatch i)) = {RatFunc.X} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl _ => simp
      | inr i => exact nomatch i
    · intro hx
      exact ⟨Sum.inl 0, by simpa using hx.symm⟩
  rw [hrange]
  exact RatFunc.adjoin_X

end RatFuncTAdic

/-! ### Perfect fields are inseparably defectless -/

/-- **Kuhlmann, §14.2**: every perfect valued field is inseparably defectless. -/
theorem PerfectField.isInseparablyDefectless
    {K : Type u} [Field K] [ValuativeRel K] [PerfectField K] :
    IsInseparablyDefectless K := by
  intro L _ _
  have : Algebra.IsSeparable K L := inferInstance
  have hL : L = ⊥ := IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable L
  subst hL
  exact isDefectlessIn_bot K (AlgebraicClosure K)

end ValuativeRel

end
