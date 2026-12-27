/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.RatFuncTAdic
public import ValuationTheory.Tame.Theorem14_10
public import ValuationTheory.Henselian.Henselization
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Valuation.DiscreteValuativeRel
public import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Inseparably defectless rational and Laurent fields (Kuhlmann, §14.2)

This file formalizes the inseparably defectless conclusions of **Kuhlmann,
Corollary 14.11** for the `t`-adic fields `𝔽_p(t)`, its henselization, and
`𝔽_p((t))`. The remaining clauses of the corollary — degree of inseparability
`p`, the valuation `p`-basis `1, t, …, t^{p-1}`, and
`𝔽_p((t))^{1/p^∞} = 𝔽_p((t))(t^{1/p^i} | i ∈ ℕ)` — are deferred: they need a
complete identification of `k(t)^p` with `k(t^p)` and of the residue fields,
which is not yet available in this library.

**Corollary 14.12** and **Example 14.13** are deferred: they need the perfect
hull of `𝔽_p((t))` as a valued field, the Artin–Schreier root of `X^p - X - t^{-1}`
or `X^p - X - t`, and a distance computation. **Examples 14.30–14.35** are
deferred: they need the perfect hull of `k(t)`, composed valuations, iterated
Artin–Schreier towers, and the Zorn construction of Example 14.34. The library's
Artin–Schreier defect predicates also require a henselian base, while several of
these examples are stated over non-henselian fields.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.11.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel WithZero RatFunc LaurentSeries

universe u

namespace ValuativeRel

section LaurentComplete

variable (k : Type u) [Field k]

/-- The Valued topology on `k((t))` is valuative for the `t`-adic relation. -/
theorem isValuativeTopology_laurentSeries :
    letI := laurentSeriesValuativeRel k
    IsValuativeTopology (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  have := laurentSeriesValuation_compatible k
  refine IsValuativeTopology.of_mem_nhds_zero_iff_vle
    (v := (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)) ?_
  intro s
  exact Valued.is_topological_valuation s

/-- `k((t))` is discrete for the `t`-adic valuative relation. -/
theorem isDiscrete_laurentSeries :
    letI := laurentSeriesValuativeRel k
    IsDiscrete (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  have := laurentSeriesValuation_compatible k
  exact IsDiscrete.of_compatible_withZeroMulInt
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)

/-- `k((t))` has rank at most one for the `t`-adic valuative relation. -/
theorem isRankLeOne_laurentSeries :
    letI := laurentSeriesValuativeRel k
    IsRankLeOne (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  have := laurentSeriesValuation_compatible k
  exact IsRankLeOne.of_compatible_mulArchimedean
    (Valued.v : Valuation (LaurentSeries k) ℤᵐ⁰)

/-- **Kuhlmann, Corollary 11.28 / 14.11**: the Laurent series field `k((t))` is
defectless. -/
theorem isDefectless_laurentSeries :
    letI := laurentSeriesValuativeRel k
    IsDefectless (LaurentSeries k) := by
  let := laurentSeriesValuativeRel k
  have := isValuativeTopology_laurentSeries k
  have := isDiscrete_laurentSeries k
  have := isRankLeOne_laurentSeries k
  exact IsDefectless.of_completeSpace_of_isDiscrete (LaurentSeries k)

end LaurentComplete

section Corollary14_11

variable (p : ℕ) [Fact p.Prime]

/-- The prime field `𝔽_p` with the trivial valuation is inseparably defectless. -/
theorem isInseparablyDefectless_zmod :
    letI := trivialValuativeRel (ZMod p)
    IsInseparablyDefectless (ZMod p) := by
  let := trivialValuativeRel (ZMod p)
  exact PerfectField.isInseparablyDefectless

/-- **Kuhlmann, Corollary 14.11**: `(𝔽_p(t), v_t)` is inseparably defectless. -/
theorem isInseparablyDefectless_ratFunc_zmod :
    letI := trivialValuativeRel (ZMod p)
    letI := ratFuncValuativeRel (ZMod p)
    haveI := valuativeExtension_ratFunc (ZMod p)
    IsInseparablyDefectless (RatFunc (ZMod p)) := by
  let := trivialValuativeRel (ZMod p)
  let := ratFuncValuativeRel (ZMod p)
  have := valuativeExtension_ratFunc (ZMod p)
  exact isInseparablyDefectless_of_adjoin_eq_top (p := p)
    (isStandardValuationIndependent_ratFuncX (ZMod p))
    (adjoin_ratFuncX_eq_top (ZMod p))
    (isInseparablyDefectless_zmod p)

/-- **Kuhlmann, Corollary 14.11**: every henselization of `(𝔽_p(t), v_t)` is
inseparably defectless. -/
theorem isInseparablyDefectless_henselization_ratFunc_zmod :
    letI := ratFuncValuativeRel (ZMod p)
    ∀ w : extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))),
      letI := henselizationValuativeRel w
      IsInseparablyDefectless (henselization w) := by
  let := trivialValuativeRel (ZMod p)
  let := ratFuncValuativeRel (ZMod p)
  have := valuativeExtension_ratFunc (ZMod p)
  intro w
  exact isInseparablyDefectless_henselization_of_adjoin_eq_top (p := p)
    (isStandardValuationIndependent_ratFuncX (ZMod p))
    (adjoin_ratFuncX_eq_top (ZMod p))
    (isInseparablyDefectless_zmod p) w

/-- **Kuhlmann, Corollary 14.11**: `(𝔽_p((t)), v_t)` is inseparably defectless. -/
theorem isInseparablyDefectless_laurentSeries_zmod :
    letI := laurentSeriesValuativeRel (ZMod p)
    IsInseparablyDefectless (LaurentSeries (ZMod p)) := by
  let := laurentSeriesValuativeRel (ZMod p)
  exact @IsDefectless.isInseparablyDefectless _ _ _
    (isDefectless_laurentSeries (ZMod p))

end Corollary14_11

end ValuativeRel

end
