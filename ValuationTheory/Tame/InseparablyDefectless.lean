/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.DegreePrimeBasis
public import ValuationTheory.Tame.Extremal
public import ValuationTheory.Tame.PthPowers
public import ValuationTheory.Defect.Tower

/-!
# Inseparably defectless fields (Kuhlmann, §14.2)

A valued field of characteristic `p > 0` is **inseparably defectless** when every finite
purely inseparable extension is defectless. Lemma 14.1 reduces this to defectlessness of
`(K^{1/p} | K, v)` and of `(K | K^p, v)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeRel
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable (K : Type u) [Field K] [ValuativeRel K]

/-- `(K, v)` is **inseparably defectless** when it is defectless in every finite purely
inseparable intermediate field of `AlgebraicClosure K / K` (Kuhlmann, §14.2). -/
def IsInseparablyDefectless : Prop :=
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
    IsPurelyInseparable K L → IsDefectlessIn K L

variable {K}

/-- Every defectless field is inseparably defectless (Kuhlmann, §14.2). -/
theorem IsDefectless.isInseparablyDefectless [IsDefectless K] :
    IsInseparablyDefectless K :=
  fun L _ _ ↦ IsDefectless.isDefectlessIn_intermediateField L

/-- Inseparably defectless fields are defectless in every finite purely inseparable
extension, in any universe. (Kuhlmann, Lemma 14.1) -/
theorem IsInseparablyDefectless.isDefectlessIn {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsPurelyInseparable K L]
    (h : IsInseparablyDefectless K) : IsDefectlessIn K L := by
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := AlgEquiv.ofInjectiveField φ
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  have hpi : IsPurelyInseparable K E := by
    rw [isPurelyInseparable_iff_pow_mem K (ringExpChar K)]
    intro x
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K (ringExpChar K) (e.symm x)
    refine ⟨n, y, ?_⟩
    apply e.symm.injective
    simpa using hy
  exact (isDefectlessIn_congr e).mpr (h E hpi)

/-- Finite subextensions of `K^{1/p} / K` are purely inseparable, hence defectless when
`K` is inseparably defectless. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_of_le_pthRootField {p : ℕ} [CharP K p] [Fact p.Prime]
    (h : IsInseparablyDefectless K) (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] (hL : L ≤ pthRootField K) :
    IsDefectlessIn K L := by
  have : IsPurelyInseparable K L := by
    rw [isPurelyInseparable_iff_pow_mem K p]
    intro x
    have hx : (x : AlgebraicClosure K) ^ p ∈
        (⊥ : IntermediateField K (AlgebraicClosure K)) :=
      mem_pthRootField.mp (hL x.2)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
    refine ⟨1, y, ?_⟩
    apply Subtype.ext
    simpa using hy
  exact h L this

end ValuativeRel
