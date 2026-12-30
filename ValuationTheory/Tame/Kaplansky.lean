/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.TameCharacterization
public import ValuationTheory.Tame.Theorem13_51

/-!
# Kaplansky fields and Hypothesis A (Kuhlmann, §13.11)

This file defines Kaplansky fields via axioms `(KAP1)`–`(KAP3)` and Kaplansky's Hypothesis A
(Kuhlmann, §13.11), and proves their equivalence using Theorem 13.51
(`ValuativeRel.isPClosed_iff_forall_not_dvd_finrank`).

## Main definitions

* `ValuativeRel.IsKaplanskyField K`: a valued field `(K, v)` satisfying `(KAP1)`–`(KAP3)`.
* `ValuativeRel.SatisfiesHypothesisA K`: a valued field `(K, v)` satisfying Kaplansky's
  Hypothesis A.

## Main results

* `ValuativeRel.forall_separable_not_dvd_finrank_iff_intermediateField`: equivalence between
  quantifying over finite separable extensions in `Type u` and over intermediate fields of
  `AlgebraicClosure F`.
* `ValuativeRel.isPClosed_iff_perfectField_and_forall_separable_intermediateField`,
  `ValuativeRel.isPClosed_iff_perfectField_and_forall_separable`: a field `F` of prime
  characteristic `p` is `p`-closed iff `F` is perfect and admits no finite separable extension
  of degree divisible by `p`.
* `ValuativeRel.isKaplanskyField_iff_satisfiesHypothesisA`: `IsKaplanskyField K` is equivalent
  to `SatisfiesHypothesisA K`.
* `ValuativeRel.isKaplanskyField_of_ringExpChar_eq_one`,
  `ValuativeRel.isKaplanskyField_of_charZero_residueField`: every valued field of residue
  characteristic `0` is a Kaplansky field.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

/-! ### Definitions (Kuhlmann, §13.11) -/

section Definitions

variable {K : Type u} [Field K] [ValuativeRel K]

variable (K) in
/-- A valued field `(K, v)` of residue characteristic exponent `p = ringExpChar 𝓀[K]` is a
**Kaplansky field** (Kuhlmann, §13.11) if it satisfies:
* `(KAP1)` the value group `vK` is `p`-divisible if `p > 0` (vacuous when `char 𝓀[K] = 0`,
  since `p = 1` makes `δ ^ 1 = γ` automatic);
* `(KAP2)` the residue field `𝓀[K]` is perfect;
* `(KAP3)` the residue field `𝓀[K]` does not admit a finite separable extension of degree
  divisible by `p` (vacuous when `char 𝓀[K] = 0`, i.e. `p = 1`).

For valued fields of residue characteristic `0` (`ringExpChar 𝓀[K] = 1`), every valued field is
a Kaplansky field (see `isKaplanskyField_of_ringExpChar_eq_one`). Note that this definition does
not assume `K` is henselian. -/
def IsKaplanskyField : Prop :=
  (∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ) ∧
    PerfectField 𝓀[K] ∧
    (ringExpChar 𝓀[K] = 1 ∨
      ∀ (E : Type u) [Field E] [Algebra 𝓀[K] E] [FiniteDimensional 𝓀[K] E]
        [Algebra.IsSeparable 𝓀[K] E], ¬ ringExpChar 𝓀[K] ∣ Module.finrank 𝓀[K] E)

variable (K) in
/-- **Kaplansky's Hypothesis A** (Kuhlmann, §13.11): the value group `vK` is `p`-divisible if
`p > 0`, and the residue field `𝓀[K]` is `p`-closed (where `p = ringExpChar 𝓀[K]` is the residue
characteristic exponent). For valued fields of residue characteristic `0`
(`ringExpChar 𝓀[K] = 1`), Hypothesis A is empty. -/
def SatisfiesHypothesisA : Prop :=
  (∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ) ∧
    (ringExpChar 𝓀[K] = 1 ∨ IsPClosed (ringExpChar 𝓀[K]) 𝓀[K])

end Definitions

/-! ### Splitting `p`-closedness into perfectness and separable degrees -/

/-- For any field `F : Type u`, admitting no finite separable extension (in `Type u`) of degree
divisible by `p` is equivalent to admitting no such intermediate field of `AlgebraicClosure F`.
(Kuhlmann, Theorem 13.51) -/
theorem forall_separable_not_dvd_finrank_iff_intermediateField (p : ℕ) (F : Type u) [Field F] :
    (∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      [Algebra.IsSeparable F E], ¬ p ∣ Module.finrank F E) ↔
    (∀ (L : IntermediateField F (AlgebraicClosure F)),
      FiniteDimensional F L → Algebra.IsSeparable F L → ¬ p ∣ Module.finrank F L) := by
  constructor
  · intro h L hfin hsep
    exact @h L _ _ hfin hsep
  · intro h E _ _ hEfin hEsep
    have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
    let φ : E →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
    let L : IntermediateField F (AlgebraicClosure F) := φ.fieldRange
    let e : E ≃ₐ[F] L := φ.equivFieldRange
    have hfin : FiniteDimensional F L := e.toLinearEquiv.finiteDimensional
    have hsep : Algebra.IsSeparable F L :=
      { isSeparable' := fun x ↦ by
          have hx := Algebra.IsSeparable.isSeparable F (e.symm x)
          simpa [IsSeparable, minpoly.algHom_eq e.symm.toAlgHom e.symm.injective] using hx }
    rw [e.toLinearEquiv.finrank_eq]
    exact h L hfin hsep

/-- **Kuhlmann, §13.11**: a field `F` of prime characteristic `p` is `p`-closed if and only if
`F` is perfect and admits no finite separable extension (in `AlgebraicClosure F`) of degree
divisible by `p`. -/
theorem isPClosed_iff_perfectField_and_forall_separable_intermediateField
    (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [CharP F p] :
    IsPClosed p F ↔ PerfectField F ∧
      ∀ (L : IntermediateField F (AlgebraicClosure F)),
        FiniteDimensional F L → Algebra.IsSeparable F L → ¬ p ∣ Module.finrank F L := by
  constructor
  · intro hF
    exact ⟨hF.perfectField,
      fun L hfin _ ↦ (isPClosed_iff_forall_not_dvd_finrank p F).mp hF L hfin⟩
  · rintro ⟨hperf, hsep⟩
    refine exists_root_of_forall_not_dvd_finrank p fun L hfin ↦ ?_
    have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_finite F L
    have : Algebra.IsSeparable F L := Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact hsep L hfin this

/-- **Kuhlmann, §13.11**: a field `F` of prime characteristic `p` is `p`-closed if and only if
`F` is perfect and admits no finite separable extension of degree divisible by `p`. -/
theorem isPClosed_iff_perfectField_and_forall_separable
    (p : ℕ) [Fact p.Prime] (F : Type u) [Field F] [CharP F p] :
    IsPClosed p F ↔ PerfectField F ∧
      ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
        [Algebra.IsSeparable F E], ¬ p ∣ Module.finrank F E := by
  rw [isPClosed_iff_perfectField_and_forall_separable_intermediateField p F,
    forall_separable_not_dvd_finrank_iff_intermediateField p F]

/-! ### Equivalence with Hypothesis A and residue characteristic `0` -/

section Kaplansky

variable {K : Type u} [Field K] [ValuativeRel K]

/-- **Kuhlmann, §13.11**: a valued field `(K, v)` is a Kaplansky field (satisfies
`(KAP1)`–`(KAP3)`) if and only if it satisfies Kaplansky's Hypothesis A. -/
theorem isKaplanskyField_iff_satisfiesHypothesisA :
    IsKaplanskyField K ↔ SatisfiesHypothesisA K := by
  unfold IsKaplanskyField SatisfiesHypothesisA
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize ringExpChar 𝓀[K] = p at hp_exp ⊢
  cases hp_exp with
  | zero =>
    have hperf : PerfectField 𝓀[K] := PerfectField.ofCharZero
    simp [hperf]
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    have hp1 : p ≠ 1 := hp.ne_one
    rw [isPClosed_iff_perfectField_and_forall_separable p 𝓀[K]]
    simp [hp1]

/-- Every valued field of residue characteristic `0` (`ringExpChar 𝓀[K] = 1`) is a Kaplansky
field (Kuhlmann, §13.11). -/
theorem isKaplanskyField_of_ringExpChar_eq_one (h : ringExpChar 𝓀[K] = 1) :
    IsKaplanskyField K := by
  have : ExpChar 𝓀[K] 1 := ringExpChar.of_eq h
  have : CharZero 𝓀[K] := (expChar_one_iff 𝓀[K]).mp this
  refine ⟨fun γ ↦ ⟨γ, by rw [h, pow_one]⟩, PerfectField.ofCharZero, Or.inl h⟩

/-- Every valued field whose residue field has characteristic `0` is a Kaplansky field
(Kuhlmann, §13.11). -/
theorem isKaplanskyField_of_charZero_residueField [CharZero 𝓀[K]] : IsKaplanskyField K :=
  isKaplanskyField_of_ringExpChar_eq_one (ringExpChar.eq_one 𝓀[K])

/-- Every valued field of residue characteristic `0` (`ringExpChar 𝓀[K] = 1`) satisfies
Kaplansky's Hypothesis A (Kuhlmann, §13.11). -/
theorem satisfiesHypothesisA_of_ringExpChar_eq_one (h : ringExpChar 𝓀[K] = 1) :
    SatisfiesHypothesisA K :=
  isKaplanskyField_iff_satisfiesHypothesisA.mp (isKaplanskyField_of_ringExpChar_eq_one h)

/-- Kuhlmann, Lemma 13.6. -/
theorem IsKaplanskyField.exists_pow_eq (h : IsKaplanskyField K) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ ringExpChar 𝓀[K] = γ :=
  h.1 γ

/-- Kuhlmann, Lemma 13.6. -/
theorem IsKaplanskyField.perfectField_residueField (h : IsKaplanskyField K) :
    PerfectField 𝓀[K] :=
  h.2.1

/-- Helper for Kuhlmann Theorem 13.51. -/
theorem IsKaplanskyField.isPClosed_residueField {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (h : IsKaplanskyField K) : IsPClosed p 𝓀[K] := by
  have hA := isKaplanskyField_iff_satisfiesHypothesisA.mp h
  have hexp : ringExpChar 𝓀[K] = p := by
    have : ExpChar 𝓀[K] p := .prime hp.out
    exact ringExpChar.eq 𝓀[K] p
  rcases hA.2 with h1 | hpc
  · exact absurd (hexp.symm.trans h1) hp.out.ne_one
  · rwa [hexp] at hpc

/-- Helper for Kuhlmann Theorem 13.51. -/
theorem IsKaplanskyField.not_dvd_finrank {p : ℕ} [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (h : IsKaplanskyField K) (E : Type u) [Field E] [Algebra 𝓀[K] E]
    [FiniteDimensional 𝓀[K] E] [Algebra.IsSeparable 𝓀[K] E] :
    ¬ p ∣ Module.finrank 𝓀[K] E := by
  have hexp : ringExpChar 𝓀[K] = p := by
    have : ExpChar 𝓀[K] p := .prime hp.out
    exact ringExpChar.eq 𝓀[K] p
  rcases h.2.2 with h1 | hsep
  · exact absurd (hexp.symm.trans h1) hp.out.ne_one
  · rw [← hexp]
    exact hsep E

end Kaplansky

end ValuativeRel
