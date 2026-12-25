/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemmaGeneral

/-!
# Valued fields of residue characteristic zero are defectless (Kuhlmann, Theorem 11.23)

This file deduces **Kuhlmann, Theorem 11.23** from the Lemma of Ostrowski (Lemma 11.17): every
valued field `(K, v)` whose residue field `𝓀[K]` has characteristic zero (`[CharZero 𝓀[K]]`) is a
defectless field (`ValuativeRel.IsDefectless K`), and in particular satisfies `e(L/K) * f(L/K) =
[L : K]` for every finite extension `L / K` when `K` is henselian.

## Main results

* `ValuativeRel.defect_eq_one_of_charZero_residueField` : when `[CharZero 𝓀[K]]`, every finite
  intermediate field `L` of `AlgebraicClosure K / K` has `defect L v = 1`.
* `ValuativeRel.IsDefectless.of_charZero_residueField` : **Kuhlmann, Theorem 11.23**: every valued
  field of residue characteristic zero is defectless.
* `ValuativeRel.isDefectlessIn_of_charZero_residueField` : universe-polymorphic `IsDefectlessIn`
  for any finite extension `L / K` when `[CharZero 𝓀[K]]`.
* `ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian` :
  for a henselian valued field `K` of residue characteristic zero and any finite valuative
  extension `L / K`, `e(L/K) * f(L/K) = [L : K]`.
* `ValuativeExtension.ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_charZero_of_normal` :
  for a finite normal valuative extension `L / K` of residue characteristic zero,
  `e(L/K) * f(L/K) * g = [L : K]`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.4 (“More about defectless
  fields”), Theorem 11.23.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeRel

section ResidueCharZero

/-- Over a valued field `K` of residue characteristic zero, every finite intermediate field `L` of
`AlgebraicClosure K / K` has trivial defect `defect L v = 1` (by Kuhlmann, Lemma 11.17). -/
theorem defect_eq_one_of_charZero_residueField {K : Type u} [Field K] [ValuativeRel K]
    [CharZero 𝓀[K]] (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : extensions K L) :
    defect L v = 1 := by
  obtain ⟨n, hn⟩ := exists_defect_eq_pow L v
  have hp : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
  simpa [hp] using hn

/-- **Kuhlmann, Theorem 11.23**: every valued field of residue characteristic zero is a defectless
field. -/
theorem IsDefectless.of_charZero_residueField (K : Type u) [Field K] [ValuativeRel K]
    [CharZero 𝓀[K]] :
    IsDefectless K := by
  rw [isDefectless_iff_forall_normal_defect_eq_one]
  intro N _ _ v
  exact defect_eq_one_of_charZero_residueField N v

/-- Every valued field `K` of residue characteristic zero is defectless in every finite extension
`L / K` (in full universe generality; **Kuhlmann, Theorem 11.23**). -/
theorem isDefectlessIn_of_charZero_residueField (K : Type u) (L : Type v) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [ValuativeRel K] [CharZero 𝓀[K]] :
    IsDefectlessIn K L := by
  have : IsDefectless K := IsDefectless.of_charZero_residueField K
  exact IsDefectless.isDefectlessIn L

end ResidueCharZero

end ValuativeRel

namespace ValuativeExtension

section ResidueCharZero

/-- Henselian Type-level form of **Kuhlmann, Theorem 11.23**: for a henselian valued field `K` of
residue characteristic zero and any finite valuative extension `L / K`,
`e(L/K) * f(L/K) = [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_eq_finrank_of_charZero_of_isHenselian
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [ValuativeRel.IsHenselian K]
    [CharZero 𝓀[K]] :
    ramificationIdx K L * inertiaDeg K L = Module.finrank K L := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := L)
  have hp : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
  simpa [hp] using hn.symm

/-- Normal Type-level form of **Kuhlmann, Theorem 11.23**: for a finite normal valuative extension
`L / K` of residue characteristic zero, `e(L/K) * f(L/K) * g = [L : K]`. -/
theorem ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_charZero_of_normal
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Normal K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharZero 𝓀[K]] :
    ramificationIdx K L * inertiaDeg K L * Nat.card (ValuativeRel.extensions K L) =
      Module.finrank K L := by
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_mul_natCard_of_normal (K := K) (L := L)
  have hp : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
  simpa [hp] using hn.symm

end ResidueCharZero

end ValuativeExtension
