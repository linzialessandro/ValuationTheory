/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectless

/-!
# The defect under tame extensions (Kuhlmann, Lemma 13.4)

Let `(K, v)` be a henselian valued field with algebraic closure `K̃`, `(F / K, v)` a tame
extension (`F : IntermediateField K K̃` with `IsTame K F`), and `(E / K, v)` a finite extension
inside `K̃`. By Kuhlmann, Theorem 13.2 (`le_absoluteRamificationField_of_isTame`), `F` lies in
the absolute ramification field `K^r`, so Kuhlmann, Lemma 11.78 and Theorem 11.79 apply directly
to `F` (in the henselian setting with `Ω = K̃`, as in `ShiftingDefect.lean` and
`ShiftingDefectless.lean`).

## Main results

* `ValuativeRel.finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq_of_isTame` :
  **Kuhlmann, Lemma 13.4** (`n / (e * f)` form).
* `ValuativeRel.isDefectlessIn_sup_iff_of_isTame` :
  **Kuhlmann, Lemma 13.4** (`IsDefectlessIn` form).
* `ValuativeRel.defect_sup_eq_of_isTame` :
  **Kuhlmann, Lemma 13.4** (defect form).
* `ValuativeRel.isDefectless_iff_of_isTame` :
  **Kuhlmann, Lemma 13.4** (second sentence, read for the tame extension `F`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Lemma 13.4.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 13.4** (`n / (e * f)` form): for a henselian valued field `(K, v)` with
`Ω = K̃` (as in Lemma 11.78), any tame extension `F / K`, and any finite intermediate field `E` of
`K̃ / K`, `[E ⊔ F : F] / (e(E ⊔ F / F) * f(E ⊔ F / F)) = [E : K] / (e(E / K) * f(E / K))`. -/
theorem finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq_of_isTame
    (F E : IntermediateField K K̃) (hF : IsTame K F) [FiniteDimensional K E] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap F K̃)
    letI := ValuativeRel.comap (algebraMap E K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F)) K̃)
    haveI : ValuativeExtension K E := by
      have := absoluteValuativeExtension K
      exact ValuativeExtension.valuativeExtension_of_intermediateField E
    haveI : ValuativeExtension F (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F)) :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    (Module.finrank F (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F)) : ℚ) /
        (ValuativeExtension.ramificationIdx F
            (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F)) *
          ValuativeExtension.inertiaDeg F
            (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F))) =
      (Module.finrank K E : ℚ) /
        (ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E) :=
  finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq F E (le_absoluteRamificationField_of_isTame hF)

/-- **Kuhlmann, Lemma 13.4** (`IsDefectlessIn` form): for a henselian valued field `(K, v)` with
`Ω = K̃` (as in Lemma 11.78), any tame extension `F / K`, and any finite intermediate field `E` of
`K̃ / K`, `E ⊔ F / F` is defectless if and only if `E / K` is defectless. -/
theorem isDefectlessIn_sup_iff_of_isTame
    (F E : IntermediateField K K̃) (hF : IsTame K F) [FiniteDimensional K E] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap F K̃)
    IsDefectlessIn F (IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F)) ↔
      IsDefectlessIn K E :=
  isDefectlessIn_sup_iff F E (le_absoluteRamificationField_of_isTame hF)

/-- **Kuhlmann, Lemma 13.4** (defect form): for a henselian valued field `(K, v)` with `Ω = K̃`
(as in Lemma 11.78), any tame extension `F / K`, any finite intermediate field `E` of `K̃ / K`,
and any `EF' : IntermediateField F (AlgebraicClosure F)` isomorphic to `E ⊔ F` over `F`,
`d(EF' / F, v') = d(E / K, v)`. -/
theorem defect_sup_eq_of_isTame
    (F E : IntermediateField K K̃) (hF : IsTame K F) [FiniteDimensional K E]
    (v : extensions K E)
    (EF' : IntermediateField F (AlgebraicClosure F))
    (e : IntermediateField.extendScalars (le_sup_right : F ≤ E ⊔ F) ≃ₐ[F] EF')
    (v' : letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap F K̃)
      extensions F EF') :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap F K̃)
    haveI : FiniteDimensional F EF' :=
      letI := finiteDimensional_extendScalars_sup F E
      e.toLinearEquiv.finiteDimensional
    defect EF' v' = defect E v :=
  defect_sup_eq F E (le_absoluteRamificationField_of_isTame hF) v EF' e v'

/-- **Kuhlmann, Lemma 13.4** (second sentence, read for `F`): for a henselian valued field `(K, v)`
with `Ω = K̃` (as in Lemma 11.78 and Theorem 11.79) and any tame extension `F / K`, carrying the
unique extension of `v`, `(F, v)` is a defectless field if and only if `(K, v)` is.

Note: the book states "Further, `(L, v)` is a defectless field if and only if `(K, v)` is", where
`L / K` is the finite extension and `F / K` is the tame extension. Since this is introduced as a
consequence of Lemma 11.78 and Theorem 11.79, it is read here with `F` in place of `L`; the literal
`L`-reading is false in general (for a finite extension `L / K`, Kuhlmann, Lemma 11.9(b) gives
`IsDefectless K ↔ IsDefectless L ∧ IsDefectlessIn K L`). -/
theorem isDefectless_iff_of_isTame (F : IntermediateField K K̃) (hF : IsTame K F) :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap F K̃)
    IsDefectless F ↔ IsDefectless K :=
  isDefectless_iff_of_le_absoluteRamificationField F (le_absoluteRamificationField_of_isTame hF)

end ValuativeRel
