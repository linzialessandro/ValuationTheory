/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Reference.Defs
public import ValuationTheory.Defect.Basic
public import ValuationTheory.Tame.Maximal
public import ValuationTheory.Tame.Theorem14_47
public import ValuationTheory.Tame.Theorem14_49

/-!
# Challenge statements: defect, tameness, Theorems 14.47 and 14.49

These statements use library notions that rest on henselization and absolute
ramification theory. Sanity lemmas in `Reference.Sanity` check that those
notions are not degenerate. Proofs are `sorry`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], equation (11.1),
  Lemma 11.1, §13.1, Theorem 13.2, Theorems 14.47 and 14.49.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeRel

namespace Challenge

universe u

/-- Index: equation (11.1). Defect `d(L/K, v) = [L^h : K^h] / (e f)`.

The numerator is Mathlib's `Module.finrank` of the henselizations. The
denominator uses the reference ramification index and inertia degree. -/
noncomputable def defect {K : Type u} [Field K] [ValuativeRel K]
    (L : IntermediateField K (AlgebraicClosure K))
    (v : extensions K L) : ℚ :=
  let u := chooseExtensionToAlgClosure L v
  let Kh := henselization u
  let Lh := IntermediateField.extendScalars
    (le_sup_right : Kh ≤ L ⊔ Kh)
  letI := v.1
  haveI : ValuativeExtension K L := v.2
  (Module.finrank Kh Lh : ℚ) /
    (Reference.ramificationIdx K L * Reference.inertiaDeg K L)

/-- Index: equation (11.1). The library defect equals the restated formula. -/
theorem defect_eq_localDegree_div {K : Type u} [Field K] [ValuativeRel K]
    (L : IntermediateField K (AlgebraicClosure K)) (v : extensions K L) :
    ValuativeRel.defect L v = defect L v := by
  sorry

/-- Index: Lemma 11.1. Over a henselian base, `d = [L : K] / (e f)`. -/
theorem defect_eq_finrank_div_of_isHenselian {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (v : extensions K L) :
    ValuativeRel.defect L v =
      (Module.finrank K L : ℚ) /
        (extensionRamificationIdx v * extensionInertiaDeg v) := by
  sorry

/-- Index: §13.1. Tame means every finite subextension satisfies (TE1)–(TE3). -/
def IsTame {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  ∀ E : IntermediateField K (AlgebraicClosure K), E ≤ L → FiniteDimensional K E →
    SatisfiesTameExtensionConditions K E

/-- Index: Theorem 13.2. Tame extensions are exactly the subfields of `K^r`. -/
theorem isTame_iff_le_absoluteRamificationField {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) :
    IsTame L ↔ L ≤ absoluteRamificationField K := by
  sorry

/-- Index: Theorem 14.47. Characterization of a henselian-by-finite field. -/
theorem theorem14_47 {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) :
    let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
    let vh := henselianPart v
    let vcK := @ValuativeRel.comap K Kh _ _ (coreValuativeRel vKh) (algebraMap K Kh)
    (Module.finrank K Kh = 2 ∧
      ∃ i : Kh, i ^ 2 = -1 ∧ IntermediateField.adjoin K ({i} : Set Kh) = ⊤) ∧
    Nat.card (@extensions K Kh _ _ _ v) = 2 ∧
    (∀ u : @extensions K Kh _ _ _ v, @IsDefectless Kh _ u.1) ∧
    (IsRealClosed (letI := vh; 𝓀[K]) ∧ CharZero (letI := vh; 𝓀[K])) ∧
    (∃ vhKh : @extensions K Kh _ _ _ vh, vKh.IsCoarsening vhKh.1 ∧
      IsAlgClosed (letI := vhKh.1; 𝓀[Kh]) ∧ CharZero (letI := vhKh.1; 𝓀[Kh]) ∧
      @ValuativeExtension.inertiaDeg K Kh _ _ vh vhKh.1 _ vhKh.2 = 2) ∧
    (∀ w : ValuativeRel K, v.IsCoarsening w → w.IsCoarsening vh → w ≠ vh →
      IsAlgClosed (letI := w; 𝓀[K])) ∧
    (IsSemireal K ∧ ¬ ∃ (_ : LinearOrder K),
      IsStrictOrderedRing K ∧ IsCompatibleWithOrder v) ∧
    (vh.IsCoarsening vcK ∧ ∀ w : ValuativeRel K, vh.IsCoarsening w →
      (IsRealClosed (letI := w; 𝓀[K]) ↔ w.IsCoarsening vcK)) := by
  sorry

/-- Index: Theorem 14.49. Maximal-by-finite non-henselian fields. -/
theorem theorem14_49 {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K) :
    IsMaximalField (Henselization K) ∧
      ValuativeExtension.IsImmediate K (Henselization K) ∧
        (Module.finrank K (Henselization K) = 2 ∧
          ∃ i : Henselization K, i ^ 2 = -1 ∧
            IntermediateField.adjoin K ({i} : Set (Henselization K)) = ⊤) ∧
          @IsMaximalField K _ (henselianPart v) ∧
            (¬ IsTrivial (henselianPart v) →
              (letI := valuativeUniformSpace K; CompleteSpace K)) ∧
              (IsTrivial (henselianPart v) → IsAlmostMaximal K) := by
  sorry

end Challenge
