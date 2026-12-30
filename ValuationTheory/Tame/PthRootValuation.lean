/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusTransport
public import ValuationTheory.Tame.InseparablyDefectless
public import ValuationTheory.ExtensionExistence
public import ValuationTheory.Ramification.InertiaField

/-!
# Valuations on `K^{1/p}` and residue characteristic

A chosen extension of `v` to `AlgebraicClosure K` restricts to every purely
inseparable intermediate field. In characteristic `p`, the residue field also
has characteristic `p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable (K : Type u) [Field K] [ValuativeRel K]

/-- A chosen extension of the valuative relation on `K` to `AlgebraicClosure K`.
(Kuhlmann, Lemma 14.1) -/
noncomputable def chosenAlgebraicClosureExtension :
    extensions K (AlgebraicClosure K) :=
  ⟨(ValuativeExtension.exists_valuativeRel K (AlgebraicClosure K)).choose,
    (ValuativeExtension.exists_valuativeRel K (AlgebraicClosure K)).choose_spec⟩

/-- The valuative relation on `AlgebraicClosure K` given by the chosen extension.
(Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def algebraicClosureValuativeRel :
    ValuativeRel (AlgebraicClosure K) :=
  (chosenAlgebraicClosureExtension K).1

/-- `AlgebraicClosure K` with the chosen relation is a valuative extension of `K`.
(Kuhlmann, Lemma 14.1) -/
theorem algebraicClosureValuativeExtension :
    letI := algebraicClosureValuativeRel K
    ValuativeExtension K (AlgebraicClosure K) :=
  (chosenAlgebraicClosureExtension K).2

variable {K}

/-- Restrict the chosen relation on `AlgebraicClosure K` to an intermediate field.
(Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def intermediateValuativeRel
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := algebraicClosureValuativeRel K
    ValuativeRel L :=
  letI := algebraicClosureValuativeRel K
  ValuativeRel.comap (algebraMap L (AlgebraicClosure K))

/-- An intermediate field with the restricted relation is a valuative extension of `K`.
(Kuhlmann, Lemma 14.1) -/
theorem valuativeExtension_intermediate
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := algebraicClosureValuativeRel K
    haveI := algebraicClosureValuativeExtension K
    letI := intermediateValuativeRel L
    ValuativeExtension K L := by
  let := algebraicClosureValuativeRel K
  have := algebraicClosureValuativeExtension K
  let := intermediateValuativeRel L
  exact ValuativeExtension.valuativeExtension_of_intermediateField L

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- In characteristic `p`, the residue field also has characteristic `p`. (Kuhlmann, Lemma 14.1) -/
theorem charP_residueField_of_charP : CharP 𝓀[K] p := by
  have hp0 : (p : 𝒪[K]) = 0 := Subtype.ext (by simp)
  have : (p : 𝓀[K]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hp0, map_zero]
  have hne1 : ringChar 𝓀[K] ≠ 1 := fun h1 ↦
    (one_ne_zero : (1 : 𝓀[K]) ≠ 0) (by
      simpa using (ringChar.spec 𝓀[K] 1).mpr (by rw [h1]))
  exact ((Fact.out : p.Prime).eq_one_or_self_of_dvd _
    (ringChar.dvd this)).resolve_left hne1 ▸ ringChar.charP 𝓀[K]

/-- The residue characteristic exponent equals `p` when `char K = p`. (Kuhlmann, Lemma 14.1) -/
theorem ringExpChar_residueField_of_charP : ringExpChar 𝓀[K] = p := by
  have : CharP 𝓀[K] p := charP_residueField_of_charP (K := K) (p := p)
  rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left (Fact.out : p.Prime).one_le]

omit [ValuativeRel K] in
/-- Frobenius sends the image of `K` in `K^{1/p}` onto `K^p`. (Kuhlmann, Lemma 14.1) -/
theorem pthRootFieldEquiv_algebraMap (c : K) :
    pthRootFieldEquiv (K := K) (p := p)
      (algebraMap K (pthRootField K) c) = c ^ p := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  change algebraMap K (AlgebraicClosure K)
      (pthRootToBase (algebraMap K (pthRootField K) c)) =
    algebraMap K (AlgebraicClosure K) (c ^ p)
  rw [algebraMap_pthRootToBase, map_pow]
  rfl

end ValuativeRel
