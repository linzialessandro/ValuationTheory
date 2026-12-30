/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Converse
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# `p`-th roots over an intermediate field

An algebraic closure of an intermediate field of `AlgebraicClosure K / K` may be
identified with `AlgebraicClosure K`. Under that identification, `F^{1/p}` is the
set of elements of `AlgebraicClosure K` whose `p`-th power lies in `F`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- `AlgebraicClosure K` is algebraic over every intermediate field. (Kuhlmann, Lemma 14.1) -/
theorem isAlgebraic_algebraicClosure_over_intermediate
    (F : IntermediateField K (AlgebraicClosure K)) :
    Algebra.IsAlgebraic F (AlgebraicClosure K) :=
  Algebra.IsAlgebraic.tower_top (K := K) F

/-- `AlgebraicClosure K` is an algebraic closure of every intermediate field.
(Kuhlmann, Lemma 14.1) -/
theorem isAlgClosure_algebraicClosure_over_intermediate
    (F : IntermediateField K (AlgebraicClosure K)) :
    IsAlgClosure F (AlgebraicClosure K) :=
  { isAlgClosed := inferInstance
    isAlgebraic := isAlgebraic_algebraicClosure_over_intermediate F }

/-- Identify an algebraic closure of an intermediate field with `AlgebraicClosure K`.
(Kuhlmann, Lemma 14.1) -/
noncomputable def algebraicClosureEquivIntermediate
    (F : IntermediateField K (AlgebraicClosure K)) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure K :=
  have : IsAlgClosure F (AlgebraicClosure K) :=
    isAlgClosure_algebraicClosure_over_intermediate F
  IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)

/-- Elements of `AlgebraicClosure K` whose `p`-th power lies in `F`. (Kuhlmann, Lemma 14.1) -/
noncomputable def relativePthRootField
    (F : IntermediateField K (AlgebraicClosure K)) :
    IntermediateField F (AlgebraicClosure K) where
  carrier := { x | x ^ p ∈ F }
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ p ∈ F
    rw [mul_pow]
    exact mul_mem hx hy
  one_mem' := by
    change (1 : AlgebraicClosure K) ^ p ∈ F
    simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ^ p ∈ F
    have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap
        (algebraMap K (AlgebraicClosure K)).injective p
    rw [add_pow_char]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : AlgebraicClosure K) ^ p ∈ F
    simp [zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))]
  algebraMap_mem' := by
    intro r
    change (algebraMap F (AlgebraicClosure K) r) ^ p ∈ F
    have hr : algebraMap F (AlgebraicClosure K) (r ^ p) =
        (r ^ p : F) :=
      rfl
    rw [← map_pow, hr]
    exact (r ^ p).2
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ p ∈ F
    rw [inv_pow]
    exact inv_mem hx

/-- Membership in the relative `p`-th root field. (Kuhlmann, Lemma 14.1) -/
theorem mem_relativePthRootField
    {F : IntermediateField K (AlgebraicClosure K)}
    {x : AlgebraicClosure K} :
    x ∈ relativePthRootField (p := p) F ↔ x ^ p ∈ F :=
  Iff.rfl

omit [Fact p.Prime] in
/-- An intermediate field has characteristic `p` when `K` does. (Kuhlmann, Lemma 14.1) -/
theorem charP_intermediateField
    (F : IntermediateField K (AlgebraicClosure K)) : CharP F p :=
  charP_of_injective_algebraMap (algebraMap K F).injective p

/-- The algebraic-closure equivalence sends `F^{1/p}` onto the relative
`p`-th root field. (Kuhlmann, Lemma 14.1) -/
theorem algebraicClosureEquivIntermediate_mem_pthRootField
    (F : IntermediateField K (AlgebraicClosure K))
    (x : AlgebraicClosure F) :
    x ∈ pthRootField F ↔
      algebraicClosureEquivIntermediate F x ∈
        relativePthRootField (p := p) F := by
  have : CharP F p := charP_intermediateField F
  rw [mem_pthRootField, mem_relativePthRootField]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp hx
    have hmap :
        algebraicClosureEquivIntermediate F (x ^ p) =
          algebraicClosureEquivIntermediate F x ^ p :=
      map_pow _ _ _
    have hy' : algebraicClosureEquivIntermediate F (x ^ p) =
        algebraMap F (AlgebraicClosure K) y := by
      rw [← hy]
      exact (algebraicClosureEquivIntermediate F).commutes y
    have : algebraicClosureEquivIntermediate F x ^ p =
        (y : AlgebraicClosure K) := by
      rw [← hmap, hy']
      rfl
    rw [this]
    exact y.2
  · intro hx
    refine IntermediateField.mem_bot.mpr ⟨⟨_, hx⟩, ?_⟩
    apply (algebraicClosureEquivIntermediate F).injective
    have hmap :
        algebraicClosureEquivIntermediate F (x ^ p) =
          algebraicClosureEquivIntermediate F x ^ p :=
      map_pow _ _ _
    rw [hmap]
    have hcomm := (algebraicClosureEquivIntermediate F).commutes
      (⟨algebraicClosureEquivIntermediate F x ^ p, hx⟩ : F)
    have hcoe :
        algebraMap F (AlgebraicClosure K)
            (⟨algebraicClosureEquivIntermediate F x ^ p, hx⟩ : F) =
          algebraicClosureEquivIntermediate F x ^ p :=
      rfl
    rw [hcoe] at hcomm
    exact hcomm

/-- Transport a finite intermediate field along the algebraic-closure
equivalence. (Kuhlmann, Lemma 14.1) -/
noncomputable def mapIntermediateAlgebraicClosure
    (F : IntermediateField K (AlgebraicClosure K))
    (L : IntermediateField F (AlgebraicClosure F)) :
    IntermediateField F (AlgebraicClosure K) :=
  L.map (algebraicClosureEquivIntermediate F).toAlgHom

/-- The transported intermediate field is `F`-isomorphic to the original. (Kuhlmann, Lemma 14.1) -/
noncomputable def mapIntermediateAlgebraicClosureEquiv
    (F : IntermediateField K (AlgebraicClosure K))
    (L : IntermediateField F (AlgebraicClosure F)) :
    L ≃ₐ[F] mapIntermediateAlgebraicClosure F L :=
  IntermediateField.equivMap L (algebraicClosureEquivIntermediate F).toAlgHom

/-- Transport preserves finite dimension. (Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_mapIntermediateAlgebraicClosure
    (F : IntermediateField K (AlgebraicClosure K))
    (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] :
    FiniteDimensional F (mapIntermediateAlgebraicClosure F L) :=
  (mapIntermediateAlgebraicClosureEquiv F L).toLinearEquiv.finiteDimensional

end ValuativeRel
