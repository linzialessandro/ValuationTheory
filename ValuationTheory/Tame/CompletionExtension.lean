/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CompletionHenselian

/-!
# Finite extensions and the completion

Supporting lemmas for Kuhlmann's *Valuation Theory*, §14.10, Theorem 14.37: a henselian field
`K` of characteristic `p > 0` is separably defectless if and only if `K^c` is defectless.

* `natDegree_map_completion`, `minpoly_completion_eq_of_aeval_eq_zero`,
  `minpoly_completion_eq_map`, `finrank_adjoin_completion_of_aeval_eq_zero`,
  `finrank_adjoin_completion`, `finrank_adjoin_completion_eq_finrank` : degree preservation,
  equation (14.20): for `K` henselian and `α` separable over `K`, `[K^c(α) : K^c] = [K(α) : K]`.
* `ramificationIdx_completion`, `inertiaDeg_completion` : `e(K^c/K) = f(K^c/K) = 1`.
* `ramificationIdx_completion_tower`, `inertiaDeg_completion_tower`,
  `isImmediate_completion_tower_iff` : `e`, `f` and immediacy over `K^c` agree with those
  over `K` for any valued extension of `K^c`.
* `ramificationIdx_completion_eq_of_isImmediate`, `inertiaDeg_completion_eq_of_isImmediate` :
  equation (14.21): if `M ⊇ L, K^c` with `M / L` immediate (e.g. `M = L.K^c ⊆ L^c`), then
  `e(M/K^c) = e(L/K)` and `f(M/K^c) = f(L/K)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.10, Theorem 14.37.
-/

@[expose] public section
open scoped ValuativeRel IntermediateField
open ValuativeExtension
universe u
namespace ValuativeRel

section Degree
variable {K : Type u} [Field K] [ValuativeRel K]

/-- Mapping a polynomial to `Completion K` preserves its degree (Kuhlmann, §14.10, (14.20)). -/
theorem natDegree_map_completion (p : Polynomial K) :
    (p.map (algebraMap K (Completion K))).natDegree = p.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap K (Completion K)).injective p

variable [IsHenselian K]

/-- For `K` henselian and `α` separable over `K`, the image of `minpoly K α` in
`(Completion K)[X]` is the minimal polynomial over `Completion K` of each of its roots
(Kuhlmann, §14.10, proof of Theorem 14.37, (14.20)). -/
theorem minpoly_completion_eq_of_aeval_eq_zero {L : Type*} [Field L] [Algebra K L] {α : L}
    (hα : IsSeparable K α) {E : Type*} [Field E] [Algebra (Completion K) E] {β : E}
    (hβ : Polynomial.aeval β ((minpoly K α).map (algebraMap K (Completion K))) = 0) :
    minpoly (Completion K) β = (minpoly K α).map (algebraMap K (Completion K)) :=
  (minpoly.eq_of_irreducible_of_monic (irreducible_minpoly_map_completion hα) hβ
    ((minpoly.monic hα.isIntegral).map (algebraMap K (Completion K)))).symm

/-- A root `β` of the image of `minpoly K α` (`α` separable, `K` henselian) generates an
extension of `Completion K` of degree `[K(α) : K]` (Kuhlmann, §14.10, (14.20)). -/
theorem finrank_adjoin_completion_of_aeval_eq_zero {L : Type*} [Field L] [Algebra K L]
    {α : L} (hα : IsSeparable K α) {E : Type*} [Field E] [Algebra (Completion K) E] {β : E}
    (hβ : Polynomial.aeval β ((minpoly K α).map (algebraMap K (Completion K))) = 0) :
    Module.finrank (Completion K) (Completion K)⟮β⟯ = Module.finrank K K⟮α⟯ := by
  have hint : IsIntegral (Completion K) β := by
    by_contra h
    have h0 := minpoly.eq_zero h
    rw [minpoly_completion_eq_of_aeval_eq_zero hα hβ] at h0
    exact ((minpoly.monic hα.isIntegral).map (algebraMap K (Completion K))).ne_zero h0
  rw [IntermediateField.adjoin.finrank hint, IntermediateField.adjoin.finrank hα.isIntegral,
    minpoly_completion_eq_of_aeval_eq_zero hα hβ, natDegree_map_completion]

/-- In a tower `K ⊆ Completion K ⊆ E`, the minimal polynomial over `Completion K` of an element
`α` separable over the henselian field `K` is the image of `minpoly K α`
(Kuhlmann, §14.10, (14.20)). -/
theorem minpoly_completion_eq_map {E : Type*} [Field E] [Algebra K E]
    [Algebra (Completion K) E] [IsScalarTower K (Completion K) E] {α : E}
    (hα : IsSeparable K α) :
    minpoly (Completion K) α = (minpoly K α).map (algebraMap K (Completion K)) :=
  minpoly_completion_eq_of_aeval_eq_zero hα
    (by rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval K α)

/-- **Degree preservation** (Kuhlmann, §14.10, (14.20)): in a tower `K ⊆ Completion K ⊆ E`
with `K` henselian and `α` separable over `K`, `[K^c(α) : K^c] = [K(α) : K]`. -/
theorem finrank_adjoin_completion {E : Type*} [Field E] [Algebra K E]
    [Algebra (Completion K) E] [IsScalarTower K (Completion K) E] {α : E}
    (hα : IsSeparable K α) :
    Module.finrank (Completion K) (Completion K)⟮α⟯ = Module.finrank K K⟮α⟯ :=
  finrank_adjoin_completion_of_aeval_eq_zero hα
    (by rw [Polynomial.aeval_map_algebraMap]; exact minpoly.aeval K α)

/-- **Degree preservation** for a separable extension `L = K(α)` (Kuhlmann, §14.10, (14.20)):
the compositum `L.K^c = K^c(α)` has degree `[L : K]` over `K^c`. -/
theorem finrank_adjoin_completion_eq_finrank {E : Type*} [Field E] [Algebra K E]
    [Algebra (Completion K) E] [IsScalarTower K (Completion K) E]
    {L : IntermediateField K E} {α : E} (hα : IsSeparable K α) (hL : K⟮α⟯ = L) :
    Module.finrank (Completion K) (Completion K)⟮α⟯ = Module.finrank K L := by
  subst hL
  exact finrank_adjoin_completion hα
end Degree

section RamificationInertia

/-- The completion does not change the value group: `e(K^c/K) = 1`
(Kuhlmann, §14.10, proof of Theorem 14.37). -/
theorem ramificationIdx_completion (K : Type u) [Field K] [ValuativeRel K] :
    ValuativeExtension.ramificationIdx K (Completion K) = 1 :=
  ValuativeExtension.ramificationIdx_eq_one_iff.mpr
    (mapValueGroupWithZero_completion_surjective K)

/-- The completion does not change the residue field: `f(K^c/K) = 1`
(Kuhlmann, §14.10, proof of Theorem 14.37). -/
theorem inertiaDeg_completion (K : Type u) [Field K] [ValuativeRel K] :
    ValuativeExtension.inertiaDeg K (Completion K) = 1 :=
  ValuativeExtension.inertiaDeg_eq_one_iff.mpr (algebraMap_residueField_completion_surjective K)

variable {K : Type u} [Field K] [ValuativeRel K] {M : Type*} [Field M] [ValuativeRel M]
  [Algebra K M] [Algebra (Completion K) M] [IsScalarTower K (Completion K) M]
  [ValuativeExtension K M] [ValuativeExtension (Completion K) M]

/-- For a valued extension `M` of `Completion K`, `e(M/K^c) = e(M/K)`
(Kuhlmann, §14.10, proof of Theorem 14.37). -/
theorem ramificationIdx_completion_tower :
    ValuativeExtension.ramificationIdx (Completion K) M =
      ValuativeExtension.ramificationIdx K M := by
  have h := ramificationIdx_mul_ramificationIdx (K := K) (F := Completion K) (L := M)
  rwa [ramificationIdx_completion, one_mul] at h

/-- For a valued extension `M` of `Completion K`, `f(M/K^c) = f(M/K)`
(Kuhlmann, §14.10, proof of Theorem 14.37). -/
theorem inertiaDeg_completion_tower :
    ValuativeExtension.inertiaDeg (Completion K) M = ValuativeExtension.inertiaDeg K M := by
  have h := inertiaDeg_mul_inertiaDeg (K := K) (F := Completion K) (L := M)
  rwa [inertiaDeg_completion, one_mul] at h

/-- A valued extension `M` of `Completion K` is immediate over `Completion K` if and only if it
is immediate over `K` (Kuhlmann, §14.10, proof of Theorem 14.37). -/
theorem isImmediate_completion_tower_iff :
    ValuativeExtension.IsImmediate (Completion K) M ↔ ValuativeExtension.IsImmediate K M := by
  rw [isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
    isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one,
    ramificationIdx_completion_tower (K := K) (M := M),
    inertiaDeg_completion_tower (K := K) (M := M)]

variable {L : Type*} [Field L] [ValuativeRel L] [Algebra K L] [ValuativeExtension K L]
  [Algebra L M] [IsScalarTower K L M] [ValuativeExtension L M]

/-- **Invariance of the ramification index** (Kuhlmann, §14.10, (14.21)): if `M` contains both
`L` and `Completion K` and `M / L` is immediate (as for `M = L.K^c ⊆ L^c`), then
`e(M/K^c) = e(L/K)`. -/
theorem ramificationIdx_completion_eq_of_isImmediate
    (hLM : ValuativeExtension.IsImmediate L M) :
    ValuativeExtension.ramificationIdx (Completion K) M =
      ValuativeExtension.ramificationIdx K L := by
  have h := ramificationIdx_mul_ramificationIdx (K := K) (F := L) (L := M)
  rw [(isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hLM).1,
    mul_one] at h
  rw [ramificationIdx_completion_tower (K := K) (M := M)]
  exact h.symm

/-- **Invariance of the inertia degree** (Kuhlmann, §14.10, (14.21)): if `M` contains both
`L` and `Completion K` and `M / L` is immediate (as for `M = L.K^c ⊆ L^c`), then
`f(M/K^c) = f(L/K)`. -/
theorem inertiaDeg_completion_eq_of_isImmediate (hLM : ValuativeExtension.IsImmediate L M) :
    ValuativeExtension.inertiaDeg (Completion K) M = ValuativeExtension.inertiaDeg K L := by
  have h := inertiaDeg_mul_inertiaDeg (K := K) (F := L) (L := M)
  rw [(isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hLM).2,
    mul_one] at h
  rw [inertiaDeg_completion_tower (K := K) (M := M)]
  exact h.symm
end RamificationInertia

end ValuativeRel
