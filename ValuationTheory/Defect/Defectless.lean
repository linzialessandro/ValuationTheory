/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Basic
public import ValuationTheory.DiscreteComplete
public import ValuationTheory.Henselian.Complete
public import ValuationTheory.Ostrowski.Equality

/-!
# Defectless finite extensions (Kuhlmann, §11.2)

For a finite field extension `L/K` and a valuative relation on `K`, this file defines the predicate
`ValuativeRel.IsDefectlessIn K L` asserting that the fundamental equality holds:

`∑ᶠ w : extensions K L, e(L/K, w) * f(L/K, w) = [L : K]`

following Kuhlmann (§11.2, “defectless in `L`”), in full universe generality (`K : Type u`,
`L : Type v`).

## Main definitions

* `ValuativeRel.IsDefectlessIn` : fundamental equality
  `(∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w) = Module.finrank K L`
  (Kuhlmann, §11.2).

## Main results

* `ValuativeRel.isDefectlessIn_iff_sum_eq_finrank` : `Fintype` sum characterization.
* `ValuativeRel.isDefectlessIn_congr` : invariance of `IsDefectlessIn K L` under `L ≃ₐ[K] L'`.
* `ValuativeRel.isDefectlessIn_iff_forall_defect_eq_one` : for a finite intermediate field `L` of
  `AlgebraicClosure K / K`, `IsDefectlessIn K L ↔ ∀ v : extensions K L, defect L v = 1`.
* `ValuativeRel.isDefectlessIn_iff_defect_eq_one_of_normal`,
  `ValuativeRel.isDefectlessIn_iff_defect_eq_one_of_subsingleton`,
  `ValuativeRel.isDefectlessIn_iff_defect_eq_one_of_isHenselian` :
  **Kuhlmann, Corollary 11.13** (normal or unique extension: `IsDefectlessIn K L ↔ d(L/K, v) = 1`).
* `ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton`,
  `ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_normal`:
  Type-general specializations for unique extensions and normal extensions.
* `ValuativeRel.finrank_eq_one_of_isImmediate_of_isDefectlessIn` : finite case of
  **Kuhlmann, Corollary 11.7** (a finite immediate defectless extension with a unique valuation
  extension is trivial).
* `ValuativeRel.isDefectlessIn_self`, `ValuativeRel.isDefectlessIn_bot` : trivial extensions are
  defectless.
* `ValuativeRel.isDefectlessIn_of_isDiscreteValuationRing`,
  `ValuativeRel.isDefectlessIn_of_isDiscreteValuationRing_of_isSeparable` : DVR defectlessness
  from Stage 5 Ostrowski equality.
* `ValuativeRel.isDefectlessIn_of_completeSpace_of_isDiscrete` : complete discrete rank-at-most-one
  defectlessness from Stage 3 and Stage 4.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.2 (“Defectless
  extensions and defectless fields”), Corollary 11.7, Corollary 11.13.
-/

@[expose] public section

open scoped ValuativeRel

universe u v w

namespace ValuativeRel

section IsDefectlessIn

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] [ValuativeRel K]

/-- `(K, v)` is *defectless in `L`* if equality holds in Ostrowski's fundamental inequality (7.26):
`∑ᶠ w : extensions K L, e(L/K, w) * f(L/K, w) = [L : K]`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.2).

Intended for finite extensions `[FiniteDimensional K L]`. -/
def IsDefectlessIn : Prop :=
  (∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w) =
    Module.finrank K L

/-- `Fintype` sum characterization of `IsDefectlessIn K L`. -/
theorem isDefectlessIn_iff_sum_eq_finrank [Fintype (extensions K L)] :
    IsDefectlessIn K L ↔
      ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w =
        Module.finrank K L := by
  rw [IsDefectlessIn, finsum_eq_sum_of_fintype]

/-- By Ostrowski's fundamental inequality (Theorem 7.49), a finite extension `L/K` is defectless if
and only if `[L : K] ≤ ∑ᶠ w, e(w) * f(w)`. -/
theorem isDefectlessIn_iff_finrank_le_finsum [FiniteDimensional K L] :
    IsDefectlessIn K L ↔
      Module.finrank K L ≤
        ∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w :=
  ⟨fun h ↦ h.ge, fun h ↦
    le_antisymm (finsum_extensionRamificationIdx_mul_extensionInertiaDeg_le_finrank K L) h⟩

/-- Transport of `IsDefectlessIn` along a `K`-algebra equivalence `e : L ≃ₐ[K] L'`
(Kuhlmann, §11.2). -/
theorem isDefectlessIn_congr {K : Type u} {L : Type v} {L' : Type w}
    [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L'] [ValuativeRel K]
    (e : L ≃ₐ[K] L') :
    IsDefectlessIn K L ↔ IsDefectlessIn K L' := by
  unfold IsDefectlessIn
  rw [e.toLinearEquiv.finrank_eq]
  have hsum :
      (∑ᶠ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w) =
        ∑ᶠ w' : extensions K L', extensionRamificationIdx w' * extensionInertiaDeg w' := by
    rw [← finsum_comp_equiv (extensionsEquivOfAlgEquiv e)]
    congr 1
    ext w
    rw [extensionRamificationIdx_extensionsEquivOfAlgEquiv,
      extensionInertiaDeg_extensionsEquivOfAlgEquiv]
  rw [hsum]

/-- When the extension of the valuative relation from `K` to `L` is unique, `IsDefectlessIn K L` is
equivalent to `e(L/K) * f(L/K) = [L : K]` (Kuhlmann, §11.2, equation (7.28)). -/
theorem isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L]
    [Subsingleton (extensions K L)] :
    IsDefectlessIn K L ↔
      ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L =
        Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [isDefectlessIn_iff_sum_eq_finrank,
    sum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_of_subsingleton]

/-- For a finite normal valuative extension `L/K`, `IsDefectlessIn K L` is equivalent to
`e(L/K) * f(L/K) * g = [L : K]`, where `g = Nat.card (extensions K L)`
(Kuhlmann, §11.2, Corollary 7.50). -/
theorem isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_mul_natCard_eq_finrank_of_normal
    [FiniteDimensional K L] [Normal K L] [w₀ : ValuativeRel L] [h₀ : ValuativeExtension K L] :
    IsDefectlessIn K L ↔
      ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L *
          Nat.card (extensions K L) =
        Module.finrank K L := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  let ext₀ : extensions K L := ⟨w₀, h₀⟩
  have hconst : ∀ w : extensions K L,
      extensionRamificationIdx w * extensionInertiaDeg w =
        ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L := fun w ↦ by
    rw [extensionRamificationIdx_eq_of_normal w ext₀, extensionInertiaDeg_eq_of_normal w ext₀]
    rfl
  rw [isDefectlessIn_iff_sum_eq_finrank]
  simp [hconst, Finset.sum_const, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

/-- **Kuhlmann, Corollary 11.7** (finite case): a finite immediate extension `L/K` with a unique
valuation extension in which `K` is defectless has `[L : K] = 1`. -/
theorem finrank_eq_one_of_isImmediate_of_isDefectlessIn
    [FiniteDimensional K L] [ValuativeRel L] [ValuativeExtension K L]
    [Subsingleton (extensions K L)]
    (himm : ValuativeExtension.IsImmediate K L) (hdef : IsDefectlessIn K L) :
    Module.finrank K L = 1 := by
  have heq :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L).mp hdef
  obtain ⟨he, hf⟩ :=
    ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  rw [← heq, he, hf, one_mul]

end IsDefectlessIn

section IntermediateField

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- For a finite intermediate field `L` of `K̃/K`, `K` is defectless in `L` if and only if
`d(L/K, v) = 1` for every extension `v : extensions K L` (Kuhlmann, §11.2, equation (11.2)). -/
theorem isDefectlessIn_iff_forall_defect_eq_one (L : IntermediateField K K̃)
    [FiniteDimensional K L] :
    IsDefectlessIn K L ↔ ∀ v : extensions K L, defect L v = 1 := by
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [isDefectlessIn_iff_sum_eq_finrank, ← sum_localDegree_eq_finrank L,
    Finset.sum_eq_sum_iff_of_le (fun v _ ↦
      extensionRamificationIdx_mul_extensionInertiaDeg_le_localDegree L v)]
  simp [defect_eq_one_iff]

/-- **Kuhlmann, Corollary 11.13** (normal case): for a finite normal intermediate field `L` of
`K̃/K` and any extension `v : extensions K L`, `K` is defectless in `L` if and only if
`d(L/K, v) = 1`. -/
theorem isDefectlessIn_iff_defect_eq_one_of_normal (L : IntermediateField K K̃)
    [FiniteDimensional K L] [Normal K L] (v : extensions K L) :
    IsDefectlessIn K L ↔ defect L v = 1 := by
  rw [isDefectlessIn_iff_forall_defect_eq_one L]
  exact ⟨fun h ↦ h v, fun h w ↦ (defect_eq_of_normal L w v).trans h⟩

/-- **Kuhlmann, Corollary 11.13** (unique extension case): for a finite intermediate field `L` of
`K̃/K` admitting a unique extension `v : extensions K L`, `K` is defectless in `L` if and only if
`d(L/K, v) = 1`. -/
theorem isDefectlessIn_iff_defect_eq_one_of_subsingleton (L : IntermediateField K K̃)
    [FiniteDimensional K L] [Subsingleton (extensions K L)] (v : extensions K L) :
    IsDefectlessIn K L ↔ defect L v = 1 := by
  rw [isDefectlessIn_iff_forall_defect_eq_one L]
  exact ⟨fun h ↦ h v, fun h w ↦ Subsingleton.elim w v ▸ h⟩

/-- **Kuhlmann, Corollary 11.13** (henselian base): when `K` is henselian, for every finite
intermediate field `L` of `K̃/K` and the unique extension `v : extensions K L`, `K` is defectless
in `L` if and only if `d(L/K, v) = 1`. -/
theorem isDefectlessIn_iff_defect_eq_one_of_isHenselian [IsHenselian K]
    (L : IntermediateField K K̃) [FiniteDimensional K L] (v : extensions K L) :
    IsDefectlessIn K L ↔ defect L v = 1 := by
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  exact isDefectlessIn_iff_defect_eq_one_of_subsingleton L v

end IntermediateField

section KnownCases

/-- The trivial extension `K/K` is defectless. -/
theorem isDefectlessIn_self (K : Type u) [Field K] [ValuativeRel K] :
    IsDefectlessIn K K := by
  have : Subsingleton (extensions K K) := ⟨fun w₁ w₂ ↦ Subtype.ext <| by
    ext x y
    have h₁ : w₁.1.vle x y ↔ x ≤ᵥ y := w₁.2.vle_iff_vle x y
    have h₂ : w₂.1.vle x y ↔ x ≤ᵥ y := w₂.2.vle_iff_vle x y
    exact h₁.trans h₂.symm⟩
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K,
    ValuativeExtension.ramificationIdx_self, ValuativeExtension.inertiaDeg_self,
    Module.finrank_self, one_mul]

/-- The bottom intermediate field `⊥ : IntermediateField K L` is defectless over `K`. -/
theorem isDefectlessIn_bot (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] :
    IsDefectlessIn K (⊥ : IntermediateField K L) :=
  (isDefectlessIn_congr (IntermediateField.botEquiv K L).symm).mp (isDefectlessIn_self K)

/-- **DVR defectlessness** (from Stage 5 Ostrowski equality): if `(valuation K).valuationSubring`
is a discrete valuation ring and its integral closure in `L` is finite over it, then `K` is
defectless in `L`. -/
theorem isDefectlessIn_of_isDiscreteValuationRing (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [ValuativeRel K]
    [IsDiscreteValuationRing (valuation K).valuationSubring]
    [Module.Finite (valuation K).valuationSubring
      (integralClosure (valuation K).valuationSubring L)] :
    IsDefectlessIn K L :=
  finsum_extensionRamificationIdx_mul_extensionInertiaDeg_eq_finrank K L

/-- **DVR defectlessness (separable case)**: if `(valuation K).valuationSubring` is a discrete
valuation ring and `L/K` is finite separable, then `K` is defectless in `L`. -/
theorem isDefectlessIn_of_isDiscreteValuationRing_of_isSeparable (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [ValuativeRel K] [IsDiscreteValuationRing (valuation K).valuationSubring] :
    IsDefectlessIn K L := by
  have : Module.Finite (valuation K).valuationSubring
      (integralClosure (valuation K).valuationSubring L) :=
    IsIntegralClosure.finite (valuation K).valuationSubring K L _
  exact isDefectlessIn_of_isDiscreteValuationRing K L

/-- **Complete discrete defectlessness** (combining Stages 3 and 4): if `K` is complete for a
discrete valuation of rank at most one, then `K` is defectless in every finite extension `L/K`
(without assuming separability). -/
theorem isDefectlessIn_of_completeSpace_of_isDiscrete (K : Type u) (L : Type v)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscrete K] [IsRankLeOne K] :
    IsDefectlessIn K L := by
  have : IsHenselian K := IsHenselian.of_completeSpace_of_isDiscrete K
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  obtain ⟨w⟩ := instNonemptyExtensions K L
  let := w.1
  have : ValuativeExtension K L := w.2
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L]
  exact ValuativeExtension.ramificationIdx_mul_inertiaDeg_eq_finrank

end KnownCases

end ValuativeRel
