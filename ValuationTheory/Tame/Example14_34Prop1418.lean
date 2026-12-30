/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Independence
public import ValuationTheory.Tame.ArtinSchreierCompletion
public import ValuationTheory.Tame.InseparablyDefectlessTransfer
public import ValuationTheory.Ostrowski.Invariants
public import ValuationTheory.Ramification.Absolute

/-!
# Proposition 14.18 for a henselian intermediate field

When an intermediate field is henselian, the chosen ambient valuation is the
unique extension, so Kuhlmann's Proposition 14.18 applies after identifying
algebraic closures. Example 14.34 uses this form on henselizations.

The printed citation Corollary 15.27 in Example 14.34 is Proposition 14.17.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.3,
  Proposition 14.18, and §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section HenselianIntermediate

variable {K : Type u} [Field K]
  [ValuativeRel (AlgebraicClosure K)]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- The transported valuation on `AlgebraicClosure M` is an extension of the
restricted valuation on `M`. (Kuhlmann, Example 14.34) -/
theorem intermediateAlgClosure_extension
    (M : IntermediateField K K̃)
    [ValuativeRel M] [ValuativeExtension M K̃] :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    ValuativeExtension M (AlgebraicClosure M) :=
  intermediateAlgClosure_valuativeExtension (K := K) M

/-- If `M` is henselian, the transported valuation is the unique absolute
extension (Kuhlmann, Theorem 9.1). -/
theorem intermediateAlgClosureValuativeRel_eq_absolute
    (M : IntermediateField K K̃)
    [ValuativeRel M] [IsHenselian M] [ValuativeExtension M K̃] :
    intermediateAlgClosureValuativeRel (K := K) M =
      absoluteValuativeRel M := by
  let vM := intermediateAlgClosureValuativeRel (K := K) M
  have hVE : letI := vM; ValuativeExtension M (AlgebraicClosure M) :=
    intermediateAlgClosure_extension (K := K) M
  let w : extensions M (AlgebraicClosure M) := ⟨vM, hVE⟩
  exact congrArg Subtype.val
    ((IsHenselian.subsingleton_extensions
      (K := M) (L := AlgebraicClosure M)).elim w (defaultExtension M))

/-- Helper for Kuhlmann Example 14.34. -/
theorem valuation_le_iff_algClosureEquiv
    (M : IntermediateField K K̃)
    [ValuativeRel M] [ValuativeExtension M K̃]
    (x y : AlgebraicClosure M) :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    valuation (AlgebraicClosure M) x ≤ valuation (AlgebraicClosure M) y ↔
      valuation K̃ (intermediateAlgClosureEquiv (K := K) M x) ≤
        valuation K̃ (intermediateAlgClosureEquiv (K := K) M y) := by
  let := intermediateAlgClosureValuativeRel (K := K) M
  rw [← (valuation (AlgebraicClosure M)).vle_iff_le, ← (valuation K̃).vle_iff_le]
  change (intermediateAlgClosureValuativeRel (K := K) M).vle x y ↔
    intermediateAlgClosureEquiv (K := K) M x ≤ᵥ
      intermediateAlgClosureEquiv (K := K) M y
  rw [intermediateAlgClosureValuativeRel, ValuativeRel.comap_vle_iff]
  rfl

/-- Helper for Kuhlmann Example 14.34. -/
theorem valuation_lt_iff_algClosureEquiv
    (M : IntermediateField K K̃)
    [ValuativeRel M] [ValuativeExtension M K̃]
    (x y : AlgebraicClosure M) :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    valuation (AlgebraicClosure M) x < valuation (AlgebraicClosure M) y ↔
      valuation K̃ (intermediateAlgClosureEquiv (K := K) M x) <
        valuation K̃ (intermediateAlgClosureEquiv (K := K) M y) := by
  simp only [lt_iff_le_not_ge, valuation_le_iff_algClosureEquiv (K := K) M]

/-- Approximation equivalence transports along the identification of algebraic
closures. (Kuhlmann, Example 14.34) -/
theorem approxEquiv_algClosureEquiv_iff
    (M : IntermediateField K K̃)
    [ValuativeRel M] [ValuativeExtension M K̃]
    {ϑ η : K̃} :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    ApproxEquiv (K := M)
        ((intermediateAlgClosureEquiv (K := K) M).symm ϑ)
        ((intermediateAlgClosureEquiv (K := K) M).symm η) ↔
      ApproxEquivOver M ϑ η := by
  let := intermediateAlgClosureValuativeRel (K := K) M
  let e := intermediateAlgClosureEquiv (K := K) M
  constructor
  · intro h
    refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
    · have := h.1 b
      have hle := (valuation_le_iff_algClosureEquiv (K := K) M
        (e.symm ϑ - e.symm η) (e.symm ϑ - algebraMap M (AlgebraicClosure M) b)).mp
        this
      simpa [e, map_sub, e.apply_symm_apply] using hle
    · have := h.2 b
      have hlt := (valuation_lt_iff_algClosureEquiv (K := K) M
        (e.symm ϑ - e.symm η) (e.symm ϑ - algebraMap M (AlgebraicClosure M) b)).mp
        this
      simpa [e, map_sub, e.apply_symm_apply] using hlt
  · intro h
    refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
    · have := h.1 b
      have hle := (valuation_le_iff_algClosureEquiv (K := K) M
        (e.symm ϑ - e.symm η) (e.symm ϑ - algebraMap M (AlgebraicClosure M) b)).mpr
        (by simpa [e, map_sub, e.apply_symm_apply] using this)
      exact hle
    · have := h.2 b
      have hlt := (valuation_lt_iff_algClosureEquiv (K := K) M
        (e.symm ϑ - e.symm η) (e.symm ϑ - algebraMap M (AlgebraicClosure M) b)).mpr
        (by simpa [e, map_sub, e.apply_symm_apply] using this)
      exact hlt

/-- Helper for Kuhlmann Example 14.34. -/
theorem vle_iff_absolute_of_henselian
    (M : IntermediateField K K̃)
    [ValuativeRel M] [IsHenselian M] [ValuativeExtension M K̃]
    (x y : AlgebraicClosure M) :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    x ≤ᵥ y ↔ (letI := absoluteValuativeRel M; x ≤ᵥ y) := by
  have hrel := intermediateAlgClosureValuativeRel_eq_absolute (K := K) M
  exact iff_of_eq (congrArg (fun r : ValuativeRel (AlgebraicClosure M) ↦ r.vle x y)
    hrel)

/-- Helper for Kuhlmann Example 14.34. -/
theorem valuation_le_iff_absolute_of_henselian
    (M : IntermediateField K K̃)
    [ValuativeRel M] [IsHenselian M] [ValuativeExtension M K̃]
    (x y : AlgebraicClosure M) :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    valuation (AlgebraicClosure M) x ≤ valuation (AlgebraicClosure M) y ↔
      (letI := absoluteValuativeRel M;
        valuation (AlgebraicClosure M) x ≤ valuation (AlgebraicClosure M) y) := by
  let := intermediateAlgClosureValuativeRel (K := K) M
  rw [← (valuation (AlgebraicClosure M)).vle_iff_le,
    ← (letI := absoluteValuativeRel M;
      (valuation (AlgebraicClosure M)).vle_iff_le)]
  exact vle_iff_absolute_of_henselian (K := K) M x y

/-- Helper for Kuhlmann Example 14.34. -/
theorem valuation_lt_iff_absolute_of_henselian
    (M : IntermediateField K K̃)
    [ValuativeRel M] [IsHenselian M] [ValuativeExtension M K̃]
    (x y : AlgebraicClosure M) :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    valuation (AlgebraicClosure M) x < valuation (AlgebraicClosure M) y ↔
      (letI := absoluteValuativeRel M;
        valuation (AlgebraicClosure M) x < valuation (AlgebraicClosure M) y) := by
  simp only [lt_iff_le_not_ge, valuation_le_iff_absolute_of_henselian (K := K) M]

/-- Kuhlmann, Example 14.34. -/
theorem approxEquiv_iff_absolute_of_henselian
    (M : IntermediateField K K̃)
    [ValuativeRel M] [IsHenselian M] [ValuativeExtension M K̃]
    {ϑ η : AlgebraicClosure M} :
    letI := intermediateAlgClosureValuativeRel (K := K) M
    ApproxEquiv (K := M) ϑ η ↔
      (letI := absoluteValuativeRel M; ApproxEquiv (K := M) ϑ η) := by
  let := intermediateAlgClosureValuativeRel (K := K) M
  constructor
  · intro h
    let := absoluteValuativeRel M
    exact ⟨fun b ↦ (valuation_le_iff_absolute_of_henselian (K := K) M _ _).mp (h.1 b),
      fun c ↦ (valuation_lt_iff_absolute_of_henselian (K := K) M _ _).mp (h.2 c)⟩
  · intro h
    let := absoluteValuativeRel M
    exact ⟨fun b ↦ (valuation_le_iff_absolute_of_henselian (K := K) M _ _).mpr (h.1 b),
      fun c ↦ (valuation_lt_iff_absolute_of_henselian (K := K) M _ _).mpr (h.2 c)⟩

/-- The identification of algebraic closures sends `M(e⁻¹ η)` onto `M(η)`.
(Kuhlmann, Example 14.34) -/
noncomputable def adjoinAlgClosureEquiv
    (M : IntermediateField K K̃) (η : K̃) :
    M⟮(intermediateAlgClosureEquiv (K := K) M).symm η⟯ ≃ₐ[M] M⟮η⟯ :=
  (M⟮(intermediateAlgClosureEquiv (K := K) M).symm η⟯.equivMap
      (intermediateAlgClosureEquiv (K := K) M).toAlgHom).trans
    (IntermediateField.equivOfEq (by
      rw [IntermediateField.adjoin_map, Set.image_singleton]
      simp))

omit [ValuativeRel K̃] [Fact p.Prime] [CharP K p] in

/-- Helper for Kuhlmann Example 14.34. -/
theorem adjoinAlgClosureEquiv_apply
    (M : IntermediateField K K̃) (η : K̃)
    (x : M⟮(intermediateAlgClosureEquiv (K := K) M).symm η⟯) :
    (adjoinAlgClosureEquiv (K := K) M η x : K̃) =
      intermediateAlgClosureEquiv (K := K) M x.1 :=
  rfl

/-- If `M` is henselian, immediacy of `M(η) / M` for the chosen valuation is
`IsImmediateIn` after identifying algebraic closures. (Kuhlmann, Example 14.34) -/
theorem isImmediateIn_of_isImmediateAdjoinFixed [ValuativeRel K]
    [ValuativeExtension K K̃]
    (M : IntermediateField K K̃)
    (hH : letI := fixedIntermediateValuativeRel (K := K) M; IsHenselian M)
    {η : K̃} (himm : IsImmediateAdjoinFixed (K := K) M η) :
    letI := fixedIntermediateValuativeRel (K := K) M
    letI := intermediateAlgClosureValuativeRel (K := K) M
    IsImmediateIn M
      M⟮(intermediateAlgClosureEquiv (K := K) M).symm η⟯ := by
  let vM := fixedIntermediateValuativeRel (K := K) M
  let := vM
  have hH' : IsHenselian M := hH
  have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
  let e := intermediateAlgClosureEquiv (K := K) M
  let η' := e.symm η
  let N : IntermediateField M K̃ := M⟮η⟯
  let N' : IntermediateField M (AlgebraicClosure M) := M⟮η'⟯
  let vN : ValuativeRel N := ValuativeRel.comap (algebraMap N K̃)
  let := absoluteValuativeRel M
  have := absoluteValuativeExtension M
  let vN' : ValuativeRel N' :=
    ValuativeRel.comap (algebraMap N' (AlgebraicClosure M))
  let := vN
  let := vN'
  have : ValuativeExtension M N :=
    valuativeExtension_of_intermediateField (K := M) (L := K̃) N
  have : ValuativeExtension M N' :=
    valuativeExtension_of_intermediateField
      (K := M) (L := AlgebraicClosure M) N'
  have : FiniteDimensional M N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := M) η).isIntegral
  have : FiniteDimensional M N' :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := M) η').isIntegral
  let φ := adjoinAlgClosureEquiv (K := K) M η
  have hcomap : ValuativeRel.comap φ.toRingHom = vN' := by
    refine ValuativeRel.ext (funext₂ fun x y ↦ propext ?_)
    rw [ValuativeRel.comap_vle_iff]
    have hvN (a b : N) : a ≤ᵥ b ↔ (a : K̃) ≤ᵥ (b : K̃) :=
      ValuativeRel.comap_vle_iff (algebraMap N K̃)
    have hvN' (a b : N') :
        a ≤ᵥ b ↔ (a : AlgebraicClosure M) ≤ᵥ (b : AlgebraicClosure M) :=
      ValuativeRel.comap_vle_iff (algebraMap N' (AlgebraicClosure M))
    rw [hvN, hvN']
    have hφx : ((φ.toRingHom x : N) : K̃) = e x.1 :=
      adjoinAlgClosureEquiv_apply (K := K) M η x
    have hφy : ((φ.toRingHom y : N) : K̃) = e y.1 :=
      adjoinAlgClosureEquiv_apply (K := K) M η y
    rw [hφx, hφy]
    let vTr := intermediateAlgClosureValuativeRel (K := K) M
    have htr : e x.1 ≤ᵥ e y.1 ↔ vTr.vle x.1 y.1 := by
      change e x.1 ≤ᵥ e y.1 ↔
        (ValuativeRel.comap e.toRingHom).vle x.1 y.1
      rw [ValuativeRel.comap_vle_iff]
      rfl
    have hAbs := vle_iff_absolute_of_henselian (K := K) M x.1 y.1
    exact htr.trans hAbs
  have hef :=
    ramIdx_inertiaDeg_eq_of_isHenselian (F := M) (A := N') (B := N) φ
  have himmN : IsImmediate M N := by
    dsimp [IsImmediateAdjoinFixed] at himm
    exact himm
  have hN :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
      (K := M) (L := N)).mp himmN
  have hN' : ramificationIdx M N' = 1 ∧ inertiaDeg M N' = 1 := by
    constructor
    · exact hef.1.trans hN.1
    · exact hef.2.trans hN.2
  change IsImmediate M N'
  exact (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    (K := M) (L := N')).mpr hN'

end HenselianIntermediate






end ValuativeRel
