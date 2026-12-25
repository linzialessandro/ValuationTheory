/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Maximal

/-!
# The inertia field is the maximal tame unramified extension (Kuhlmann, Theorem 13.3)

An algebraic extension of a henselian valued field is unramified when its value group does not
grow. The absolute inertia field `K^i` is tame and unramified, and it contains every tame
unramified extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Theorem 13.3.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- Every subextension of an unramified extension is unramified (Kuhlmann, §13.1). -/
theorem IsUnramified.of_le {E L : IntermediateField K K̃} (hL : IsUnramified K L) (hEL : E ≤ L) :
    IsUnramified K E := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  let : Algebra E L :=
    RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hEL_ext : ValuativeExtension E L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsurj : Function.Surjective
      (ValuativeExtension.mapValueGroupWithZero K L) := by
    simpa [IsUnramified] using hL
  have hEsurj : Function.Surjective
      (ValuativeExtension.mapValueGroupWithZero K E) := by
    intro γ
    obtain ⟨δ, hδ⟩ := hsurj (ValuativeExtension.mapValueGroupWithZero E L γ)
    refine ⟨δ, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := L)).injective
      ?_⟩
    have hcomp := ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := E) (L := L)
    have h1 : ValuativeExtension.mapValueGroupWithZero E L
        (ValuativeExtension.mapValueGroupWithZero K E δ) =
        ValuativeExtension.mapValueGroupWithZero K L δ :=
      congrArg (fun f : _ →*₀ _ ↦ f δ) hcomp
    rw [h1, hδ]
  simpa [IsUnramified] using hEsurj

/-- **Kuhlmann, Theorem 13.3**: `K^i` is unramified over `K`. -/
theorem isUnramified_absoluteInertiaField : IsUnramified K (absoluteInertiaField K) := by
  simpa [IsUnramified] using
    ValuativeExtension.mapValueGroupWithZero_absoluteInertiaField_surjective K

/-- **Kuhlmann, Theorem 13.3**: `K^i` is tame over `K`, as a subextension of `K^r`. -/
theorem isTame_absoluteInertiaField : IsTame K (absoluteInertiaField K) :=
  IsTame.of_le (isTame_absoluteRamificationField (K := K))
    (absoluteInertiaField_le_absoluteRamificationField K)

/-- A finite tame unramified extension is contained in `K^i` (Kuhlmann, Theorem 13.3). -/
theorem le_absoluteInertiaField_of_satisfiesTame_of_isUnramified
    (E : IntermediateField K K̃) [FiniteDimensional K E]
    (hT : SatisfiesTameExtensionConditions K E) (hU : IsUnramified K E) :
    E ≤ absoluteInertiaField K := by
  have hEr : E ≤ absoluteRamificationField K :=
    le_absoluteRamificationField_of_satisfiesTameExtensionConditions E hT
  obtain ⟨_, hsep, hdef⟩ := hT
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have he : ValuativeExtension.ramificationIdx K E = 1 :=
    (ValuativeExtension.ramificationIdx_eq_one_iff).mpr <| by
      simpa [IsUnramified] using hU
  have hsep' : Algebra.IsSeparable 𝓀[K] 𝓀[E] := by
    simpa [ResidueFieldSeparable] using hsep
  have hsub : Subsingleton (extensions K E) :=
    IsHenselian.subsingleton_extensions (K := K) (L := E)
  have hnE : Module.finrank K E =
      ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E :=
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E).mp
      hdef).symm
  let T₀ : IntermediateField K K̃ := E ⊓ absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ K̃)
  have hKT₀ : ValuativeExtension K T₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField T₀
  let : Algebra T₀ E :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ E)).toRingHom
  have : IsScalarTower K T₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀E : ValuativeExtension T₀ E :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsurj : Function.Surjective (algebraMap 𝓀[T₀] 𝓀[E]) := by
    have hrange :=
      ValuativeExtension.fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure E
    have htop : separableClosure 𝓀[K] 𝓀[E] = ⊤ :=
      (separableClosure.eq_top_iff 𝓀[K] 𝓀[E]).mpr hsep'
    have : (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[E]).fieldRange = ⊤ := by
      rw [hrange, htop]
    exact AlgHom.fieldRange_eq_top.mp this
  have hfT : ValuativeExtension.inertiaDeg T₀ E = 1 :=
    (ValuativeExtension.inertiaDeg_eq_one_iff).mpr hsurj
  have hfmul := ValuativeExtension.inertiaDeg_mul_inertiaDeg (K := K) (F := T₀) (L := E)
  have hfinT : FiniteDimensional K T₀ := Module.Finite.left K T₀ E
  have hTU : IsUnramified K T₀ :=
    IsUnramified.of_le (isUnramified_absoluteInertiaField (K := K)) inf_le_right
  have heT : ValuativeExtension.ramificationIdx K T₀ = 1 :=
    (ValuativeExtension.ramificationIdx_eq_one_iff).mpr <| by
      simpa [IsUnramified] using hTU
  have hdefT : IsDefectlessIn K T₀ :=
    isDefectlessIn_of_le_absoluteRamificationField_over_bot T₀
      (inf_le_right.trans (absoluteInertiaField_le_absoluteRamificationField K))
  have hsubT : Subsingleton (extensions K T₀) :=
    IsHenselian.subsingleton_extensions (K := K) (L := T₀)
  have hnT : Module.finrank K T₀ =
      ValuativeExtension.ramificationIdx K T₀ * ValuativeExtension.inertiaDeg K T₀ :=
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K T₀).mp
      hdefT).symm
  have hf_eq : ValuativeExtension.inertiaDeg K E = ValuativeExtension.inertiaDeg K T₀ := by
    rw [← hfmul, hfT, mul_one]
  have hfin_eq : Module.finrank K T₀ = Module.finrank K E := by
    simp [hnT, hnE, heT, he, hf_eq]
  have hTE : T₀ = E :=
    IntermediateField.eq_of_le_of_finrank_eq (inf_le_left : T₀ ≤ E) hfin_eq
  rw [← hTE]
  exact inf_le_right

/-- **Kuhlmann, Theorem 13.3**: every tame unramified extension is contained in `K^i`. -/
theorem le_absoluteInertiaField_of_isTame_of_isUnramified {L : IntermediateField K K̃}
    (hT : IsTame K L) (hU : IsUnramified K L) : L ≤ absoluteInertiaField K := by
  refine le_of_forall_finiteDimensional_le fun E hE hfin ↦ ?_
  exact le_absoluteInertiaField_of_satisfiesTame_of_isUnramified E (hT E hE hfin)
    (IsUnramified.of_le hU hE)

/-- **Kuhlmann, Theorem 13.3**: `K^i` is the maximal tame unramified extension of `K`. -/
theorem isTame_and_isUnramified_iff_le_absoluteInertiaField (L : IntermediateField K K̃) :
    IsTame K L ∧ IsUnramified K L ↔ L ≤ absoluteInertiaField K := by
  constructor
  · rintro ⟨hT, hU⟩
    exact le_absoluteInertiaField_of_isTame_of_isUnramified hT hU
  · intro h
    exact ⟨IsTame.of_le (isTame_absoluteInertiaField (K := K)) h,
      IsUnramified.of_le (isUnramified_absoluteInertiaField (K := K)) h⟩

/-- **Kuhlmann, Theorem 13.3**: the compositum of two tame unramified extensions is tame and
unramified. -/
theorem IsUnramified.sup_of_isTame {L M : IntermediateField K K̃}
    (hLt : IsTame K L) (hLu : IsUnramified K L) (hMt : IsTame K M) (hMu : IsUnramified K M) :
    IsTame K (L ⊔ M) ∧ IsUnramified K (L ⊔ M) := by
  rw [isTame_and_isUnramified_iff_le_absoluteInertiaField]
  exact sup_le (le_absoluteInertiaField_of_isTame_of_isUnramified hLt hLu)
    (le_absoluteInertiaField_of_isTame_of_isUnramified hMt hMu)

end ValuativeRel
