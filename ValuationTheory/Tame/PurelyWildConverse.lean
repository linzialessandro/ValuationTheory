/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectBasic
public import ValuationTheory.Tame.PurelyWild

/-!
# Purely wild extensions, converse (Kuhlmann, Lemma 13.5)

An algebraic extension `L/K` of a henselian valued field is purely wild if and only if
`L ∩ K^r = K`, and if and only if `L` is linearly disjoint from `K^r` over `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Lemma 13.5.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 13.5** (`⇐`): if an algebraic extension `L / K` of a henselian valued field
meets `K^r` only in `K`, then `L / K` is purely wild. -/
theorem isPurelyWild_of_inf_absoluteRamificationField_eq_bot {L : IntermediateField K K̃}
    (h : L ⊓ absoluteRamificationField K = ⊥) : IsPurelyWild K L := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  refine ⟨?_, ?_⟩
  · intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := valuation_surjective (K := L) u.1
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
    let L₀ : IntermediateField K K̃ := IntermediateField.adjoin K ({x.1} : Set K̃)
    have hL₀L : L₀ ≤ L :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2)
    have hfinL₀ : FiniteDimensional K L₀ :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x.1).isIntegral
    let V₀ : IntermediateField K K̃ := L₀ ⊓ absoluteRamificationField K
    let := ValuativeRel.comap (algebraMap L₀ K̃)
    let := ValuativeRel.comap (algebraMap V₀ K̃)
    let : Algebra V₀ L₀ :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L₀)).toRingHom
    have hV₀L₀ : ValuativeExtension V₀ L₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let : Algebra L₀ L :=
      RingHom.toAlgebra (IntermediateField.inclusion hL₀L).toRingHom
    have hL₀L_ext : ValuativeExtension L₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hp₀ := by
      open ValuativeExtension in
      exact isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional L₀
    let x₀ : L₀ := ⟨x.1, IntermediateField.mem_adjoin_simple_self K x.1⟩
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (congrArg (Subtype.val : L₀ → K̃) h0))
    let u₀ : (ValueGroupWithZero L₀)ˣ :=
      Units.mk0 (valuation L₀ x₀) ((Valuation.ne_zero_iff _).mpr hx₀0)
    have hu₀ : ValuativeExtension.mapValueGroupWithZero L₀ L u₀.1 = u.1 := by
      change ValuativeExtension.mapValueGroupWithZero L₀ L (valuation L₀ x₀) = u.1
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, ← hx]
      rfl
    obtain ⟨k, hk⟩ := hp₀ (QuotientGroup.mk u₀)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk
    obtain ⟨w, hw⟩ := hk
    obtain ⟨y, hy⟩ := valuation_surjective (K := V₀) w.1
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact w.ne_zero hy.symm
    have hybot : y.1 ∈ (⊥ : IntermediateField K K̃) := h ▸ ⟨hL₀L y.2.1, y.2.2⟩
    obtain ⟨a, ha⟩ := hybot
    have ha0 : a ≠ 0 := by rintro rfl; exact hy0 (Subtype.ext (by simpa using ha.symm))
    refine ⟨k, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation K a) ((Valuation.ne_zero_iff _).mpr ha0), Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero K L (valuation K a) =
      (u ^ (ringExpChar 𝓀[K]) ^ k).1
    rw [ValuativeExtension.mapValueGroupWithZero_valuation]
    have ha_eq : algebraMap K L a = algebraMap L₀ L (algebraMap V₀ L₀ y) := Subtype.ext ha
    rw [ha_eq, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := L₀) (B := L),
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := V₀) (B := L₀), hy]
    have hw1 : ValuativeExtension.mapValueGroupWithZero V₀ L₀ w.1 =
        (u₀ ^ (ringExpChar 𝓀[K]) ^ k).1 := congrArg Units.val hw
    rw [hw1, Units.val_pow_eq_pow_val, map_pow, hu₀, ← Units.val_pow_eq_pow_val]
  · let T₀ : IntermediateField K K̃ := L ⊓ absoluteInertiaField K
    let := ValuativeRel.comap (algebraMap T₀ K̃)
    have hKT₀ : ValuativeExtension K T₀ :=
      ValuativeExtension.valuativeExtension_of_intermediateField T₀
    let : Algebra T₀ L :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
    have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hT₀L : ValuativeExtension T₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hpi_T₀L : IsPurelyInseparable 𝓀[T₀] 𝓀[L] :=
      ValuativeExtension.isPurelyInseparable_residueField_over_inf_absoluteInertiaField L
    have hT₀ : T₀ = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_left L (absoluteInertiaField_le_absoluteRamificationField K)).trans
        h.le)
    have hT₀_surj : Function.Surjective (algebraMap 𝓀[K] 𝓀[T₀]) := by
      intro y
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
      obtain ⟨a, ha⟩ := (hT₀ ▸ x.1.2 : (x.1 : K̃) ∈ (⊥ : IntermediateField K K̃))
      have ha_eq : algebraMap K T₀ a = x.1 := Subtype.ext ha
      have ha_mem : a ∈ 𝒪[K] := by
        change ValuativeRel.valuation K a ≤ 1
        rw [← map_one (ValuativeRel.valuation K), ← (ValuativeRel.valuation K).vle_iff_le,
          ← ValuativeExtension.vle_iff_vle (A := K) (B := T₀), map_one, ha_eq,
          (ValuativeRel.valuation T₀).vle_iff_le, map_one]
        exact x.2
      refine ⟨IsLocalRing.residue 𝒪[K] ⟨a, ha_mem⟩, ?_⟩
      change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[T₀])
          (IsLocalRing.residue 𝒪[K] ⟨a, ha_mem⟩) = IsLocalRing.residue 𝒪[T₀] x
      rw [IsLocalRing.ResidueField.map_residue]
      congr 1
      exact Subtype.ext ha_eq
    have hpi_KT₀ : IsPurelyInseparable 𝓀[K] 𝓀[T₀] := by
      refine ⟨⟨fun y ↦ ?_⟩, fun y _ ↦ ?_⟩
      · obtain ⟨r, rfl⟩ := hT₀_surj y
        exact isIntegral_algebraMap
      · obtain ⟨r, rfl⟩ := hT₀_surj y
        exact ⟨r, rfl⟩
    exact IsPurelyInseparable.trans 𝓀[K] 𝓀[T₀] 𝓀[L]

/-- **Kuhlmann, Lemma 13.5**: an algebraic extension `L / K` of a henselian valued field is
purely wild if and only if `L ∩ K^r = K`. -/
theorem isPurelyWild_iff_inf_absoluteRamificationField_eq_bot {L : IntermediateField K K̃} :
    IsPurelyWild K L ↔ L ⊓ absoluteRamificationField K = ⊥ :=
  ⟨inf_absoluteRamificationField_eq_bot_of_isPurelyWild,
    isPurelyWild_of_inf_absoluteRamificationField_eq_bot⟩

/-- **Kuhlmann, Lemma 13.5** (linear-disjointness form, finite `L / K` only): a finite extension
`L / K` of a henselian valued field is purely wild if and only if `L` and `K^r` are linearly
disjoint over `K`. -/
theorem isPurelyWild_iff_linearDisjoint {L : IntermediateField K K̃} [FiniteDimensional K L] :
    IsPurelyWild K L ↔ L.LinearDisjoint (absoluteRamificationField K) := by
  rw [isPurelyWild_iff_inf_absoluteRamificationField_eq_bot]
  exact ⟨linearDisjoint_of_isGalois_of_inf_eq_bot,
    inf_absoluteRamificationField_eq_bot_of_linearDisjoint⟩

/-- Infinite version of `linearDisjoint_of_isGalois_of_inf_eq_bot`: an algebraic intermediate field
`F` and a (possibly infinite) Galois intermediate field `A` with `F ⊓ A = ⊥` are linearly disjoint
over `K`. Used for Kuhlmann, Lemma 13.5. -/
theorem linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic
    {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {F A : IntermediateField K Ω} [Algebra.IsAlgebraic K F] [IsGalois K A]
    (hinf : F ⊓ A = ⊥) : F.LinearDisjoint A := by
  rw [IntermediateField.linearDisjoint_iff', Subalgebra.linearDisjoint_iff]
  refine Submodule.LinearDisjoint.of_linearDisjoint_fg_left _ _ fun M' hM' hFG ↦ ?_
  obtain ⟨s, hs⟩ := hFG
  have hsF : (s : Set Ω) ⊆ F := by
    rw [← hs, Submodule.span_le] at hM'
    exact hM'
  let F' : IntermediateField K Ω := IntermediateField.adjoin K (s : Set Ω)
  have hF'F : F' ≤ F := IntermediateField.adjoin_le_iff.mpr hsF
  have hfin : FiniteDimensional K F' :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦
      (isIntegral_algHom_iff F.val Subtype.val_injective).mpr
        (Algebra.IsAlgebraic.isAlgebraic (R := K) (⟨x, hsF hx⟩ : F)).isIntegral
  have hinf' : F' ⊓ A = ⊥ := le_bot_iff.mp ((inf_le_inf_right A hF'F).trans hinf.le)
  have hld' : F'.LinearDisjoint A := linearDisjoint_of_isGalois_of_inf_eq_bot hinf'
  rw [IntermediateField.linearDisjoint_iff', Subalgebra.linearDisjoint_iff] at hld'
  have hM'F' : M' ≤ F'.toSubalgebra.toSubmodule := by
    rw [← hs, Submodule.span_le]
    exact IntermediateField.subset_adjoin K (s : Set Ω)
  exact hld'.of_le_left_of_flat hM'F'

/-- **Kuhlmann, Lemma 13.5** (linear-disjointness form, any algebraic `L / K`): an algebraic
extension `L / K` of a henselian valued field is purely wild if and only if `L` and `K^r` are
linearly disjoint over `K`. -/
theorem isPurelyWild_iff_linearDisjoint' {L : IntermediateField K K̃} :
    IsPurelyWild K L ↔ L.LinearDisjoint (absoluteRamificationField K) := by
  rw [isPurelyWild_iff_inf_absoluteRamificationField_eq_bot]
  exact ⟨linearDisjoint_of_isGalois_of_inf_eq_bot_of_isAlgebraic,
    inf_absoluteRamificationField_eq_bot_of_linearDisjoint⟩

end ValuativeRel
