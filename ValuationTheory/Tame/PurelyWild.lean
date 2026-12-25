/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Maximal

/-!
# Purely wild extensions (Kuhlmann, Lemma 13.5)

A purely wild algebraic extension `L/K` of a henselian valued field meets the absolute
ramification field only in `K`. The converse, and the equivalence with linear disjointness
from `K^r` in both directions, are not proved: see the theorem docstrings.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.1, Lemma 13.5.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 13.5** (`⇒`): a purely wild algebraic extension meets `K^r` only in `K`. -/
theorem inf_absoluteRamificationField_eq_bot_of_isPurelyWild {L : IntermediateField K K̃}
    (hL : IsPurelyWild K L) : L ⊓ absoluteRamificationField K = ⊥ := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hp : IsPGroup (ringExpChar 𝓀[K])
      ((ValueGroupWithZero L)ˣ ⧸ ValuativeExtension.valueGroupSubgroup K L) := by
    simpa [IsPurelyWild] using hL.1
  have hpi : IsPurelyInseparable 𝓀[K] 𝓀[L] := by
    simpa [IsPurelyWild] using hL.2
  refine le_antisymm ?_ bot_le
  refine le_of_forall_finiteDimensional_le fun E hE hfin ↦ ?_
  have hEr : E ≤ absoluteRamificationField K := hE.trans inf_le_right
  have hEL : E ≤ L := hE.trans inf_le_left
  have hcop := ramificationIdxCoprime_of_le_absoluteRamificationField E hEr
  have hsep := residueFieldSeparable_of_le_absoluteRamificationField E hEr
  have hdef := isDefectlessIn_of_le_absoluteRamificationField_over_bot E hEr
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  let : Algebra E L :=
    RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hEL_ext : ValuativeExtension E L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsub : Subsingleton (extensions K E) :=
    IsHenselian.subsingleton_extensions (K := K) (L := E)
  have hpE : IsPGroup (ringExpChar 𝓀[K]) (ValuativeExtension.valueGroupQuotient K E) := by
    let φ : (ValueGroupWithZero E)ˣ →* (ValueGroupWithZero L)ˣ :=
      Units.map (ValuativeExtension.mapValueGroupWithZero E L).toMonoidHom
    have hle : ValuativeExtension.valueGroupSubgroup K E ≤
        (ValuativeExtension.valueGroupSubgroup K L).comap φ := by
      rintro _ ⟨u, rfl⟩
      exact ⟨u, by
        apply Units.ext
        exact (congrArg (fun f : _ →*₀ _ ↦ f u.1)
          (ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := E) (L := L))).symm⟩
    let ψ : ValuativeExtension.valueGroupQuotient K E →*
        ValuativeExtension.valueGroupQuotient K L :=
      QuotientGroup.map _ _ φ hle
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_one]
      intro q hq
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
      rw [show ψ (QuotientGroup.mk u) =
        QuotientGroup.mk (φ u) by simp [ψ, QuotientGroup.map_mk]] at hq
      rw [QuotientGroup.eq_one_iff] at hq ⊢
      rcases hq with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      apply Units.map_injective
        (f := (ValuativeExtension.mapValueGroupWithZero E L).toMonoidHom)
        (ValuativeExtension.mapValueGroupWithZero_strictMono (A := E) (B := L)).injective
      rw [← hv]
      apply Units.ext
      exact congrArg (fun f : _ →*₀ _ ↦ f v.1)
        (ValuativeExtension.mapValueGroupWithZero_comp (K := K) (F := E) (L := L))
    exact hp.of_injective ψ hinj
  have hprime : IsPPrimeGroup (ringExpChar 𝓀[K])
      (ValuativeExtension.valueGroupQuotient K E) := by
    have : Finite (ValuativeExtension.valueGroupQuotient K E) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := E)
    rw [isPPrimeGroup_iff_coprime_card]
    simpa [RamificationIdxCoprime, ValuativeExtension.ramificationIdx, Subgroup.index_eq_card]
      using hcop
  have htriv : Subsingleton (ValuativeExtension.valueGroupQuotient K E) :=
    subsingleton_of_isPGroup_of_isPPrimeGroup hpE hprime
  have he : ValuativeExtension.ramificationIdx K E = 1 := by
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_one]
    exact QuotientGroup.subgroup_eq_top_of_subsingleton
      (ValuativeExtension.valueGroupSubgroup K E) htriv
  have hpiE : IsPurelyInseparable 𝓀[K] 𝓀[E] :=
    IsPurelyInseparable.tower_bot 𝓀[K] 𝓀[E] 𝓀[L]
  have hsepE : Algebra.IsSeparable 𝓀[K] 𝓀[E] := by
    simpa [ResidueFieldSeparable] using hsep
  have hbij := IsPurelyInseparable.bijective_algebraMap_of_isSeparable (F := 𝓀[K]) (E := 𝓀[E])
  have hf : ValuativeExtension.inertiaDeg K E = 1 :=
    (ValuativeExtension.inertiaDeg_eq_one_iff).mpr hbij.2
  have hn : Module.finrank K E =
      ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E :=
    ((isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E).mp
      hdef).symm
  have hfin1 : Module.finrank K E = 1 := by
    rw [hn, he, hf, one_mul]
  have hbot : Module.finrank K (⊥ : IntermediateField K K̃) = 1 := by
    simp [IntermediateField.finrank_bot]
  have hle : (⊥ : IntermediateField K K̃) ≤ E := bot_le
  exact le_of_eq (IntermediateField.eq_of_le_of_finrank_eq hle (hbot.trans hfin1.symm)).symm

/-- Linear disjointness from `K^r` implies `L ∩ K^r = K` (Kuhlmann, Lemma 13.5). -/
theorem inf_absoluteRamificationField_eq_bot_of_linearDisjoint {L : IntermediateField K K̃}
    (h : L.LinearDisjoint (absoluteRamificationField K)) :
    L ⊓ absoluteRamificationField K = ⊥ :=
  h.inf_eq_bot

end ValuativeRel
