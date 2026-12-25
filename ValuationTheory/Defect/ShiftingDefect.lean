/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.ShiftingDefectReduced

/-!
# Shifting the defect (Kuhlmann, Lemma 11.78)

Let `(K, v)` be a henselian valued field with algebraic closure `K̃` and absolute ramification
field `K^r = ValuativeRel.absoluteRamificationField K`. For any subextension `L ≤ K^r` and any
finite intermediate field `E` of `K̃ / K`, lifting `E / K` up through `L` to `(E ⊔ L) / L`
preserves the defect: `d(E ⊔ L / L, v) = d(E / K, v)`.

**Deviation from the book.** Kuhlmann states Lemma 11.78 for an arbitrary normal extension
`Ω / K` of an arbitrary valued field, with `K ⊂ L ⊂ (Ω | K, v)^r`. Here the base is henselian and
`Ω = K̃` (the setting of `ValuationTheory/Tame/*.lean`), so `(Ω | K)^r` is
`absoluteRamificationField K` and the valuation on every intermediate field is the unique one. The
general non-henselian case and normal `Ω ≠ K̃` are not formalized. The defect form is stated for any
`EL'` isomorphic to `E ⊔ L` over `L` inside `AlgebraicClosure L`, because `defect` is only
defined for intermediate fields of an algebraic closure. Two helper lemmas in
`ShiftingDefectReduced` carry a scoped `set_option maxHeartbeats 400000 in`.

## Main results

* `ValuativeRel.finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq` :
  **Kuhlmann, Lemma 11.78** (`n / (e * f)` form): for `L ≤ K^r` and finite `E / K`,
  `[E ⊔ L : L] / (e(E ⊔ L / L) * f(E ⊔ L / L)) = [E : K] / (e(E / K) * f(E / K))`.
* `ValuativeRel.defect_sup_eq` : **Kuhlmann, Lemma 11.78** (defect form):
  `defect EL' v' = defect E v` for any `EL' : IntermediateField L (AlgebraicClosure L)`
  isomorphic to `E ⊔ L` over `L`.
* `ValuativeRel.isDefectlessIn_sup_iff` : **Kuhlmann, Lemma 11.78** (`IsDefectlessIn` form):
  `IsDefectlessIn L (E ⊔ L) ↔ IsDefectlessIn K E`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §11.8, Lemma 11.78.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

section Lemma1178

/-- **Kuhlmann, Lemma 11.78** (`n / (e * f)` form, henselian specialization): for a henselian
valued field `(K, v)`, any subextension `L ≤ K^r`, and any finite intermediate field `E` of
`K̃ / K`,
`[E ⊔ L : L] / (e(E ⊔ L / L) * f(E ⊔ L / L)) = [E : K] / (e(E / K) * f(E / K))`. -/
theorem finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq
    (L E : IntermediateField K K̃) (hL : L ≤ absoluteRamificationField K) [FiniteDimensional K E] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    letI := ValuativeRel.comap (algebraMap E K̃)
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) K̃)
    haveI : ValuativeExtension K E := by
      have := absoluteValuativeExtension K
      exact ValuativeExtension.valuativeExtension_of_intermediateField E
    haveI : ValuativeExtension L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) :=
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right
    (Module.finrank L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) : ℚ) /
        (ValuativeExtension.ramificationIdx L
            (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) *
          ValuativeExtension.inertiaDeg L
            (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L))) =
      (Module.finrank K E : ℚ) /
        (ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let F : IntermediateField K K̃ := IntermediateField.normalClosure K E K̃
  have hEF : E ≤ F := IntermediateField.le_normalClosure E
  have hF_fin : FiniteDimensional K F := normalClosure.is_finiteDimensional K E K̃
  have hF_norm : Normal K F := normalClosure.normal K E K̃
  let V₀ : IntermediateField K K̃ := F ⊓ absoluteRamificationField K
  have hV₀F : V₀ ≤ F := inf_le_left
  have hV₀Kr : V₀ ≤ absoluteRamificationField K := inf_le_right
  let E' : IntermediateField K K̃ := E ⊔ V₀
  let L' : IntermediateField K K̃ := L ⊔ V₀
  have hE'F : E' ≤ F := sup_le hEF hV₀F
  have hL'Kr : L' ≤ absoluteRamificationField K := sup_le hL hV₀Kr
  have hV₀E' : V₀ ≤ E' := le_sup_right
  have hV₀L' : V₀ ≤ L' := le_sup_right
  have hEL_le : E ⊔ L ≤ E' ⊔ L' := sup_le_sup le_sup_left le_sup_left
  have hEL'_eq : E' ⊔ L' = (E ⊔ L) ⊔ V₀ := by
    simp only [E', L']
    ac_rfl
  have hfin_E' : FiniteDimensional K E' := by
    let : Algebra E' F := RingHom.toAlgebra (IntermediateField.inclusion hE'F).toRingHom
    have : IsScalarTower K E' F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact FiniteDimensional.left K E' F
  have hfin_L_E'L' :
      FiniteDimensional L (IntermediateField.extendScalars (le_sup_right.trans hEL_le :
        L ≤ E' ⊔ L')) := by
    have hE'L'_le : E' ⊔ L' ≤ F ⊔ L := by
      rw [hEL'_eq]
      exact sup_le (sup_le_sup_right hEF L) (hV₀F.trans le_sup_left)
    have hFL_fin : FiniteDimensional L (IntermediateField.extendScalars (le_sup_right :
        L ≤ F ⊔ L)) := finiteDimensional_extendScalars_sup L F
    let M₁ := IntermediateField.extendScalars (le_sup_right.trans hEL_le : L ≤ E' ⊔ L')
    let M₂ := IntermediateField.extendScalars (le_sup_right : L ≤ F ⊔ L)
    let : Algebra M₁ M₂ := RingHom.toAlgebra (IntermediateField.inclusion hE'L'_le).toRingHom
    have : IsScalarTower L M₁ M₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact FiniteDimensional.left L M₁ M₂
  -- Step 1: (E ⊔ L) / L = (E' ⊔ L') / L = (E' ⊔ L') / L'
  have hstep_top := finrank_div_eq_of_tower_tame_top (K := K) (M₀ := L) (M₁ := E ⊔ L)
    (M₂ := E' ⊔ L') le_sup_right hEL_le
    (by rw [hEL'_eq]; exact sup_le le_sup_left (hV₀Kr.trans le_sup_right))
  have hstep_bot := finrank_div_eq_of_tower_tame_bot (K := K) (M₀ := L) (M₁ := L')
    (M₂ := E' ⊔ L') le_sup_left le_sup_right (sup_le le_sup_left (hV₀Kr.trans le_sup_right))
  -- Step 2: (E' ⊔ L') / L' = E' / V₀ (reduced case)
  obtain ⟨hdeg, he, hf⟩ :=
    finrank_ramificationIdx_inertiaDeg_eq_reduced rfl hV₀E' hE'F hV₀L' hL'Kr
  -- Step 3: E' / V₀ = E' / ⊥ = E / ⊥ = E / K
  have hbot_E' : FiniteDimensional (⊥ : IntermediateField K K̃)
      (IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField K K̃) ≤ E')) := by
    let e := IntermediateField.botEquiv K K̃
    have : FiniteDimensional K (IntermediateField.extendScalars
      (bot_le : (⊥ : IntermediateField K K̃) ≤ E')) := hfin_E'
    exact FiniteDimensional.right K (⊥ : IntermediateField K K̃) _
  have hK_top := finrank_div_eq_of_tower_tame_top (K := K) (M₀ := ⊥) (M₁ := E) (M₂ := E')
    bot_le le_sup_left (sup_le le_sup_left (hV₀Kr.trans le_sup_right))
  have hK_bot := finrank_div_eq_of_tower_tame_bot (K := K) (M₀ := ⊥) (M₁ := V₀) (M₂ := E')
    bot_le hV₀E' (hV₀Kr.trans le_sup_right)
  -- Identify (⊥ ≤ E) with (K ≤ E)
  let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField K K̃) K̃)
  let Ebot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField K K̃) ≤ E)
  let := ValuativeRel.comap (algebraMap Ebot K̃)
  let := ValuativeRel.comap (algebraMap E K̃)
  have hKbot : ValuativeExtension K (⊥ : IntermediateField K K̃) :=
    ValuativeExtension.valuativeExtension_of_intermediateField _
  have hbotE : ValuativeExtension (⊥ : IntermediateField K K̃) Ebot :=
    ValuativeExtension.valuativeExtension_extendScalars bot_le
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have hKEbot : ValuativeExtension K Ebot := hKE
  have hbot_eq_K :
      (Module.finrank (⊥ : IntermediateField K K̃) Ebot : ℚ) /
        (ValuativeExtension.ramificationIdx (⊥ : IntermediateField K K̃) Ebot *
          ValuativeExtension.inertiaDeg (⊥ : IntermediateField K K̃) Ebot) =
      (Module.finrank K E : ℚ) /
        (ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E) := by
    have hdeg1 : Module.finrank (⊥ : IntermediateField K K̃) Ebot = Module.finrank K E := by
      have : Module.Free (⊥ : IntermediateField K K̃) Ebot := Module.Free.of_divisionRing _ _
      have hmul := Module.finrank_mul_finrank K (⊥ : IntermediateField K K̃) Ebot
      have h1 : Module.finrank K (⊥ : IntermediateField K K̃) = 1 := by
        rw [(IntermediateField.botEquiv K K̃).toLinearEquiv.finrank_eq, Module.finrank_self]
      rw [h1, one_mul] at hmul
      exact hmul
    have he1 : ValuativeExtension.ramificationIdx (⊥ : IntermediateField K K̃) Ebot =
        ValuativeExtension.ramificationIdx K E := by
      have hmul := ValuativeExtension.ramificationIdx_mul_ramificationIdx
        (K := K) (F := (⊥ : IntermediateField K K̃)) (L := Ebot)
      have h1 : ValuativeExtension.ramificationIdx K (⊥ : IntermediateField K K̃) = 1 := by
        rw [ValuativeExtension.ramificationIdx_eq_of_algEquiv (IntermediateField.botEquiv K K̃)
          comap_botEquiv_eq, ValuativeExtension.ramificationIdx_self]
      rw [h1, one_mul] at hmul
      exact hmul
    have hf1 : ValuativeExtension.inertiaDeg (⊥ : IntermediateField K K̃) Ebot =
        ValuativeExtension.inertiaDeg K E := by
      have hmul := ValuativeExtension.inertiaDeg_mul_inertiaDeg
        (K := K) (F := (⊥ : IntermediateField K K̃)) (L := Ebot)
      have h1 : ValuativeExtension.inertiaDeg K (⊥ : IntermediateField K K̃) = 1 := by
        rw [ValuativeExtension.inertiaDeg_eq_of_algEquiv (IntermediateField.botEquiv K K̃)
          comap_botEquiv_eq, ValuativeExtension.inertiaDeg_self]
      rw [h1, one_mul] at hmul
      exact hmul
    rw [hdeg1, he1, hf1]
  rw [← hstep_top, hstep_bot, hdeg, he, hf, ← hK_bot, hK_top]
  exact hbot_eq_K

/-- **Kuhlmann, Lemma 11.78** (`IsDefectlessIn` form, henselian specialization): for a henselian
valued field `(K, v)`, any subextension `L ≤ K^r`, and any finite intermediate field `E` of
`K̃ / K`, `E ⊔ L / L` is defectless if and only if `E / K` is defectless. -/
theorem isDefectlessIn_sup_iff
    (L E : IntermediateField K K̃) (hL : L ≤ absoluteRamificationField K) [FiniteDimensional K E] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    IsDefectlessIn L (IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)) ↔
      IsDefectlessIn K E := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  let := ValuativeRel.comap (algebraMap E K̃)
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  let := ValuativeRel.comap (algebraMap EL K̃)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hKE : ValuativeExtension K E :=
    ValuativeExtension.valuativeExtension_of_intermediateField E
  have hLEL : ValuativeExtension L EL :=
    ValuativeExtension.valuativeExtension_extendScalars le_sup_right
  have hL_hens : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  have hfin_EL : FiniteDimensional L EL := finiteDimensional_extendScalars_sup L E
  have hsubE : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions
  have hsubEL : Subsingleton (extensions L EL) := IsHenselian.subsingleton_extensions
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton L EL,
    isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E]
  have heq := finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq L E hL
  have hEL_pos :
      (ValuativeExtension.ramificationIdx L EL : ℚ) * ValuativeExtension.inertiaDeg L EL ≠ 0 :=
    mul_ne_zero
      (Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := L) (L := EL)))
      (Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := L) (L := EL)).ne')
  have hE_pos :
      (ValuativeExtension.ramificationIdx K E : ℚ) * ValuativeExtension.inertiaDeg K E ≠ 0 :=
    mul_ne_zero
      (Nat.cast_ne_zero.mpr (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := E)))
      (Nat.cast_ne_zero.mpr (ValuativeExtension.inertiaDeg_pos (K := K) (L := E)).ne')
  have h1 : (ValuativeExtension.ramificationIdx L EL * ValuativeExtension.inertiaDeg L EL =
      Module.finrank L EL) ↔
      (Module.finrank L EL : ℚ) /
        (ValuativeExtension.ramificationIdx L EL * ValuativeExtension.inertiaDeg L EL) = 1 := by
    rw [div_eq_one_iff_eq hEL_pos, eq_comm]
    exact_mod_cast Iff.rfl
  have h2 : (ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E =
      Module.finrank K E) ↔
      (Module.finrank K E : ℚ) /
        (ValuativeExtension.ramificationIdx K E * ValuativeExtension.inertiaDeg K E) = 1 := by
    rw [div_eq_one_iff_eq hE_pos, eq_comm]
    exact_mod_cast Iff.rfl
  rw [h1, h2, heq]

/-- **Kuhlmann, Lemma 11.78** (defect form, henselian specialization): for a henselian valued
field `(K, v)`, any subextension `L ≤ K^r`, any finite intermediate field `E` of `K̃ / K`, and
any `EL' : IntermediateField L (AlgebraicClosure L)` isomorphic to `E ⊔ L` over `L`,
`d(EL' / L, v') = d(E / K, v)`. -/
theorem defect_sup_eq
    (L E : IntermediateField K K̃) (hL : L ≤ absoluteRamificationField K) [FiniteDimensional K E]
    (v : extensions K E)
    (EL' : IntermediateField L (AlgebraicClosure L))
    (e : IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L) ≃ₐ[L] EL')
    (v' : letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L K̃)
      extensions L EL') :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L K̃)
    haveI : FiniteDimensional L EL' :=
      letI := finiteDimensional_extendScalars_sup L E
      e.toLinearEquiv.finiteDimensional
    defect EL' v' = defect E v := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  let EL := IntermediateField.extendScalars (le_sup_right : L ≤ E ⊔ L)
  have hKL : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have hL_hens : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  have hfin_EL : FiniteDimensional L EL := finiteDimensional_extendScalars_sup L E
  have : FiniteDimensional L EL' := e.toLinearEquiv.finiteDimensional
  rw [defect_eq_finrank_div_of_isHenselian (K := L) EL' v',
    defect_eq_finrank_div_of_isHenselian (K := K) E v]
  let wE : extensions K E :=
    ⟨ValuativeRel.comap (algebraMap E K̃),
      ValuativeExtension.valuativeExtension_of_intermediateField E⟩
  let wEL : extensions L EL :=
    ⟨ValuativeRel.comap (algebraMap EL K̃),
      ValuativeExtension.valuativeExtension_extendScalars le_sup_right⟩
  have : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions
  have : Subsingleton (extensions L EL') := IsHenselian.subsingleton_extensions
  have hv_eq : v = wE := Subsingleton.elim v wE
  have hv'_eq : v' = extensionsEquivOfAlgEquiv e wEL := Subsingleton.elim v' _
  rw [hv_eq, hv'_eq, ← e.toLinearEquiv.finrank_eq,
    extensionRamificationIdx_extensionsEquivOfAlgEquiv,
    extensionInertiaDeg_extensionsEquivOfAlgEquiv]
  exact finrank_div_ramificationIdx_mul_inertiaDeg_sup_eq L E hL

end Lemma1178

end ValuativeRel
