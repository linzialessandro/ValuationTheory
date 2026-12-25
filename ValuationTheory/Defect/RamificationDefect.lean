/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemmaGeneral
public import ValuationTheory.Ramification.RamificationSynopsis

/-!
# Invariance of the defect across Z, T, V (Kuhlmann, Lemmas 11.21–11.22)

This file proves **Kuhlmann, Lemma 11.21**: for a finite normal valuative extension `L / K` with
decomposition field `Z`, inertia field `T`, and ramification field `V`, the defect does not change
when passing from `K` to `Z`, `T`, or `V`:

`d(L|K, v) = d(L|Z, v) = d(L|T, v) = d(L|V, v)`.

We provide both Type-level rational/multiplicative formulations (in full universe generality for
any finite normal `L / K`) and literal `ValuativeRel.defect` equalities for finite normal
intermediate fields `L` of `AlgebraicClosure K / K`.

## Main results

* `ValuativeExtension.finrank_div_eq_decompositionField`,
  `ValuativeExtension.finrank_div_eq_inertiaField`,
  `ValuativeExtension.finrank_div_eq_ramificationField` : Type-level **Kuhlmann, Lemma 11.21**:
  `[L : K] / (e(L/K) * f(L/K) * g(L/K)) = [L : X] / (e(L/X) * f(L/X))` for `X ∈ {Z, T, V}`.
* `ValuativeRel.defect_eq_defect_decompositionField`,
  `ValuativeRel.defect_eq_defect_inertiaField`,
  `ValuativeRel.defect_eq_defect_ramificationField` : literal `ValuativeRel.defect` form of
  **Kuhlmann, Lemma 11.21**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.3 (“The Lemma of
  Ostrowski”), Lemma 11.21 and Lemma 11.22.
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeExtension

section Lemma1121

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Normal K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Core step for **Kuhlmann, Lemma 11.21**: for any intermediate field `E` of `L / K` with
`Z ≤ E ≤ V` such that `E / Z` is normal,
`[E : K] = e(E/K) * f(E/K) * g(L/K)`. -/
private theorem finrank_eq_mul_natCard_of_decompositionField_le_of_le_ramificationField
    (E : IntermediateField K L)
    (hZE : ValuativeRel.decompositionField K (L := L) ≤ E)
    (hEV : E ≤ ValuativeRel.ramificationField K (L := L))
    [Normal (ValuativeRel.decompositionField K (L := L)) (IntermediateField.extendScalars hZE)] :
    letI := ValuativeRel.comap (algebraMap E L)
    haveI : ValuativeExtension K E := valuativeExtension_of_intermediateField E
    Module.finrank K E =
      ramificationIdx K E * inertiaDeg K E * Nat.card (ValuativeRel.extensions K L) := by
  let Z := ValuativeRel.decompositionField K (L := L)
  let EZ := IntermediateField.extendScalars hZE
  let := ValuativeRel.comap (algebraMap Z L)
  let := ValuativeRel.comap (algebraMap E L)
  let := ValuativeRel.comap (algebraMap EZ L)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hKE : ValuativeExtension K E := valuativeExtension_of_intermediateField E
  have hZE_ext : ValuativeExtension Z EZ := valuativeExtension_extendScalars hZE
  have hZ_imm : IsImmediate K Z := ValuativeRel.isImmediate_decompositionField (K := K) (L := L)
  have he_KZ : ramificationIdx K Z = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hZ_imm).1
  have hf_KZ : inertiaDeg K Z = 1 :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp hZ_imm).2
  have hg_Z : Module.finrank K Z = Nat.card (ValuativeRel.extensions K L) :=
    (ValuativeRel.natCard_extensions_eq_finrank_decompositionField (K := K) (L := L)).symm
  let eEEZ : E ≃ₐ[K] EZ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hfin_EZ : FiniteDimensional Z EZ := by
    have : FiniteDimensional K EZ := eEEZ.toLinearEquiv.finiteDimensional
    exact FiniteDimensional.right K Z EZ
  have hdeg_ZEZ : Module.finrank Z EZ =
      ramificationIdx Z EZ * inertiaDeg Z EZ * Nat.card (ValuativeRel.extensions Z EZ) :=
    finrank_eq_ramificationIdx_mul_inertiaDeg_mul_natCard_of_le_ramificationField hZE hEV
  have hg_ZEZ : Nat.card (ValuativeRel.extensions Z EZ) = 1 :=
    natCard_extensions_eq_one_of_decompositionField_le le_rfl hZE
  rw [hg_ZEZ, mul_one] at hdeg_ZEZ
  have hKEZ : ValuativeExtension K EZ := ValuativeExtension.comp (K := K) (F := Z) (L := EZ)
  have hcomap_E : ValuativeRel.comap eEEZ.toRingHom = ValuativeRel.comap (algebraMap E L) := by
    ext x y
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  have hfin_eq : Module.finrank K E = Module.finrank K EZ := eEEZ.toLinearEquiv.finrank_eq
  have he_eq : ramificationIdx K E = ramificationIdx K EZ :=
    ramificationIdx_eq_of_algEquiv eEEZ hcomap_E
  have hf_eq : inertiaDeg K E = inertiaDeg K EZ :=
    inertiaDeg_eq_of_algEquiv eEEZ hcomap_E
  rw [hfin_eq, he_eq, hf_eq, ← Module.finrank_mul_finrank K Z EZ, hg_Z, hdeg_ZEZ,
    ← ramificationIdx_mul_ramificationIdx (K := K) (F := Z) (L := EZ), he_KZ, one_mul,
    ← inertiaDeg_mul_inertiaDeg (K := K) (F := Z) (L := EZ), hf_KZ, one_mul]
  ring

/-- Core rational-ratio step for **Kuhlmann, Lemma 11.21**: for any intermediate field `E` of
`L / K` with `Z ≤ E ≤ V` and `E / Z` normal,
`[L : K] / (e(L/K) * f(L/K) * g(L/K)) = [L : E] / (e(L/E) * f(L/E))`. -/
private theorem finrank_div_eq_of_decompositionField_le_of_le_ramificationField
    (E : IntermediateField K L)
    (hZE : ValuativeRel.decompositionField K (L := L) ≤ E)
    (hEV : E ≤ ValuativeRel.ramificationField K (L := L))
    [Normal (ValuativeRel.decompositionField K (L := L)) (IntermediateField.extendScalars hZE)] :
    letI := ValuativeRel.comap (algebraMap E L)
    haveI : ValuativeExtension E L := ValuativeExtension.of_comap E L
    (Module.finrank K L : ℚ) /
        (ramificationIdx K L * inertiaDeg K L * Nat.card (ValuativeRel.extensions K L)) =
      (Module.finrank E L : ℚ) / (ramificationIdx E L * inertiaDeg E L) := by
  let := ValuativeRel.comap (algebraMap E L)
  have hKE : ValuativeExtension K E := valuativeExtension_of_intermediateField E
  have hEL : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have hfin_EL : FiniteDimensional E L := FiniteDimensional.right K E L
  have hdeg_KE :=
    finrank_eq_mul_natCard_of_decompositionField_le_of_le_ramificationField (K := K) (L := L)
      E hZE hEV
  have hdeg_tower : Module.finrank K L = Module.finrank K E * Module.finrank E L :=
    (Module.finrank_mul_finrank K E L).symm
  have he_tower : ramificationIdx K L = ramificationIdx K E * ramificationIdx E L :=
    (ramificationIdx_mul_ramificationIdx (K := K) (F := E) (L := L)).symm
  have hf_tower : inertiaDeg K L = inertiaDeg K E * inertiaDeg E L :=
    (inertiaDeg_mul_inertiaDeg (K := K) (F := E) (L := L)).symm
  have hpos_eKE : (ramificationIdx K E : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ramificationIdx_ne_zero (K := K) (L := E))
  have hpos_fKE : (inertiaDeg K E : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (inertiaDeg_pos (K := K) (L := E)).ne'
  have hpos_eEL : (ramificationIdx E L : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ramificationIdx_ne_zero (K := E) (L := L))
  have hpos_fEL : (inertiaDeg E L : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (inertiaDeg_pos (K := E) (L := L)).ne'
  have hpos_g : (Nat.card (ValuativeRel.extensions K L) : ℚ) ≠ 0 := by
    have hfin_ext : Finite (ValuativeRel.extensions K L) := inferInstance
    have hne : Nonempty (ValuativeRel.extensions K L) := ⟨⟨‹ValuativeRel L›, ‹_›⟩⟩
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [hdeg_tower, hdeg_KE, he_tower, hf_tower]
  push_cast
  field_simp

/-- `IntermediateField.extendScalars (le_refl Z)` is normal over `Z`. -/
private theorem normal_extendScalars_refl {K L : Type*} [Field K] [Field L] [Algebra K L]
    (Z : IntermediateField K L) :
    Normal Z (IntermediateField.extendScalars (le_refl Z)) := by
  let eZ : IntermediateField.extendScalars (le_refl Z) ≃ₐ[Z] Z :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  exact Normal.of_equiv_equiv (f := RingEquiv.refl Z) (g := eZ.symm.toRingEquiv) (by
    ext z; rfl)

/-- **Kuhlmann, Lemma 11.21** (Type-level form, decomposition field `Z`): for a finite normal
valuative extension `L / K` with decomposition field `Z`,
`[L : K] / (e(L/K) * f(L/K) * g(L/K)) = [L : Z] / (e(L/Z) * f(L/Z))`. -/
theorem finrank_div_eq_decompositionField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.decompositionField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.decompositionField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    (Module.finrank K L : ℚ) /
        (ramificationIdx K L * inertiaDeg K L * Nat.card (ValuativeRel.extensions K L)) =
      (Module.finrank (ValuativeRel.decompositionField K (L := L)) L : ℚ) /
        (ramificationIdx (ValuativeRel.decompositionField K (L := L)) L *
          inertiaDeg (ValuativeRel.decompositionField K (L := L)) L) := by
  let Z := ValuativeRel.decompositionField K (L := L)
  have : Normal Z (IntermediateField.extendScalars (le_refl Z)) := normal_extendScalars_refl Z
  exact finrank_div_eq_of_decompositionField_le_of_le_ramificationField (K := K) (L := L)
    Z le_rfl ValuativeRel.decompositionField_le_ramificationField

/-- **Kuhlmann, Lemma 11.21** (Type-level form, inertia field `T`): for a finite normal valuative
extension `L / K` with inertia field `T`,
`[L : K] / (e(L/K) * f(L/K) * g(L/K)) = [L : T] / (e(L/T) * f(L/T))`. -/
theorem finrank_div_eq_inertiaField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    (Module.finrank K L : ℚ) /
        (ramificationIdx K L * inertiaDeg K L * Nat.card (ValuativeRel.extensions K L)) =
      (Module.finrank (ValuativeRel.inertiaField K (L := L)) L : ℚ) /
        (ramificationIdx (ValuativeRel.inertiaField K (L := L)) L *
          inertiaDeg (ValuativeRel.inertiaField K (L := L)) L) := by
  have : IsGalois (ValuativeRel.decompositionField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))) :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField
      (ValuativeRel.valuation L).valuationSubring
  exact finrank_div_eq_of_decompositionField_le_of_le_ramificationField (K := K) (L := L)
    (ValuativeRel.inertiaField K (L := L))
    ValuativeRel.decompositionField_le_inertiaField
    ValuativeRel.inertiaField_le_ramificationField

/-- **Kuhlmann, Lemma 11.21** (Type-level form, ramification field `V`): for a finite normal
valuative extension `L / K` with ramification field `V`,
`[L : K] / (e(L/K) * f(L/K) * g(L/K)) = [L : V] / (e(L/V) * f(L/V))`. -/
theorem finrank_div_eq_ramificationField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    (Module.finrank K L : ℚ) /
        (ramificationIdx K L * inertiaDeg K L * Nat.card (ValuativeRel.extensions K L)) =
      (Module.finrank (ValuativeRel.ramificationField K (L := L)) L : ℚ) /
        (ramificationIdx (ValuativeRel.ramificationField K (L := L)) L *
          inertiaDeg (ValuativeRel.ramificationField K (L := L)) L) := by
  have : IsGalois (ValuativeRel.decompositionField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.decompositionField_le_ramificationField (K := K) (L := L))) :=
    ValuationSubring.isGalois_ramificationField_over_decompositionField
      (ValuativeRel.valuation L).valuationSubring
  exact finrank_div_eq_of_decompositionField_le_of_le_ramificationField (K := K) (L := L)
    (ValuativeRel.ramificationField K (L := L))
    ValuativeRel.decompositionField_le_ramificationField le_rfl

end Lemma1121

end ValuativeExtension

namespace ValuativeRel

section Lemma1121Defect

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Helper: when `extensions X L` is a subsingleton, `defect LX vX` for any `X`-algebra equivalence
`e : L ≃ₐ[X] LX` equals `[L : X] / (e(L/X) * f(L/X))`. -/
private theorem defect_eq_finrank_div_of_subsingleton_of_algEquiv {X : Type u} {L : Type v}
    [Field X] [Field L] [Algebra X L] [FiniteDimensional X L]
    [ValuativeRel X] [wL : ValuativeRel L] [hXL : ValuativeExtension X L]
    [Subsingleton (extensions X L)]
    (LX : IntermediateField X (AlgebraicClosure X)) (e : L ≃ₐ[X] LX) (vX : extensions X LX) :
    defect LX vX =
      (Module.finrank X L : ℚ) /
        (ValuativeExtension.ramificationIdx X L * ValuativeExtension.inertiaDeg X L) := by
  have hfin_LX : FiniteDimensional X LX := e.toLinearEquiv.finiteDimensional
  have hsub_LX : Subsingleton (extensions X LX) := (extensionsEquivOfAlgEquiv e).symm.subsingleton
  have hcomap : @ValuativeRel.comap L LX _ _ vX.1 e.toRingHom = wL := by
    let v' : extensions X L := ⟨@ValuativeRel.comap L LX _ _ vX.1 e.toRingHom, by
      let := @ValuativeRel.comap L LX _ _ vX.1 e.toRingHom
      let := vX.1
      have : ValuativeExtension X LX := vX.2
      refine ⟨fun a b ↦ ?_⟩
      rw [@ValuativeRel.comap_vle_iff L LX _ _ vX.1 e.toRingHom]
      change e (algebraMap X L a) ≤ᵥ e (algebraMap X L b) ↔ a ≤ᵥ b
      rw [e.commutes, e.commutes, ValuativeExtension.vle_iff_vle]⟩
    exact congrArg Subtype.val (Subsingleton.elim v' ⟨wL, hXL⟩)
  rw [defect_eq_finrank_div_of_subsingleton LX vX, ← e.toLinearEquiv.finrank_eq]
  have he_eq : extensionRamificationIdx vX = ValuativeExtension.ramificationIdx X L := by
    let := vX.1
    have : ValuativeExtension X LX := vX.2
    exact (ValuativeExtension.ramificationIdx_eq_of_algEquiv e hcomap).symm
  have hf_eq : extensionInertiaDeg vX = ValuativeExtension.inertiaDeg X L := by
    let := vX.1
    have : ValuativeExtension X LX := vX.2
    exact (ValuativeExtension.inertiaDeg_eq_of_algEquiv e hcomap).symm
  rw [he_eq, hf_eq]

/-- Helper for **Kuhlmann, Lemma 11.21** in literal `defect` form: for a finite normal intermediate
field `L` of `K̃ / K`, `v : extensions K L`, and an intermediate field `X` of `L / K` with
`Z ≤ X ≤ V` and `X / Z` normal, `defect L v = defect L_X v_X` for any `e : L ≃ₐ[X] L_X` into
`AlgebraicClosure X`. -/
private theorem defect_eq_defect_of_decompositionField_le_of_le_ramificationField
    (L : IntermediateField K K̃) [FiniteDimensional K L] [Normal K L] (v : extensions K L)
    (X : IntermediateField K L)
    (hZX : letI := v.1; decompositionField K (L := L) ≤ X)
    (hXV : letI := v.1; X ≤ ramificationField K (L := L))
    [hnorm : letI := v.1
      Normal (decompositionField K (L := L)) (IntermediateField.extendScalars hZX)]
    (LX : IntermediateField X (AlgebraicClosure X)) (e : L ≃ₐ[X] LX)
    (vX : letI := @ValuativeRel.comap X L _ _ v.1 (algebraMap X L); extensions X LX) :
    letI := @ValuativeRel.comap X L _ _ v.1 (algebraMap X L)
    defect L v = defect LX vX := by
  let := v.1
  have hKL : ValuativeExtension K L := v.2
  let wX : ValuativeRel X := ValuativeRel.comap (algebraMap X L)
  have hXL : ValuativeExtension X L := ValuativeExtension.of_comap X L
  have hfin_XL : FiniteDimensional X L := FiniteDimensional.right K X L
  have hsub_XL : Subsingleton (extensions X L) :=
    (subsingleton_extensions_iff_decompositionField_le (K := K) (L := L) X).mpr hZX
  have hdef_L : defect L v =
      (Module.finrank K L : ℚ) /
        (ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L *
          Nat.card (extensions K L)) := by
    have h1 := finrank_eq_defect_mul_of_normal L v
    have hpos : (extensionRamificationIdx v : ℚ) * extensionInertiaDeg v *
        Nat.card (extensions K L) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Nat.cast_ne_zero.mpr (extensionRamificationIdx_pos v).ne'
      · exact Nat.cast_ne_zero.mpr (extensionInertiaDeg_pos v).ne'
      · have : Nonempty (extensions K L) := ⟨v⟩
        exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hdiv : defect L v = (Module.finrank K L : ℚ) /
        ((extensionRamificationIdx v : ℚ) * extensionInertiaDeg v *
          Nat.card (extensions K L)) := by
      rw [eq_div_iff hpos]
      linarith
    exact hdiv
  have hdef_LX : defect LX vX =
      (Module.finrank X L : ℚ) /
        (ValuativeExtension.ramificationIdx X L * ValuativeExtension.inertiaDeg X L) :=
    defect_eq_finrank_div_of_subsingleton_of_algEquiv (X := X) (L := L) LX e vX
  rw [hdef_L, hdef_LX]
  exact ValuativeExtension.finrank_div_eq_of_decompositionField_le_of_le_ramificationField
    (K := K) (L := L) X hZX hXV

/-- **Kuhlmann, Lemma 11.21** (literal `defect` form, decomposition field `Z`): for a finite normal
intermediate field `L` of `K̃ / K`, `v : extensions K L`, and `Z = decompositionField K (L := L)`,
`d(L|K, v) = d(L|Z, v)`. -/
theorem defect_eq_defect_decompositionField
    (L : IntermediateField K K̃) [FiniteDimensional K L] [Normal K L] (v : extensions K L)
    (LZ : letI := v.1; IntermediateField (decompositionField K (L := L))
      (AlgebraicClosure (decompositionField K (L := L))))
    (e : letI := v.1; L ≃ₐ[decompositionField K (L := L)] LZ)
    (vZ : letI := v.1
      letI := ValuativeRel.comap (algebraMap (decompositionField K (L := L)) L)
      extensions (decompositionField K (L := L)) LZ) :
    letI := v.1
    letI := ValuativeRel.comap (algebraMap (decompositionField K (L := L)) L)
    defect L v = defect LZ vZ := by
  let := v.1
  let Z := decompositionField K (L := L)
  have : Normal Z (IntermediateField.extendScalars (le_refl Z)) :=
    ValuativeExtension.normal_extendScalars_refl Z
  exact defect_eq_defect_of_decompositionField_le_of_le_ramificationField L v Z le_rfl
    decompositionField_le_ramificationField LZ e vZ

/-- **Kuhlmann, Lemma 11.21** (literal `defect` form, inertia field `T`): for a finite normal
intermediate field `L` of `K̃ / K`, `v : extensions K L`, and `T = inertiaField K (L := L)`,
`d(L|K, v) = d(L|T, v)`. -/
theorem defect_eq_defect_inertiaField
    (L : IntermediateField K K̃) [FiniteDimensional K L] [Normal K L] (v : extensions K L)
    (LT : letI := v.1; IntermediateField (inertiaField K (L := L))
      (AlgebraicClosure (inertiaField K (L := L))))
    (e : letI := v.1; L ≃ₐ[inertiaField K (L := L)] LT)
    (vT : letI := v.1
      letI := ValuativeRel.comap (algebraMap (inertiaField K (L := L)) L)
      extensions (inertiaField K (L := L)) LT) :
    letI := v.1
    letI := ValuativeRel.comap (algebraMap (inertiaField K (L := L)) L)
    defect L v = defect LT vT := by
  let := v.1
  have : IsGalois (decompositionField K (L := L))
      (IntermediateField.extendScalars
        (decompositionField_le_inertiaField (K := K) (L := L))) :=
    ValuationSubring.isGalois_inertiaField_over_decompositionField
      (ValuativeRel.valuation L).valuationSubring
  exact defect_eq_defect_of_decompositionField_le_of_le_ramificationField L v
    (inertiaField K (L := L)) decompositionField_le_inertiaField
    inertiaField_le_ramificationField LT e vT

/-- **Kuhlmann, Lemma 11.21** (literal `defect` form, ramification field `V`): for a finite normal
intermediate field `L` of `K̃ / K`, `v : extensions K L`, and `V = ramificationField K (L := L)`,
`d(L|K, v) = d(L|V, v)`. -/
theorem defect_eq_defect_ramificationField
    (L : IntermediateField K K̃) [FiniteDimensional K L] [Normal K L] (v : extensions K L)
    (LV : letI := v.1; IntermediateField (ramificationField K (L := L))
      (AlgebraicClosure (ramificationField K (L := L))))
    (e : letI := v.1; L ≃ₐ[ramificationField K (L := L)] LV)
    (vV : letI := v.1
      letI := ValuativeRel.comap (algebraMap (ramificationField K (L := L)) L)
      extensions (ramificationField K (L := L)) LV) :
    letI := v.1
    letI := ValuativeRel.comap (algebraMap (ramificationField K (L := L)) L)
    defect L v = defect LV vV := by
  let := v.1
  have : IsGalois (decompositionField K (L := L))
      (IntermediateField.extendScalars
        (decompositionField_le_ramificationField (K := K) (L := L))) :=
    ValuationSubring.isGalois_ramificationField_over_decompositionField
      (ValuativeRel.valuation L).valuationSubring
  exact defect_eq_defect_of_decompositionField_le_of_le_ramificationField L v
    (ramificationField K (L := L)) decompositionField_le_ramificationField le_rfl LV e vV

end Lemma1121Defect

end ValuativeRel
