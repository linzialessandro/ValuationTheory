/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.ImmediateFinite
public import ValuationTheory.Henselian.IsHenselization

/-!
# Immediacy of the decomposition field and of the henselization

This file extends `ValuativeRel.isImmediate_decompositionField_of_finiteDimensional` to normal
algebraic extensions of arbitrary degree via Kuhlmann's Lemma 7.10 (completing Lemma 7.12), and
deduces Theorem 7.42: every henselization of a valued field `(K, v)` is an immediate separable
algebraic extension of `(K, v)`.

## Main results

* `ValuativeRel.isImmediate_decompositionField` : for any normal algebraic valuative extension
  `L/K` of arbitrary degree, the decomposition field is an immediate extension of `K`
  (Kuhlmann, Lemma 7.12).
* `ValuativeRel.henselization_isImmediate`, `ValuativeRel.Henselization.isImmediate`,
  `ValuativeRel.IsHenselization.isImmediate` : every henselization is an immediate separable
  algebraic extension of `K` (Kuhlmann, Theorem 7.42).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.3 (Lemma 7.12) and §7.8
  (Theorem 7.42).
-/

@[expose] public section

open scoped ValuativeRel

universe u v

namespace ValuativeRel

section Helpers

private theorem vle_one_of_mem_integer {K : Type*} [Field K] [ValuativeRel K] (x : 𝒪[K]) :
    (x : K) ≤ᵥ 1 := by
  have hx : valuation K (x : K) ≤ 1 := x.2
  rw [← map_one (valuation K)] at hx
  exact (valuation K).vle_iff_le.mpr hx

private theorem mem_integer_of_vle_one {K : Type*} [Field K] [ValuativeRel K] {x : K}
    (hx : x ≤ᵥ 1) : x ∈ 𝒪[K] := by
  change valuation K x ≤ 1
  rw [← map_one (valuation K)]
  exact (valuation K).vle_iff_le.mp hx

private theorem residue_eq_iff_sub_vlt_one {K : Type*} [Field K] [ValuativeRel K] (x y : 𝒪[K]) :
    IsLocalRing.residue 𝒪[K] x = IsLocalRing.residue 𝒪[K] y ↔ (x : K) - (y : K) <ᵥ 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, ← not_vle]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u.inv : K) * ((x : K) - (y : K)) = 1 := by
      have h1 := congrArg (fun z : 𝒪[K] ↦ (z : K)) u.inv_val
      simpa [hu] using h1
    have h1 := ValuativeRel.mul_vle_mul_left (vle_one_of_mem_integer u.inv) ((x : K) - (y : K))
    rwa [hmul, one_mul] at h1
  · intro hge
    have hne : (x : K) - (y : K) ≠ 0 := fun h0 ↦ zero_vlt_one (h0 ▸ hge)
    have hinv : ((x : K) - (y : K))⁻¹ ≤ᵥ 1 := by
      have h1 := ValuativeRel.mul_vle_mul_left hge ((x : K) - (y : K))⁻¹
      rwa [one_mul, mul_inv_cancel₀ hne] at h1
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨_, mem_integer_of_vle_one hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

end Helpers

/-- **Kuhlmann, Lemma 7.12** (arbitrary degree): for any normal algebraic valuative extension
`L/K`, the decomposition field `decompositionField K (L := L)` is an immediate extension of `K`. -/
theorem isImmediate_decompositionField {K L : Type*} [Field K] [Field L]
    [Algebra K L] [Normal K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] :
    letI := ValuativeRel.comap (algebraMap (decompositionField K (L := L)) L)
    haveI : ValuativeExtension K (decompositionField K (L := L)) :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K _ L,
          ← IsScalarTower.algebraMap_apply K _ L, ValuativeExtension.vle_iff_vle]⟩
    ValuativeExtension.IsImmediate K (decompositionField K (L := L)) := by
  let Z := decompositionField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  have hKZ : ValuativeExtension K Z :=
    ⟨fun _ _ ↦ by
      rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K Z L,
        ← IsScalarTower.algebraMap_apply K Z L, ValuativeExtension.vle_iff_vle]⟩
  have hZL : ValuativeExtension Z L := ValuativeExtension.of_comap Z L
  constructor
  · intro α
    obtain ⟨x, rfl⟩ := valuation_surjective (K := Z) α
    let E : IntermediateField K L :=
      IntermediateField.normalClosure K (IntermediateField.adjoin K ({x.1} : Set L)) L
    have hxE : x.1 ∈ E := IntermediateField.le_normalClosure _
      (IntermediateField.mem_adjoin_simple_self K x.1)
    have : FiniteDimensional K (IntermediateField.adjoin K ({x.1} : Set L)) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x.1).isIntegral
    have : FiniteDimensional K E := normalClosure.is_finiteDimensional K _ L
    have : Normal K E := normalClosure.normal K _ L
    let := ValuativeRel.comap (algebraMap E L)
    have : ValuativeExtension K E :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
          ← IsScalarTower.algebraMap_apply K E L, ValuativeExtension.vle_iff_vle]⟩
    have : ValuativeExtension E L := ValuativeExtension.of_comap E L
    let Z₁ := decompositionField K (L := E)
    let := ValuativeRel.comap (algebraMap Z₁ E)
    have : ValuativeExtension K Z₁ :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K Z₁ E,
          ← IsScalarTower.algebraMap_apply K Z₁ E, ValuativeExtension.vle_iff_vle]⟩
    have : ValuativeExtension Z₁ E := ValuativeExtension.of_comap Z₁ E
    have hinf : Z ⊓ E = IntermediateField.lift Z₁ := decompositionField_inf_eq_lift E
    have hxZ₁ : (⟨x.1, hxE⟩ : E) ∈ Z₁ :=
      (IntermediateField.mem_lift ⟨x.1, hxE⟩).mp (hinf ▸ ⟨x.2, hxE⟩)
    obtain ⟨γ, hγ⟩ := (isImmediate_decompositionField_of_finiteDimensional (K := K) (L := E)).1
      (valuation Z₁ ⟨⟨x.1, hxE⟩, hxZ₁⟩)
    refine ⟨γ, ?_⟩
    obtain ⟨k, rfl⟩ := valuation_surjective (K := K) γ
    rw [ValuativeExtension.mapValueGroupWithZero_valuation] at hγ
    change valuation Z₁ (algebraMap K Z₁ k) = valuation Z₁ ⟨⟨x.1, hxE⟩, hxZ₁⟩ at hγ
    apply (ValuativeExtension.mapValueGroupWithZero_strictMono (A := Z) (B := L)).injective
    have h1 := congrArg
      (ValuativeExtension.mapValueGroupWithZero E L ∘ ValuativeExtension.mapValueGroupWithZero Z₁ E)
      hγ
    simp only [Function.comp_apply,
      ValuativeExtension.mapValueGroupWithZero_valuation (A := Z₁) (B := E),
      ValuativeExtension.mapValueGroupWithZero_valuation (A := E) (B := L)] at h1
    rw [ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Z),
      ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L),
      ValuativeExtension.mapValueGroupWithZero_valuation (A := Z) (B := L),
      ← IsScalarTower.algebraMap_apply K Z L]
    simpa [← IsScalarTower.algebraMap_apply K Z₁ E, ← IsScalarTower.algebraMap_apply K E L] using h1
  · intro ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    let E : IntermediateField K L :=
      IntermediateField.normalClosure K (IntermediateField.adjoin K ({x.1.1} : Set L)) L
    have hxE : x.1.1 ∈ E := IntermediateField.le_normalClosure _
      (IntermediateField.mem_adjoin_simple_self K x.1.1)
    have : FiniteDimensional K (IntermediateField.adjoin K ({x.1.1} : Set L)) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x.1.1).isIntegral
    have : FiniteDimensional K E := normalClosure.is_finiteDimensional K _ L
    have : Normal K E := normalClosure.normal K _ L
    let := ValuativeRel.comap (algebraMap E L)
    have : ValuativeExtension K E :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
          ← IsScalarTower.algebraMap_apply K E L, ValuativeExtension.vle_iff_vle]⟩
    have : ValuativeExtension E L := ValuativeExtension.of_comap E L
    let Z₁ := decompositionField K (L := E)
    let := ValuativeRel.comap (algebraMap Z₁ E)
    have : ValuativeExtension K Z₁ :=
      ⟨fun _ _ ↦ by
        rw [comap_vle_iff, ← IsScalarTower.algebraMap_apply K Z₁ E,
          ← IsScalarTower.algebraMap_apply K Z₁ E, ValuativeExtension.vle_iff_vle]⟩
    have : ValuativeExtension Z₁ E := ValuativeExtension.of_comap Z₁ E
    have hinf : Z ⊓ E = IntermediateField.lift Z₁ := decompositionField_inf_eq_lift E
    have hxZ₁ : (⟨x.1.1, hxE⟩ : E) ∈ Z₁ :=
      (IntermediateField.mem_lift ⟨x.1.1, hxE⟩).mp (hinf ▸ ⟨x.1.2, hxE⟩)
    let x₁ : Z₁ := ⟨⟨x.1.1, hxE⟩, hxZ₁⟩
    have hx₁_int : x₁ ∈ 𝒪[Z₁] := mem_integer_of_vle_one <| by
      rw [comap_vle_iff, comap_vle_iff]
      have hx_le := vle_one_of_mem_integer x
      rwa [comap_vle_iff] at hx_le
    obtain ⟨η, hη⟩ := (isImmediate_decompositionField_of_finiteDimensional (K := K) (L := E)).2
      (IsLocalRing.residue 𝒪[Z₁] ⟨x₁, hx₁_int⟩)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective η
    refine ⟨IsLocalRing.residue 𝒪[K] a, ?_⟩
    have hres₁ : IsLocalRing.residue 𝒪[Z₁] (algebraMap 𝒪[K] 𝒪[Z₁] a) =
        IsLocalRing.residue 𝒪[Z₁] ⟨x₁, hx₁_int⟩ := by
      simpa [IsLocalRing.ResidueField.map_residue] using hη
    have hdiff₁ : algebraMap K Z₁ a.1 - x₁ <ᵥ 1 :=
      (residue_eq_iff_sub_vlt_one (algebraMap 𝒪[K] 𝒪[Z₁] a) ⟨x₁, hx₁_int⟩).mp hres₁
    have hdiffL : algebraMap K L a.1 - x.1.1 <ᵥ 1 := by
      rw [← not_vle] at hdiff₁ ⊢
      intro hle
      apply hdiff₁
      rw [comap_vle_iff, comap_vle_iff]
      simpa [x₁, map_sub, ← IsScalarTower.algebraMap_apply K Z₁ E,
        ← IsScalarTower.algebraMap_apply K E L] using hle
    have hdiffZ : algebraMap K Z a.1 - x.1 <ᵥ 1 := by
      rw [← not_vle] at hdiffL ⊢
      intro hle
      apply hdiffL
      rw [comap_vle_iff] at hle
      simpa [map_sub, ← IsScalarTower.algebraMap_apply K Z L] using hle
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[Z]) (IsLocalRing.residue 𝒪[K] a) = _
    rw [IsLocalRing.ResidueField.map_residue]
    exact (residue_eq_iff_sub_vlt_one (algebraMap 𝒪[K] 𝒪[Z] a) x).mpr hdiffZ

/-- **Kuhlmann, Theorem 7.42** (for `henselization w`): the henselization `henselization w` is an
immediate extension of `K`. -/
theorem henselization_isImmediate {K : Type u} [Field K] [ValuativeRel K]
    (w : extensions K (AlgebraicClosure K)) :
    letI := henselizationValuativeRel w
    haveI := henselization_valuativeExtension w
    ValuativeExtension.IsImmediate K (henselization w) := by
  let := w.1
  have : ValuativeExtension K (AlgebraicClosure K) := w.2
  exact isImmediate_decompositionField (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.42** (for `Henselization K`): the canonical henselization is an
immediate extension of `K`. -/
theorem Henselization.isImmediate (K : Type u) [Field K] [ValuativeRel K] :
    ValuativeExtension.IsImmediate K (Henselization K) :=
  henselization_isImmediate (defaultExtension K)

/-- **Kuhlmann, Theorem 7.42** (for any `IsHenselization K H` in any universe): every
henselization of `K` is an immediate separable algebraic extension of `K`. -/
theorem IsHenselization.isImmediate {K : Type u} {H : Type v} [Field K] [Field H]
    [Algebra K H] [ValuativeRel K] [wH : ValuativeRel H] [IsHenselization K H] :
    ValuativeExtension.IsImmediate K H := by
  let w₀ := defaultExtension K
  obtain ⟨e, he⟩ := IsHenselization.exists_algEquiv_henselization (H := H) w₀
  let := henselizationValuativeRel w₀
  have := henselization_valuativeExtension w₀
  have himm := henselization_isImmediate w₀
  have hvle (x y : H) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by
    change e.toRingHom x ≤ᵥ e.toRingHom y ↔ x ≤ᵥ y
    rw [← @comap_vle_iff H (henselization w₀) _ _ (henselizationValuativeRel w₀) e.toRingHom, he]
  constructor
  · intro α
    obtain ⟨x, rfl⟩ := valuation_surjective (K := H) α
    obtain ⟨γ, hγ⟩ := himm.1 (valuation (henselization w₀) (e x))
    obtain ⟨k, rfl⟩ := valuation_surjective (K := K) γ
    refine ⟨valuation K k, ?_⟩
    rw [ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := H)]
    rw [ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := henselization w₀)] at hγ
    have hle1 : e (algebraMap K H k) ≤ᵥ e x := by
      rw [e.commutes, (valuation (henselization w₀)).vle_iff_le, hγ]
    have hle2 : e x ≤ᵥ e (algebraMap K H k) := by
      rw [e.commutes, (valuation (henselization w₀)).vle_iff_le, hγ]
    exact le_antisymm ((valuation H).vle_iff_le.mp ((hvle _ _).mp hle1))
      ((valuation H).vle_iff_le.mp ((hvle _ _).mp hle2))
  · intro ζ
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
    have hex_int : e x.1 ∈ 𝒪[henselization w₀] := mem_integer_of_vle_one <| by
      rw [← map_one e, hvle]
      exact vle_one_of_mem_integer x
    obtain ⟨η, hη⟩ := himm.2 (IsLocalRing.residue 𝒪[henselization w₀] ⟨e x.1, hex_int⟩)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective η
    refine ⟨IsLocalRing.residue 𝒪[K] a, ?_⟩
    have hres_h : IsLocalRing.residue 𝒪[henselization w₀]
        (algebraMap 𝒪[K] 𝒪[henselization w₀] a) =
        IsLocalRing.residue 𝒪[henselization w₀] ⟨e x.1, hex_int⟩ := by
      simpa [IsLocalRing.ResidueField.map_residue] using hη
    have hdiff_h : algebraMap K (henselization w₀) a.1 - e x.1 <ᵥ 1 :=
      (residue_eq_iff_sub_vlt_one
        (algebraMap 𝒪[K] 𝒪[henselization w₀] a) ⟨e x.1, hex_int⟩).mp hres_h
    have hdiff_H : algebraMap K H a.1 - x.1 <ᵥ 1 := by
      rw [← not_vle] at hdiff_h ⊢
      intro hle
      apply hdiff_h
      rw [← e.commutes a.1, ← map_sub, ← map_one e, hvle]
      exact hle
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[H]) (IsLocalRing.residue 𝒪[K] a) = _
    rw [IsLocalRing.ResidueField.map_residue]
    exact (residue_eq_iff_sub_vlt_one (algebraMap 𝒪[K] 𝒪[H] a) x).mpr hdiff_H

end ValuativeRel
