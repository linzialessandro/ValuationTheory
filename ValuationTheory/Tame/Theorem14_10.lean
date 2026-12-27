/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.StandardPthRoots

/-!
# Standard valuation-transcendental extensions (Kuhlmann, §14.2, Theorem 14.10)

Formalizes the finite case of **Kuhlmann, Theorem 14.10** (p. 363): if `(K, v)` is an inseparably
defectless valued field of characteristic `p > 0` and `(F | K, v)` is generated over `K` by a
finite standard algebraically valuation independent pair `(x, y)` (`F = K(x, y)`), then `(F, v)`
and every henselization `(F, v)^h` are inseparably defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.10 (p. 363).
-/

@[expose] public section

open IsLocalRing ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Theorem14_10

/-- **Kuhlmann, Theorem 14.10** (finite case): if `(K, v)` is an inseparably defectless valued
field of characteristic `p > 0` and `(F | K, v)` is generated over `K` by a finite standard
algebraically valuation independent pair `(x, y)` (i.e. `F = K(x, y)`), then `(F, v)` is
inseparably defectless. -/
theorem isInseparablyDefectless_of_adjoin_eq_top
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {ι κ : Type*} [Finite ι] [Finite κ] {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (hK : IsInseparablyDefectless K) :
    IsInseparablyDefectless F := by
  have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : ExpChar K p := .prime hp.out
  refine IsDefectlessInPthRootField.isInseparablyDefectless (K := F) (p := p) fun L _ hL ↦ ?_
  let Ω := AlgebraicClosure F
  let := algebraicClosureValuativeRel F; have := algebraicClosureValuativeExtension F
  let : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := Ω) fun _ ↦ rfl
  have : ValuativeExtension K Ω := ⟨fun a b ↦
    (vle_iff_vle (A := F) (B := Ω) (algebraMap K F a) (algebraMap K F b)).trans (vle_iff_vle a b)⟩
  obtain ⟨K₀, t', hK₀_fin, hK₀_pow, ht', hF_le, hLE⟩ := exists_pthRoot_container (p := p) hgen L hL
  have : FiniteDimensional K K₀ := hK₀_fin
  let E_K₀ : IntermediateField K₀ Ω := IntermediateField.adjoin K₀ (Set.range t')
  let E : IntermediateField F Ω := { E_K₀.toSubfield with algebraMap_mem' := hF_le }
  let := ValuativeRel.comap (algebraMap K₀ Ω)
  have : ValuativeExtension K K₀ := ⟨fun a b ↦ by
    rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle a b⟩
  let := intermediateValuativeRel E; have := valuativeExtension_intermediate E
  let iK₀E : K₀ →+* E :=
    { toFun := fun a ↦ ⟨a.1, IntermediateField.algebraMap_mem E_K₀ a⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let : Algebra K₀ E := iK₀E.toAlgebra
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := F) (A := E) fun _ ↦ rfl
  have := IsScalarTower.of_algebraMap_eq (R := K) (S := K₀) (A := E) fun _ ↦ Subtype.ext rfl
  have : ValuativeExtension K₀ E := ⟨fun _ _ ↦ by rw [comap_vle_iff, comap_vle_iff]; rfl⟩
  let x'E : ι → E := fun i ↦
    ⟨t' (Sum.inl i), IntermediateField.subset_adjoin K₀ (Set.range t') ⟨Sum.inl i, rfl⟩⟩
  let y'E : κ → E := fun j ↦
    ⟨t' (Sum.inr j), IntermediateField.subset_adjoin K₀ (Set.range t') ⟨Sum.inr j, rfl⟩⟩
  have hK₀_pow' : ∀ a : K₀, ∃ c : K, a ^ p = algebraMap K K₀ c := fun a ↦ by
    obtain ⟨c, hc⟩ := hK₀_pow a; exact ⟨c, Subtype.ext hc⟩
  have hx'E : ∀ i, x'E i ^ p = algebraMap F E (x i) := fun i ↦ Subtype.ext (ht' (Sum.inl i))
  have hy'E : ∀ j, y'E j ^ p = algebraMap F E (y j) := fun j ↦ Subtype.ext (ht' (Sum.inr j))
  have : IsPurelyInseparable K K₀ := (isPurelyInseparable_iff_pow_mem K p).mpr fun a ↦ by
    obtain ⟨c, hc⟩ := hK₀_pow' a; exact ⟨1, c, by simpa [pow_one] using hc.symm⟩
  have hE_le_pth : E ≤ pthRootField (K := F) (p := p) := by
    let PK₀ : IntermediateField K₀ Ω :=
      { (pthRootField (K := F) (p := p)).toSubfield with
        algebraMap_mem' := fun a ↦ by
          obtain ⟨c, hc⟩ := hK₀_pow a
          exact IntermediateField.mem_bot.mpr ⟨algebraMap K F c, hc.symm⟩ }
    have hle : E_K₀ ≤ PK₀ := IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨k, rfl⟩; exact IntermediateField.mem_bot.mpr ⟨Sum.elim x y k, (ht' k).symm⟩
    exact fun _ hz ↦ hle hz
  have : IsPurelyInseparable F E := isPurelyInseparable_of_le_pthRootField E hE_le_pth
  obtain ⟨hE_fin, hE_rank⟩ := finiteDimensional_and_finrank_le K₀ t' ht' hF_le fun _ hz ↦
    IntermediateField.mem_bot.mp (mem_pthRootField.mp (hE_le_pth hz))
  have : FiniteDimensional F E := hE_fin
  have hstd' : IsStandardValuationIndependent K₀ x'E y'E :=
    isStandardValuationIndependent_pthRoots hstd hK₀_pow' hx'E hy'E
  have hK₀_def : ramificationIdx K K₀ * inertiaDeg K K₀ = Module.finrank K K₀ :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := K) (L := K₀)).mp
      hK.isDefectlessIn
  have hE_def : IsDefectlessIn F E := by
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := F) (L := E)]
    refine le_antisymm (ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := E)) ?_
    calc Module.finrank F E
        ≤ Module.finrank K K₀ * p ^ Fintype.card (ι ⊕ κ) := hE_rank
      _ = (ramificationIdx K K₀ * p ^ Fintype.card ι) *
            (inertiaDeg K K₀ * p ^ Fintype.card κ) := by
          rw [Fintype.card_sum, pow_add, ← hK₀_def]; ring
      _ ≤ ramificationIdx F E * inertiaDeg F E := Nat.mul_le_mul
          (ramificationIdx_mul_pow_le hstd hgen hx'E hstd'.values_indep)
          (inertiaDeg_mul_pow_le hstd hgen hy'E hstd'.val_eq_one hstd'.residues_indep)
  have hLE' : L ≤ E := fun z hz ↦ hLE z hz
  let E_L := IntermediateField.extendScalars hLE'
  let eEL : E_L ≃ₐ[F] E :=
    { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : FiniteDimensional F E_L := eEL.symm.toLinearEquiv.finiteDimensional
  exact IsDefectlessIn.of_tower F L E_L ((isDefectlessIn_congr eEL).mpr hE_def)

/-- **Kuhlmann, Theorem 14.10** (finite case, henselization): under the same hypotheses,
every henselization `(F, v)^h` of `(F, v)` is inseparably defectless. -/
theorem isInseparablyDefectless_henselization_of_adjoin_eq_top
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {ι κ : Type*} [Finite ι] [Finite κ] {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (hK : IsInseparablyDefectless K) (w : extensions F (AlgebraicClosure F)) :
    letI := henselizationValuativeRel w
    IsInseparablyDefectless (henselization w) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  exact (isInseparablyDefectless_iff_isInseparablyDefectless_henselization (p := p) w).mp
    (isInseparablyDefectless_of_adjoin_eq_top (p := p) hstd hgen hK)

end Theorem14_10

end ValuativeRel

end
