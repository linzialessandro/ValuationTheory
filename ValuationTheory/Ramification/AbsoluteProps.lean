/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Tower
public import ValuationTheory.Ramification.Absolute
public import ValuationTheory.Ramification.RamificationSynopsis

/-!
# Properties of the absolute inertia and ramification fields (Kuhlmann, Lemmas 7.28, 7.29, 7.31)

Let `(K, v)` be a henselian valued field with absolute inertia field `K^i` and absolute
ramification field `K^r` inside `AlgebraicClosure K`. This file establishes:

* **Kuhlmann, Lemma 7.28**: for any algebraic intermediate field `L` of `AlgebraicClosure K / K`,
  `(AlgebraicClosure K / L)^i = L ⊔ K^i` and `(AlgebraicClosure K / L)^r = L ⊔ K^r`
  (`ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField`,
  `ValuativeRel.ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField`).
* **Kuhlmann, Lemma 7.29**: for any finite subextension `K ≤ K₀ ≤ K₁ ≤ K^r`,
  - `(K₁ / K₀, v)` is defectless
    (`ValuativeExtension.isDefectlessIn_of_le_absoluteRamificationField`) and
    `[K₁ : K₀] = e(K₁ / K₀) * f(K₁ / K₀)`
    (`finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField`);
  - `e(K₁ / K₀)` is coprime to `ringExpChar 𝓀[K]`
    (`ValuativeExtension.coprime_ramificationIdx_of_le_absoluteRamificationField`);
  - `K₁ / K₀` is separable (`ValuativeRel.isSeparable_of_le_absoluteRamificationField`).
* **Kuhlmann, Lemma 7.31**: for any normal intermediate extension `L` of `AlgebraicClosure K / K`,
  `K^i ⊓ L = IntermediateField.lift (L / K)^i` and `K^r ⊓ L = IntermediateField.lift (L / K)^r`
  (`ValuativeRel.absoluteInertiaField_inf_eq_lift`,
  `ValuativeRel.absoluteRamificationField_inf_eq_lift`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemmas 7.28, 7.29, and 7.31.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma728And731

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

/-- **Kuhlmann, Lemma 7.28** (`L^i = L.K^i`): for an algebraic extension `L` of a henselian field
`K` inside `AlgebraicClosure K`, the absolute inertia field of `L` inside `AlgebraicClosure K`
equals `L ⊔ K^i`. -/
theorem inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField
    (L : IntermediateField K (AlgebraicClosure K)) :
    (letI := absoluteValuativeRel K; inertiaField L (L := AlgebraicClosure K)).restrictScalars K =
      L ⊔ absoluteInertiaField K := by
  let := absoluteValuativeRel K
  exact inertiaField_intermediateField_restrictScalars (K := K) (L := AlgebraicClosure K) L

/-- **Kuhlmann, Lemma 7.28** (`L^r = L.K^r`): for an algebraic extension `L` of a henselian field
`K` inside `AlgebraicClosure K`, the absolute ramification field of `L` inside `AlgebraicClosure K`
equals `L ⊔ K^r`. -/
theorem ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField
    (L : IntermediateField K (AlgebraicClosure K)) :
    (letI := absoluteValuativeRel K;
      ramificationField L (L := AlgebraicClosure K)).restrictScalars K =
      L ⊔ absoluteRamificationField K := by
  let := absoluteValuativeRel K
  exact ramificationField_intermediateField_restrictScalars (K := K) (L := AlgebraicClosure K) L

/-- **Kuhlmann, Lemma 7.31** (`(L/K)^i = L ∩ K^i`): for any normal intermediate extension `L` of
`AlgebraicClosure K / K`, the inertia field of `L/K` lifts to `K^i ⊓ L`. -/
theorem absoluteInertiaField_inf_eq_lift
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    absoluteInertiaField K ⊓ L = IntermediateField.lift (inertiaField K (L := L)) := by
  let := absoluteValuativeRel K
  exact inertiaField_inf_eq_lift (K := K) (L := AlgebraicClosure K) L

/-- **Kuhlmann, Lemma 7.31** (`(L/K)^r = L ∩ K^r`): for any normal intermediate extension `L` of
`AlgebraicClosure K / K`, the ramification field of `L/K` lifts to `K^r ⊓ L`. -/
theorem absoluteRamificationField_inf_eq_lift
    (L : IntermediateField K (AlgebraicClosure K)) [Normal K L] :
    letI := absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    absoluteRamificationField K ⊓ L = IntermediateField.lift (ramificationField K (L := L)) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  exact ramificationField_inf_eq_lift (K := K) (L := AlgebraicClosure K) L

/-- **Kuhlmann, Lemma 7.29** (separability): any intermediate extension `K ≤ K₀ ≤ K₁ ≤ K^r` is
separable. -/
theorem isSeparable_of_le_absoluteRamificationField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ absoluteRamificationField K) :
    Algebra.IsSeparable K₀ (IntermediateField.extendScalars h01) := by
  have hsep₁ : Algebra.IsSeparable K (IntermediateField.extendScalars h01) := by
    refine ⟨fun x ↦ ?_⟩
    have hx : (x : AlgebraicClosure K) ∈ separableClosure K (AlgebraicClosure K) :=
      absoluteRamificationField_le_separableClosure K (hK₁ x.2)
    have hsep := mem_separableClosure_iff.mp hx
    rwa [IsSeparable, ← minpoly.algHom_eq
      ((IntermediateField.extendScalars h01).val.restrictScalars K) Subtype.val_injective]
  exact ⟨fun x ↦ IsSeparable.tower_top K₀ (Algebra.IsSeparable.isSeparable K x)⟩

end Lemma728And731

end ValuativeRel

namespace ValuativeExtension

section Lemma729

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.29** (defectlessness): for a henselian field `(K, v)` and any finite
subextension `K ≤ K₀ ≤ K₁ ≤ K^r` (not necessarily normal), `(K₁ / K₀, v)` is defectless. -/
theorem isDefectlessIn_of_le_absoluteRamificationField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01)
      (AlgebraicClosure K))
    ValuativeRel.IsDefectlessIn K₀ (IntermediateField.extendScalars h01) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure K))
  let N : IntermediateField K₀ (AlgebraicClosure K) :=
    IntermediateField.normalClosure K₀ E₁ (AlgebraicClosure K)
  have hE₁N : E₁ ≤ N := IntermediateField.le_normalClosure E₁
  have hNK : N.restrictScalars K ≤ ValuativeRel.absoluteRamificationField K := by
    intro x hx
    let Kr : IntermediateField K₀ (AlgebraicClosure K) :=
      IntermediateField.extendScalars (h01.trans hK₁)
    have hle : N ≤ Kr := by
      rw [normalClosure_le_iff]
      intro f y hy
      obtain ⟨z, rfl⟩ := hy
      let fL := f.liftNormal (AlgebraicClosure K)
      let g₀ : AlgebraicClosure K ≃ₐ[K₀] AlgebraicClosure K :=
        AlgEquiv.ofBijective fL (fL.normal_bijective K₀ (AlgebraicClosure K) (AlgebraicClosure K))
      let g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g₀.restrictScalars K
      have hgz : g z.1 = f z := by
        simpa [g, g₀, fL] using AlgHom.liftNormal_commutes f (AlgebraicClosure K) z
      have hstab : (ValuativeRel.absoluteRamificationField K).map g.toAlgHom =
          ValuativeRel.absoluteRamificationField K := by
        change ((ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.ramificationField
          K).map g.toAlgHom =
          (ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.ramificationField K
        rw [← ValuationSubring.ramificationField_smul g _,
          ValuativeRel.smul_valuationSubring_eq_of_isHenselian K g]
      have hmem : f z ∈ (ValuativeRel.absoluteRamificationField K).map g.toAlgHom :=
        (IntermediateField.mem_map _).mpr ⟨z.1, hK₁ z.2, hgz⟩
      rwa [hstab] at hmem
    exact hle hx
  have hK₀N : K₀ ≤ N.restrictScalars K := fun x hx ↦ N.algebraMap_mem ⟨x, hx⟩
  let NE : IntermediateField K₀ (AlgebraicClosure K) := IntermediateField.extendScalars hK₀N
  have hfinN : FiniteDimensional K₀ N := inferInstance
  have hnormN : Normal K₀ N := inferInstance
  have hdefN : ValuativeRel.IsDefectlessIn K₀ NE := by
    have hfinNE : FiniteDimensional K₀ NE := hfinN
    have hnormNE : Normal K₀ NE := hnormN
    exact isDefectlessIn_of_le_ramificationField (K := K) (L := AlgebraicClosure K) hK₀N hNK
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  let : Algebra E₁ N := RingHom.toAlgebra (IntermediateField.inclusion hE₁N).toRingHom
  have : IsScalarTower K₀ E₁ N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ValuativeRel.IsDefectlessIn.of_tower K₀ E₁ N hdefN

/-- **Kuhlmann, Lemma 7.29** (`[K₁ : K₀] = e * f`): for a henselian field `(K, v)` and any finite
subextension `K ≤ K₀ ≤ K₁ ≤ K^r`, `[K₁ : K₀] = ramificationIdx K₀ K₁ * inertiaDeg K₀ K₁`. -/
theorem finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01)
      (AlgebraicClosure K))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Module.finrank K₀ (IntermediateField.extendScalars h01) =
      ramificationIdx K₀ (IntermediateField.extendScalars h01) *
        inertiaDeg K₀ (IntermediateField.extendScalars h01) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure K))
  have : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
  have : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hK₀_hens : ValuativeRel.IsHenselian K₀ :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := K₀)
  have := ValuativeRel.IsHenselian.subsingleton_extensions (K := K₀) (L := E₁)
  have hdef := isDefectlessIn_of_le_absoluteRamificationField h01 hK₁
  have hiff :=
    ValuativeRel.isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K₀ E₁
  exact (hiff.mp hdef).symm

/-- **Kuhlmann, Lemma 7.29** (`Nat.Coprime e p`): for a henselian field `(K, v)` and any finite
subextension `K ≤ K₀ ≤ K₁ ≤ K^r`, `ramificationIdx K₀ K₁` is coprime to `ringExpChar 𝓀[K]`. -/
theorem coprime_ramificationIdx_of_le_absoluteRamificationField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteRamificationField K)
    [FiniteDimensional K₀ (IntermediateField.extendScalars h01)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h01)
      (AlgebraicClosure K))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Nat.Coprime (ramificationIdx K₀ (IntermediateField.extendScalars h01)) (ringExpChar 𝓀[K]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure K))
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hE₁L : ValuativeExtension E₁ (AlgebraicClosure K) := ValuativeExtension.of_comap E₁ _
  have hK₀L : ValuativeExtension K₀ (AlgebraicClosure K) := ValuativeExtension.of_comap K₀ _
  have hV_p' : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K]) (valueGroupQuotient K₀ E₁) := by
    let := ValuativeRel.absoluteRamificationFieldValuativeRel K
    have : ValuativeExtension (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) :=
      ValuativeExtension.of_comap _ _
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    let γ : (ValuativeRel.ValueGroupWithZero (AlgebraicClosure K))ˣ :=
      Units.map (mapValueGroupWithZero E₁ (AlgebraicClosure K)).toMonoidHom u
    have hγ_mem : γ ∈ valueGroupSubgroup (ValuativeRel.absoluteRamificationField K)
        (AlgebraicClosure K) := by
      obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (K := E₁)
        (u : ValuativeRel.ValueGroupWithZero E₁)
      have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact u.ne_zero hy.symm
      let yV : ValuativeRel.absoluteRamificationField K := ⟨y.1, hK₁ y.2⟩
      have hyV0 : yV ≠ 0 := fun h0 ↦
        hy0 (Subtype.ext (congrArg (fun z : ValuativeRel.absoluteRamificationField K ↦ z.1) h0))
      refine ⟨Units.mk0 (ValuativeRel.valuation _ yV) ((Valuation.ne_zero_iff _).mpr hyV0),
        Units.ext ?_⟩
      change mapValueGroupWithZero (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K)
        (ValuativeRel.valuation _ yV) = mapValueGroupWithZero E₁ (AlgebraicClosure K) u.1
      rw [mapValueGroupWithZero_valuation, ← hy, mapValueGroupWithZero_valuation]
      rfl
    rw [valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K] at hγ_mem
    obtain ⟨m, hm_pos, hm_cop, hm_mem⟩ := hγ_mem
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    obtain ⟨uK, huK⟩ := hm_mem
    have hKK₀ : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
    refine ⟨Units.map (mapValueGroupWithZero K K₀).toMonoidHom uK, ?_⟩
    apply Units.map_injective
      (f := (mapValueGroupWithZero E₁ (AlgebraicClosure K)).toMonoidHom)
      (mapValueGroupWithZero_strictMono (A := E₁) (B := AlgebraicClosure K)).injective
    apply Units.ext
    change mapValueGroupWithZero E₁ (AlgebraicClosure K)
      (mapValueGroupWithZero K₀ E₁ (mapValueGroupWithZero K K₀ uK.1)) =
      mapValueGroupWithZero E₁ (AlgebraicClosure K) ((u ^ m : _).1)
    have h1 : mapValueGroupWithZero E₁ (AlgebraicClosure K)
        (mapValueGroupWithZero K₀ E₁ (mapValueGroupWithZero K K₀ uK.1)) =
        mapValueGroupWithZero K (AlgebraicClosure K) uK.1 := by
      rw [show mapValueGroupWithZero E₁ (AlgebraicClosure K)
            (mapValueGroupWithZero K₀ E₁ (mapValueGroupWithZero K K₀ uK.1)) =
          mapValueGroupWithZero K₀ (AlgebraicClosure K) (mapValueGroupWithZero K K₀ uK.1) from
        congrArg (fun f : _ →*₀ _ ↦ f _)
          (mapValueGroupWithZero_comp (K := K₀) (F := E₁) (L := AlgebraicClosure K))]
      exact congrArg (fun f : _ →*₀ _ ↦ f _)
        (mapValueGroupWithZero_comp (K := K) (F := K₀) (L := AlgebraicClosure K))
    rw [h1]
    simpa [γ, map_pow] using congrArg Units.val huK
  have : Finite (valueGroupQuotient K₀ E₁) :=
    Nat.finite_of_card_ne_zero (ramificationIdx_ne_zero (K := K₀) (L := E₁))
  exact (ValuativeRel.isPPrimeGroup_iff_coprime_card.mp hV_p')

end Lemma729

end ValuativeExtension
