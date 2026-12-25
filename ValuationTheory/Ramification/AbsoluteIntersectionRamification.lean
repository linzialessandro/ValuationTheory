/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteIntersectionRamificationPGroup

/-!
# Intersection with the absolute ramification field (Kuhlmann, Lemma 7.32(b))

Let `(K, v)` be a henselian valued field with residue characteristic exponent
`p = ringExpChar 𝓀[K]`, absolute inertia field `K^i`, and absolute ramification field `K^r` inside
`AlgebraicClosure K`. For any algebraic extension `L : IntermediateField K (AlgebraicClosure K)`
(not necessarily normal, separable, or finite), writing `T₀ = L ⊓ K^i` and `V₀ = L ⊓ K^r`, this
file proves **Kuhlmann, Lemma 7.32(b)**:

* `ValuativeExtension.residueField_inf_absoluteRamificationField_surjective` and
  `ValuativeExtension.residueFieldInfAbsoluteInertiaEquivRamification` :
  `𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]` (arbitrary algebraic `L`).
* `isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional`
  (`vL / v(L ∩ K^r)` is a `p`-group for finite `L / K`).
* `ValuativeExtension.valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure` :
  `v(L ∩ K^r)` is the relative `p'`-divisible hull of `vK` in `vL` (arbitrary algebraic `L`).
* `ValuativeExtension.finrank_inf_absoluteRamificationField_over_inertia_eq` :
  for finite `L / K` with `e(L / K) = p ^ μ * e₀` and `Nat.Coprime e₀ p`,
  `[L ∩ K^r : L ∩ K^i] = e₀`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(b).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

open AbsoluteIntersection

section RamificationIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(b)** (`v(L ∩ K^r)` is the relative `p'`-divisible hull of `vK` in `vL`):
for any algebraic extension `L / K` of a henselian valued field, `valueGroupSubgroup (L ∩ K^r) L`
equals `pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L)`. -/
theorem valueGroupSubgroup_inf_absoluteRamificationField_eq_pPrimeDivisibleClosure
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K L := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField L
    letI : Algebra (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      RingHom.toAlgebra (IntermediateField.inclusion inf_le_left).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    valueGroupSubgroup (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) L =
      ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  have hV₀L : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    let := ValuativeRel.absoluteRamificationFieldValuativeRel K
    have : ValuativeExtension (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) :=
      ValuativeExtension.of_comap _ _
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := V₀) u.1
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
    let xKr : ValuativeRel.absoluteRamificationField K := ⟨x.1, x.2.2⟩
    have hxKr0 : xKr ≠ 0 := fun h0 ↦
      hx0 (Subtype.ext (congrArg (Subtype.val : ValuativeRel.absoluteRamificationField K → _) h0))
    let γKr : (ValuativeRel.ValueGroupWithZero (AlgebraicClosure K))ˣ :=
      Units.map (mapValueGroupWithZero L (AlgebraicClosure K)).toMonoidHom
        (Units.map (mapValueGroupWithZero V₀ L).toMonoidHom u)
    have hγ_mem : γKr ∈ valueGroupSubgroup (ValuativeRel.absoluteRamificationField K)
        (AlgebraicClosure K) := by
      refine ⟨Units.mk0 (ValuativeRel.valuation _ xKr) ((Valuation.ne_zero_iff _).mpr hxKr0),
        Units.ext ?_⟩
      change mapValueGroupWithZero (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K)
          (ValuativeRel.valuation _ xKr) =
        mapValueGroupWithZero L (AlgebraicClosure K) (mapValueGroupWithZero V₀ L u.1)
      rw [mapValueGroupWithZero_valuation, ← hx, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation]
      rfl
    rw [valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K] at hγ_mem
    obtain ⟨m, hm_pos, hm_cop, ⟨uK, huK⟩⟩ := hγ_mem
    refine ⟨m, hm_pos, hm_cop, ⟨uK, ?_⟩⟩
    apply Units.map_injective (f := (mapValueGroupWithZero L (AlgebraicClosure K)).toMonoidHom)
      (mapValueGroupWithZero_strictMono (A := L) (B := AlgebraicClosure K)).injective
    rw [map_pow]
    refine (Units.ext ?_).trans huK
    change mapValueGroupWithZero L (AlgebraicClosure K) (mapValueGroupWithZero K L uK.1) =
      mapValueGroupWithZero K (AlgebraicClosure K) uK.1
    exact congrArg (fun g : _ →*₀ _ ↦ g uK.1)
      (mapValueGroupWithZero_comp (K := K) (F := L) (L := AlgebraicClosure K))
  · rintro γ ⟨m, hm_pos, hm_cop, ⟨uK, huK⟩⟩
    obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective (K := L) γ.1
    have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact γ.ne_zero hx.symm
    let L₀ : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.adjoin K ({x.1} : Set (AlgebraicClosure K))
    have hL₀L : L₀ ≤ L := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2)
    have hfinL₀ : FiniteDimensional K L₀ :=
      IntermediateField.adjoin.finiteDimensional
        (Algebra.IsAlgebraic.isAlgebraic (R := K) x.1).isIntegral
    let V₀' : IntermediateField K (AlgebraicClosure K) :=
      L₀ ⊓ ValuativeRel.absoluteRamificationField K
    let := ValuativeRel.comap (algebraMap L₀ (AlgebraicClosure K))
    let := ValuativeRel.comap (algebraMap V₀' (AlgebraicClosure K))
    have hKL₀ : ValuativeExtension K L₀ := valuativeExtension_of_intermediateField L₀
    let : Algebra V₀' L₀ :=
      RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀' ≤ L₀)).toRingHom
    have hV₀'L₀ : ValuativeExtension V₀' L₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let : Algebra L₀ L := RingHom.toAlgebra (IntermediateField.inclusion hL₀L).toRingHom
    have : IsScalarTower K L₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hL₀L_ext : ValuativeExtension L₀ L :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let : Algebra V₀' V₀ := RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_inf_right _ hL₀L : V₀' ≤ V₀)).toRingHom
    have hV₀'V₀ : ValuativeExtension V₀' V₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    let x₀ : L₀ := ⟨x.1, IntermediateField.mem_adjoin_simple_self K x.1⟩
    have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (congrArg (Subtype.val : L₀ → _) h0))
    let γ₀ : (ValuativeRel.ValueGroupWithZero L₀)ˣ :=
      Units.mk0 (ValuativeRel.valuation L₀ x₀) ((Valuation.ne_zero_iff _).mpr hx₀0)
    have hγ₀_map : Units.map (mapValueGroupWithZero L₀ L).toMonoidHom γ₀ = γ := by
      apply Units.ext
      change mapValueGroupWithZero L₀ L (ValuativeRel.valuation L₀ x₀) = γ.1
      rw [mapValueGroupWithZero_valuation]
      exact hx
    have hp :=
      isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional L₀
    let q : (ValuativeRel.ValueGroupWithZero L₀)ˣ ⧸ valueGroupSubgroup V₀' L₀ :=
      QuotientGroup.mk γ₀
    obtain ⟨k, hk⟩ := hp q
    have hqm : q ^ m = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hKL₀_mem : γ₀ ^ m = Units.map (mapValueGroupWithZero K L₀).toMonoidHom uK := by
        apply Units.map_injective (f := (mapValueGroupWithZero L₀ L).toMonoidHom)
          (mapValueGroupWithZero_strictMono (A := L₀) (B := L)).injective
        rw [map_pow, hγ₀_map, ← huK]
        apply Units.ext
        change mapValueGroupWithZero K L uK.1 =
          mapValueGroupWithZero L₀ L (mapValueGroupWithZero K L₀ uK.1)
        exact (congrArg (fun g : _ →*₀ _ ↦ g uK.1)
          (mapValueGroupWithZero_comp (K := K) (F := L₀) (L := L))).symm
      have hKV₀' : ValuativeExtension K V₀' := valuativeExtension_of_intermediateField V₀'
      have : IsScalarTower K V₀' L₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
      refine ⟨Units.map (mapValueGroupWithZero K V₀').toMonoidHom uK, ?_⟩
      rw [hKL₀_mem]
      apply Units.ext
      change mapValueGroupWithZero V₀' L₀ (mapValueGroupWithZero K V₀' uK.1) =
        mapValueGroupWithZero K L₀ uK.1
      exact congrArg (fun g : _ →*₀ _ ↦ g uK.1)
        (mapValueGroupWithZero_comp (K := K) (F := V₀') (L := L₀))
    have hq1 : q = 1 := by
      have hcop_pow : Nat.Coprime m ((ringExpChar 𝓀[K]) ^ k) := hm_cop.pow_right k
      have hdvd1 : orderOf q ∣ m := orderOf_dvd_of_pow_eq_one hqm
      have hdvd2 : orderOf q ∣ (ringExpChar 𝓀[K]) ^ k := orderOf_dvd_of_pow_eq_one hk
      have hord1 : orderOf q = 1 := Nat.eq_one_of_dvd_coprimes hcop_pow hdvd1 hdvd2
      exact orderOf_eq_one_iff.mp hord1
    obtain ⟨v', hv'⟩ := (QuotientGroup.eq_one_iff γ₀).mp hq1
    refine ⟨Units.map (mapValueGroupWithZero V₀' V₀).toMonoidHom v', ?_⟩
    rw [← hγ₀_map, ← hv']
    apply Units.ext
    obtain ⟨b, hb⟩ := ValuativeRel.valuation_surjective (K := V₀') v'.1
    change mapValueGroupWithZero V₀ L (mapValueGroupWithZero V₀' V₀ v'.1) =
      mapValueGroupWithZero L₀ L (mapValueGroupWithZero V₀' L₀ v'.1)
    rw [← hb, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
    rfl

/-- **Kuhlmann, Lemma 7.32(b)** (`[L ∩ K^r : L ∩ K^i] = e₀`): for a finite extension `L / K` of a
henselian valued field with `e(L / K) = p ^ μ * e₀` and `Nat.Coprime e₀ p` (where
`p = ringExpChar 𝓀[K]`), we have `[L ∩ K^r : L ∩ K^i] = e₀`. -/
theorem finrank_inf_absoluteRamificationField_over_inertia_eq
    (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    {μ e₀ : ℕ}
    (he :
      letI := ValuativeRel.absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      haveI : ValuativeExtension K L := by
        have := ValuativeRel.absoluteValuativeExtension K
        exact valuativeExtension_of_intermediateField L
      ramificationIdx K L = (ringExpChar 𝓀[K]) ^ μ * e₀)
    (hcop : Nat.Coprime e₀ (ringExpChar 𝓀[K])) :
    Module.finrank
        (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars
          (inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))) =
      e₀ := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let V₀_T₀ := IntermediateField.extendScalars hT₀V₀
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀_T₀ (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKV₀ : ValuativeExtension K V₀ := valuativeExtension_of_intermediateField V₀
  have hT₀V₀_ext : ValuativeExtension T₀ V₀_T₀ := valuativeExtension_extendScalars hT₀V₀
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  have : IsScalarTower K T₀ V₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀' : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hfinV₀ : FiniteDimensional K V₀ := Module.Finite.left K V₀ L
  have hfin_V₀T₀ : FiniteDimensional T₀ V₀_T₀ := by
    let e : V₀ ≃ₐ[K] V₀_T₀ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    have : FiniteDimensional K V₀_T₀ := e.toLinearEquiv.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K T₀ V₀_T₀
  have h729 := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
    hT₀V₀ inf_le_right
  let eV : V₀_T₀ ≃+* V₀ :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvV : ∀ x y : V₀_T₀, eV x ≤ᵥ eV y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have he_V := @ramificationIdx_eq_of_ringEquiv T₀ V₀_T₀ T₀ V₀ _ _ _ _ _ _ _ _ _ _ hT₀V₀_ext
    hT₀V₀' (RingEquiv.refl T₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf_V := @inertiaDeg_eq_of_ringEquiv T₀ V₀_T₀ T₀ V₀ _ _ _ _ _ _ _ _ _ _ hT₀V₀_ext
    hT₀V₀' (RingEquiv.refl T₀) eV (fun _ _ ↦ Iff.rfl) hvV (fun _ ↦ rfl)
  have hf1 : inertiaDeg T₀ V₀ = 1 :=
    inertiaDeg_eq_one_of_surjective (residueField_inf_absoluteRamificationField_surjective L)
  have heT₀1 : ramificationIdx K T₀ = 1 :=
    ramificationIdx_eq_one_iff.mpr (mapValueGroupWithZero_inf_absoluteInertiaField_surjective L)
  have he_T₀V₀ : ramificationIdx T₀ V₀ = ramificationIdx K V₀ := by
    have hmul := ramificationIdx_mul_ramificationIdx (K := K) (F := T₀) (L := V₀)
    rw [heT₀1, one_mul] at hmul
    exact hmul
  have hp_V₀L :=
    isPGroup_valueGroupQuotient_over_inf_absoluteRamificationField_of_finiteDimensional L
  have : FiniteDimensional V₀ L := Module.Finite.of_restrictScalars_finite K V₀ L
  have : Finite ((ValuativeRel.ValueGroupWithZero L)ˣ ⧸ valueGroupSubgroup V₀ L) :=
    Nat.finite_of_card_ne_zero (ramificationIdx_ne_zero (K := V₀) (L := L))
  obtain ⟨k, hk⟩ := exists_natCard_eq_pow_of_isPGroup (R := 𝓀[K]) (ringExpChar 𝓀[K]) hp_V₀L
  have hcop_V₀ : Nat.Coprime (ramificationIdx K V₀) (ringExpChar 𝓀[K]) := by
    have h1 := coprime_ramificationIdx_of_le_absoluteRamificationField
      (K₀ := T₀) (K₁ := V₀) hT₀V₀ inf_le_right
    exact (he_T₀V₀ ▸ he_V ▸ h1)
  have hmul_L : ramificationIdx K V₀ * (ringExpChar 𝓀[K]) ^ k =
      (ringExpChar 𝓀[K]) ^ μ * e₀ := by
    have hmul := ramificationIdx_mul_ramificationIdx (K := K) (F := V₀) (L := L)
    rw [he] at hmul
    change ramificationIdx V₀ L = (ringExpChar 𝓀[K]) ^ k at hk
    rw [hk] at hmul
    exact hmul
  have hdvd1 : ramificationIdx K V₀ ∣ e₀ :=
    (hcop_V₀.pow_right μ).dvd_of_dvd_mul_left ⟨(ringExpChar 𝓀[K]) ^ k, hmul_L.symm⟩
  have hdvd2 : e₀ ∣ ramificationIdx K V₀ :=
    (hcop.pow_right k).dvd_of_dvd_mul_right ⟨(ringExpChar 𝓀[K]) ^ μ, by rw [hmul_L, mul_comm]⟩
  have he_V₀ : ramificationIdx K V₀ = e₀ := Nat.dvd_antisymm hdvd1 hdvd2
  exact h729.trans (by rw [he_V, hf_V, hf1, mul_one, he_T₀V₀, he_V₀])

end RamificationIntersection

end ValuativeExtension
