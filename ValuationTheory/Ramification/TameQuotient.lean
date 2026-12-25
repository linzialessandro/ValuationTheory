/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.TameCore
public import ValuationTheory.Ramification.InertiaField

/-!
# The tame quotient `V/T` (Kuhlmann, Theorem 7.19)

Let `(L/K, v)` be a normal algebraic extension of valued fields (arbitrary degree, rank, and
characteristic, separable or inseparable), with inertia field `T = inertiaField K`, ramification
field `V = ramificationField K`, and `p = ringExpChar 𝓀[K]`.

This file proves **Kuhlmann, Theorem 7.19** in full arbitrary degree:

* `ValuativeExtension.residueField_ramificationField_surjective` and
  `ValuativeExtension.residueFieldInertiaEquivRamification` : `𝓀[V] = 𝓀[T]` (the natural map
  `𝓀[T] → 𝓀[V]` is surjective, hence a ring isomorphism).
* `ValuativeExtension.isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField` and
  `ValuativeExtension.valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure` :
  `vV / vT` is a `p'`-group and `vV` is the relative `p'`-divisible closure of `vK` in `vL`.
* `ValuativeExtension.ramificationPairingVHom_surjective`,
  `ValuativeExtension.ramificationPairingVEquiv`, and
  `ValuativeExtension.inertiaQuotientRamificationEquivHom` :
  `G^i / G^r ≃* Gal(V/T) ≃* Hom(vV / vT, 𝓀[T]ˣ)`.
* `ValuativeExtension.gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient` :
  when `V/T` is finite, `Gal(V/T)` is (noncanonically) isomorphic to `vV / vT`.
* `ValuativeExtension.finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension` :
  for any finite intermediate extension `T ≤ K₀ ≤ K₁ ≤ V`, `[K₁ : K₀] = e(K₁/K₀)` and
  `f(K₁/K₀) = 1`.
* `ValuativeExtension.mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one` :
  for any subextension `T ≤ K' ≤ V`, `Gal(V/K')` corresponds to characters vanishing on `vK' / vT`.
-/

@[expose] public section

open scoped ValuativeRel

namespace ValuativeExtension

section Theorem719

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Theorem 7.19** (`𝓀[V] = 𝓀[T]`): the canonical residue-field homomorphism
`𝓀[T] → 𝓀[V]` is surjective (hence an isomorphism). -/
theorem residueField_ramificationField_surjective :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    Function.Surjective (algebraMap 𝓀[ValuativeRel.inertiaField K (L := L)]
      𝓀[IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))]) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  exact (tame_abelian_galois_properties (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp').1

/-- **Kuhlmann, Theorem 7.19** (`𝓀[T] ≃ 𝓀[V]`): canonical residue-field isomorphism between the
inertia field `T` and the ramification field `V`. -/
noncomputable def residueFieldInertiaEquivRamification :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    𝓀[ValuativeRel.inertiaField K (L := L)] ≃+*
      𝓀[IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))] :=
  letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  RingEquiv.ofBijective (algebraMap _ _)
    ⟨by exact RingHom.injective _,
      residueField_ramificationField_surjective (K := K) (L := L)⟩

/-- **Kuhlmann, Theorem 7.19** (`vV / vT` is a `p'`-group): every element of `vV / vT` has finite
order coprime to `p = ringExpChar 𝓀[K]`. -/
theorem isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K])
      (valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  have h := (tame_abelian_galois_properties (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp').2.1
  rwa [hcharT] at h

/-- **Kuhlmann, Theorem 7.19** (`vV` is the relative `p'`-divisible closure of `vK` in `vL`):
inside `(ValueGroupWithZero L)ˣ`, the image of `vV` equals
`pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L)`. -/
theorem valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.ramificationField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.ramificationField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    valueGroupSubgroup (ValuativeRel.ramificationField K (L := L)) L =
      ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K L) := by
  let T := ValuativeRel.inertiaField K (L := L)
  let V := ValuativeRel.ramificationField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap V L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTL : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have hVL : ValuativeExtension V L := ValuativeExtension.of_comap V L
  have hVTL : ValuativeExtension VT L := ValuativeExtension.of_comap VT L
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hKV : ValuativeExtension K V := valuativeExtension_of_intermediateField V
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hle : valueGroupSubgroup K L ≤ valueGroupSubgroup V L := by
    rintro _ ⟨u, rfl⟩
    refine ⟨Units.map (mapValueGroupWithZero K V).toMonoidHom u, Units.ext ?_⟩
    exact congrArg (fun f : _ →*₀ _ ↦ f u.1)
      (mapValueGroupWithZero_comp (K := K) (F := V) (L := L))
  have hT_eq_K : valueGroupSubgroup K L = valueGroupSubgroup T L := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      refine ⟨Units.map (mapValueGroupWithZero K T).toMonoidHom u, Units.ext ?_⟩
      exact congrArg (fun f : _ →*₀ _ ↦ f u.1)
        (mapValueGroupWithZero_comp (K := K) (F := T) (L := L))
    · rintro _ ⟨u, rfl⟩
      obtain ⟨c, hc⟩ := mapValueGroupWithZero_inertiaField_surjective (K := K) (L := L)
        (u : ValuativeRel.ValueGroupWithZero T)
      have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hc; exact u.ne_zero hc.symm
      refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
      change mapValueGroupWithZero K L c = mapValueGroupWithZero T L u
      rw [← hc]
      exact (congrArg (fun f : _ →*₀ _ ↦ f c)
        (mapValueGroupWithZero_comp (K := K) (F := T) (L := L))).symm
  have hvp' : ValuativeRel.IsPPrimeGroup (ringExpChar 𝓀[K])
      (valueGroupSubgroup V L ⧸ (valueGroupSubgroup K L).subgroupOf (valueGroupSubgroup V L)) := by
    have h1 :=
      isPPrimeGroup_valueGroupQuotient_ramificationField_over_inertiaField (K := K) (L := L)
    intro q
    obtain ⟨⟨_, ⟨uV, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy⟩ := ValuativeRel.valuation_surjective (K := V)
      (uV : ValuativeRel.ValueGroupWithZero V)
    have hy0 : y ≠ 0 := by rintro rfl; rw [map_zero] at hy; exact uV.ne_zero hy.symm
    let yVT : VT := ⟨y.1, y.2⟩
    have hyVT0 : yVT ≠ 0 := fun h0 ↦ hy0 (Subtype.ext (congrArg Subtype.val h0))
    let γVT : (ValuativeRel.ValueGroupWithZero VT)ˣ :=
      Units.mk0 (ValuativeRel.valuation VT yVT) ((Valuation.ne_zero_iff _).mpr hyVT0)
    obtain ⟨m, hm_pos, hm_cop, hm_pow⟩ := h1 (QuotientGroup.mk γVT)
    refine ⟨m, hm_pos, hm_cop, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hm_pow ⊢
    obtain ⟨uT, huT⟩ := hm_pow
    change (Units.map (mapValueGroupWithZero V L).toMonoidHom uV) ^ m ∈ valueGroupSubgroup K L
    rw [hT_eq_K]
    refine ⟨uT, Units.ext ?_⟩
    have h2 := congrArg (fun z : (ValuativeRel.ValueGroupWithZero VT)ˣ ↦
      mapValueGroupWithZero VT L (z : ValuativeRel.ValueGroupWithZero VT)) huT
    change mapValueGroupWithZero VT L (mapValueGroupWithZero T VT uT.1) =
      mapValueGroupWithZero VT L ((ValuativeRel.valuation VT yVT) ^ m) at h2
    have hcomp : mapValueGroupWithZero VT L (mapValueGroupWithZero T VT uT.1) =
        mapValueGroupWithZero T L uT.1 :=
      congrArg (fun f : _ →*₀ _ ↦ f uT.1) (mapValueGroupWithZero_comp (K := T) (F := VT) (L := L))
    rw [hcomp, map_pow, mapValueGroupWithZero_valuation (A := VT) (B := L)] at h2
    have h3 : (ValuativeRel.valuation L yVT.1) ^ m =
        (mapValueGroupWithZero V L uV.1) ^ m := by
      rw [← hy, mapValueGroupWithZero_valuation]
      rfl
    simpa [h3] using h2
  exact ValuativeRel.eq_pPrimeDivisibleClosure_of_isPPrimeGroup_of_isPGroup hle hvp'
    (isPGroup_valueGroupQuotient_ramificationField (K := K) (L := L))

omit [ValuativeRel K] [ValuativeExtension K L] in
private theorem ramificationPairingVHom_apply_eq :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    ∀ (σ : IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))),
      ramificationPairingVHom (K := K) (L := L) σ =
      inertiaPairingHom _ _ ⟨σ, mem_inertiaGroup_of_eq_top
        (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) σ⟩ :=
  fun _ ↦ rfl

private theorem inertiaPairingHom_ramificationField_surjective :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    Function.Surjective (fun σ : IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ↦
      inertiaPairingHom _ _ ⟨σ, mem_inertiaGroup_of_eq_top
        (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) σ⟩) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  exact (tame_abelian_galois_properties (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp').2.2

/-- **Kuhlmann, Theorem 7.19** (surjectivity of (7.14)): `ramificationPairingVHom` is surjective in
arbitrary degree. -/
theorem ramificationPairingVHom_surjective :
    Function.Surjective (ramificationPairingVHom (K := K) (L := L)) := fun χ ↦ by
  obtain ⟨σ, hσ⟩ := inertiaPairingHom_ramificationField_surjective (K := K) (L := L) χ
  exact ⟨σ, (ramificationPairingVHom_apply_eq (K := K) (L := L) σ).trans hσ⟩

/-- **Kuhlmann, Theorem 7.19** (`Gal(V/T) ≃* Hom(vV/vT, 𝓀[T]ˣ)`): the pairing induces a group
isomorphism from `Gal(V/T)` onto the character group `Hom(vV / vT, 𝓀[T]ˣ)`. -/
noncomputable def ramificationPairingVEquiv :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) ≃*
      (valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
        (𝓀[ValuativeRel.inertiaField K (L := L)])ˣ) :=
  letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
  letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
  haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
    (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
    valuativeExtension_extendScalars _
  let e1 := MulEquiv.ofBijective (ramificationPairingVHom (K := K) (L := L))
    ⟨ramificationPairingVHom_injective (K := K) (L := L),
      ramificationPairingVHom_surjective (K := K) (L := L)⟩
  let eRes := residueFieldInertiaEquivRamification (K := K) (L := L)
  let e2 : (valueGroupQuotient _ _ →* 𝓀[_]ˣ) ≃* (valueGroupQuotient _ _ →* 𝓀[_]ˣ) :=
    { toFun := fun χ ↦ (Units.map eRes.symm.toRingHom.toMonoidHom).comp χ
      invFun := fun χ ↦ (Units.map eRes.toRingHom.toMonoidHom).comp χ
      left_inv := fun χ ↦ MonoidHom.ext fun q ↦ Units.ext (by simp)
      right_inv := fun χ ↦ MonoidHom.ext fun q ↦ Units.ext (by simp)
      map_mul' := fun _ _ ↦ MonoidHom.ext fun _ ↦ by simp }
  e1.trans e2

/-- **Kuhlmann, Theorem 7.19** (`G^i / G^r ≃* Hom(vV/vT, 𝓀[T]ˣ)`). -/
noncomputable def inertiaQuotientRamificationEquivHom :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    (ValuativeRel.inertiaGroup K (L := L) ⧸
      (ValuativeRel.ramificationGroup K (L := L)).subgroupOf
        (ValuativeRel.inertiaGroup K (L := L))) ≃*
      (valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) →*
        (𝓀[ValuativeRel.inertiaField K (L := L)])ˣ) :=
  (inertiaQuotientRamificationEquivGal (K := K) (L := L)).trans
    (ramificationPairingVEquiv (K := K) (L := L))

/-- **Kuhlmann, Theorem 7.19** (finite case): when `V/T` is finite, `Gal(V/T)` is (noncanonically)
isomorphic to `vV / vT`. -/
theorem gal_ramificationField_over_inertiaField_mulEquiv_valueGroupQuotient
    [FiniteDimensional (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))] :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    Nonempty ((IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) ≃*
      valueGroupQuotient (ValuativeRel.inertiaField K (L := L))
        (IntermediateField.extendScalars
          (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L)))) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hcop : Nat.Coprime (Module.finrank T VT) (ringExpChar 𝓀[T]) := by
    rw [hcharT, ← IsGalois.card_aut_eq_finrank T VT]
    have : DiscreteTopology (VT ≃ₐ[T] VT) := Finite.instDiscreteTopology
    exact ValuativeRel.isProPPrimeGroup_iff_coprime_card.mp
      (isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L))
  exact (tame_finite_galois_core (F := T) (E := VT)
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hcop).2.2.2.2

/-- **Kuhlmann, Theorem 7.19** (`[K₁ : K₀] = (vK₁ : vK₀)` and `f(K₁/K₀) = 1`): for any finite
extension `T ≤ K₀ ≤ K₁ ≤ V`, `[K₁ : K₀] = ramificationIdx K₀ K₁` and `inertiaDeg K₀ K₁ = 1`. -/
theorem finrank_eq_ramificationIdx_and_inertiaDeg_eq_one_of_subextension
    (K₀ : IntermediateField (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    (K₁ : IntermediateField K₀
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    [FiniteDimensional K₀ K₁] :
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    letI := ValuativeRel.comap (algebraMap K₀ (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    letI := ValuativeRel.comap (algebraMap K₁ (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      ValuativeExtension.of_comap _ _
    haveI : ValuativeExtension K₀ K₁ := valuativeExtension_of_intermediateField K₁
    Module.finrank K₀ K₁ = ramificationIdx K₀ K₁ ∧ inertiaDeg K₀ K₁ = 1 := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  exact tame_abelian_intermediate_finrank_eq_ramificationIdx (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp' K₀ K₁

/-- **Kuhlmann, Theorem 7.19** (subextension correspondence): for any subextension `T ≤ K' ≤ V`
and `σ ∈ Gal(V/T)`, `σ` fixes `K'` if and only if its character `ramificationPairingVHom σ`
vanishes on the image of `vK'` in `vV / vT`. -/
theorem mem_fixingSubgroup_iff_ramificationPairingVHom_eq_one
    (K' : IntermediateField (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    (σ : IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
      ≃ₐ[ValuativeRel.inertiaField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) L)
    letI := ValuativeRel.comap (algebraMap K' (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))))
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L))
      (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      valuativeExtension_extendScalars _
    haveI : ValuativeExtension K' (IntermediateField.extendScalars
      (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))) :=
      ValuativeExtension.of_comap _ _
    σ ∈ K'.fixingSubgroup ↔
      ∀ γ ∈ valueGroupSubgroup K' (IntermediateField.extendScalars
        (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))),
        ramificationPairingVHom (K := K) (L := L) σ (QuotientGroup.mk γ) = 1 := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let VT := IntermediateField.extendScalars
    (ValuativeRel.inertiaField_le_ramificationField (K := K) (L := L))
  have hgalTV : IsGalois T VT := ValuationSubring.isGalois_ramificationField_over_inertiaField B
  let := ValuativeRel.comap (algebraMap T L)
  let := ValuativeRel.comap (algebraMap VT L)
  have hTVT : ValuativeExtension T VT := valuativeExtension_extendScalars _
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hcharT : ringExpChar 𝓀[T] = ringExpChar 𝓀[K] := by
    have : ExpChar 𝓀[T] (ringExpChar 𝓀[K]) :=
      expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[T]).injective (ringExpChar 𝓀[K])
    exact ringExpChar.eq 𝓀[T] (ringExpChar 𝓀[K])
  have hp' : ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[T]) (VT ≃ₐ[T] VT) := by
    rw [hcharT]
    exact isProPPrimeGroup_gal_ramificationField_over_inertiaField (K := K) (L := L)
  have h := tame_abelian_mem_fixingSubgroup_iff (F := T) (E := VT)
    (isMulCommutative_gal_ramificationField_over_inertiaField (K := K) (L := L))
    (inertiaGroup_ramificationField_over_inertiaField_eq_top (K := K) (L := L)) hp' K' σ
  rw [ramificationPairingVHom_apply_eq (K := K) (L := L) σ]
  exact h

end Theorem719

end ValuativeExtension
