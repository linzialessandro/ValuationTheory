/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteIntersectionInertia

/-!
# Intersection with the absolute ramification field, part 1 (Kuhlmann, Lemma 7.32(b))

Let `(K, v)` be a henselian valued field, `L : IntermediateField K (AlgebraicClosure K)` an
algebraic extension, `K^i` and `K^r` the absolute inertia and ramification fields. This file
contains the internal transport lemmas (namespace `ValuativeExtension.AbsoluteIntersection`) and
the residue-field part of **Kuhlmann, Lemma 7.32(b)**:

* `ValuativeExtension.residueField_inf_absoluteRamificationField_surjective` and
  `ValuativeExtension.residueFieldInfAbsoluteInertiaEquivRamification` :
  `𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]` (arbitrary algebraic `L`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(b).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

section PrivateHelpers

namespace AbsoluteIntersection

/-- If `algebraMap 𝓀[A] 𝓀[B]` is surjective, then `inertiaDeg A B = 1`. -/
theorem inertiaDeg_eq_one_of_surjective {A B : Type*} [Field A] [Field B] [Algebra A B]
    [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B]
    (hsurj : Function.Surjective (algebraMap 𝓀[A] 𝓀[B])) :
    inertiaDeg A B = 1 := by
  rw [ValuativeExtension.inertiaDeg]
  exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[A] 𝓀[B])
    ⟨(algebraMap 𝓀[A] 𝓀[B]).injective, hsurj⟩).symm.finrank_eq.trans (Module.finrank_self 𝓀[A])

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- If `G` is a finite `p`-group for an exponential characteristic `p`, then `Nat.card G = p ^ k`
for some `k : ℕ`. -/
theorem exists_natCard_eq_pow_of_isPGroup {R G : Type*} [CommRing R] [Group G] [Finite G]
    (p : ℕ) [ExpChar R p] (hp : IsPGroup p G) : ∃ k : ℕ, Nat.card G = p ^ k := by
  rcases expChar_is_prime_or_one R p with hprime | h1
  · have : Fact p.Prime := ⟨hprime⟩
    exact IsPGroup.iff_card.mp hp
  · subst h1
    refine ⟨0, ?_⟩
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    have : Subsingleton G := ⟨fun a b ↦ by
      obtain ⟨k, hk⟩ := hp (a * b⁻¹)
      rw [one_pow, pow_one, mul_inv_eq_one] at hk
      exact hk⟩
    exact ⟨inferInstance, inferInstance⟩

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- If `Nat.card G = p ^ k` for an exponential characteristic `p`, then `IsPGroup p G`. -/
theorem isPGroup_of_natCard_eq_pow {R G : Type*} [CommRing R] [Group G]
    (p : ℕ) [ExpChar R p] {k : ℕ} (hcard : Nat.card G = p ^ k) : IsPGroup p G := by
  rcases expChar_is_prime_or_one R p with hprime | h1
  · have : Fact p.Prime := ⟨hprime⟩
    exact IsPGroup.of_card hcard
  · subst h1
    rw [one_pow] at hcard
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    exact IsPGroup.of_subsingleton 1 G

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- If `algebraMap A B` is both separable and purely inseparable, it is surjective. -/
theorem surjective_of_isSeparable_of_isPurelyInseparable {A B : Type*}
    [Field A] [Field B] [Algebra A B] [Algebra.IsSeparable A B] [IsPurelyInseparable A B] :
    Function.Surjective (algebraMap A B) := by
  intro x
  have hx : x ∈ (⊥ : IntermediateField A B) := by
    rw [← separableClosure.eq_bot_iff.mpr inferInstance, mem_separableClosure_iff]
    exact Algebra.IsSeparable.isSeparable A x
  exact IntermediateField.mem_bot.mp hx

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Inertia degree comparison along commuting valuation-preserving ring equivalences. -/
theorem inertiaDeg_eq_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    inertiaDeg A B = inertiaDeg A' B' := by
  let eOA : 𝒪[A] ≃+* 𝒪[A'] :=
    { toFun := fun x ↦ ⟨eA x.1, by
        change ValuativeRel.valuation A' (eA x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A'), ← (ValuativeRel.valuation A').vle_iff_le,
          ← map_one eA, hvA, (ValuativeRel.valuation A).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eA.symm x.1, by
        change ValuativeRel.valuation A (eA.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← hvA, map_one, eA.apply_symm_apply, (ValuativeRel.valuation A').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eA.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eA.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eA _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eA _ _) }
  let eOB : 𝒪[B] ≃+* 𝒪[B'] :=
    { toFun := fun x ↦ ⟨eB x.1, by
        change ValuativeRel.valuation B' (eB x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B'), ← (ValuativeRel.valuation B').vle_iff_le,
          ← map_one eB, hvB, (ValuativeRel.valuation B).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨eB.symm x.1, by
        change ValuativeRel.valuation B (eB.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation B), ← (ValuativeRel.valuation B).vle_iff_le,
          ← hvB, map_one, eB.apply_symm_apply, (ValuativeRel.valuation B').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (eB.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (eB.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eB _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eB _ _) }
  have : IsLocalHom eOA.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eOA.symm.toRingHom⟩
  have : IsLocalHom eOB.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eOB.symm.toRingHom⟩
  refine Algebra.finrank_eq_of_equiv_equiv
    (IsLocalRing.ResidueField.mapEquiv eOA) (IsLocalRing.ResidueField.mapEquiv eOB) ?_
  ext ζ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
  change algebraMap 𝓀[A'] 𝓀[B']
      (IsLocalRing.ResidueField.map eOA.toRingHom (IsLocalRing.residue 𝒪[A] a)) =
    IsLocalRing.ResidueField.map eOB.toRingHom
      (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] a))
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue]
  congr 1
  exact Subtype.ext (hcomm a.1).symm

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Value-group quotient comparison along commuting valuation-preserving ring equivalences. -/
theorem ramificationIdx_eq_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    ramificationIdx A B = ramificationIdx A' B' := by
  let : Algebra A A' := eA.toRingHom.toAlgebra
  let : Algebra B B' := eB.toRingHom.toAlgebra
  have hAA' : ValuativeExtension A A' := ⟨fun x y ↦ hvA x y⟩
  have hBB' : ValuativeExtension B B' := ⟨fun x y ↦ hvB x y⟩
  have hsurjA : Function.Surjective (mapValueGroupWithZero A A') := by
    intro γ
    obtain ⟨x', hx'⟩ := ValuativeRel.valuation_surjective (K := A') γ
    refine ⟨ValuativeRel.valuation A (eA.symm x'), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change ValuativeRel.valuation A' (eA (eA.symm x')) = γ
    rw [eA.apply_symm_apply, hx']
  have hsurjB : Function.Surjective (mapValueGroupWithZero B B') := by
    intro γ
    obtain ⟨x', hx'⟩ := ValuativeRel.valuation_surjective (K := B') γ
    refine ⟨ValuativeRel.valuation B (eB.symm x'), ?_⟩
    rw [mapValueGroupWithZero_valuation]
    change ValuativeRel.valuation B' (eB (eB.symm x')) = γ
    rw [eB.apply_symm_apply, hx']
  let fB : (ValuativeRel.ValueGroupWithZero B)ˣ ≃* (ValuativeRel.ValueGroupWithZero B')ˣ :=
    MulEquiv.ofBijective (Units.map (mapValueGroupWithZero B B').toMonoidHom)
      ⟨Units.map_injective (mapValueGroupWithZero_strictMono (A := B) (B := B')).injective,
       fun u' ↦ by
         obtain ⟨γ, hγ⟩ := hsurjB u'.1
         have hγ0 : γ ≠ 0 := by rintro rfl; rw [map_zero] at hγ; exact u'.ne_zero hγ.symm
         exact ⟨Units.mk0 γ hγ0, Units.ext hγ⟩⟩
  have hmap_sub : (valueGroupSubgroup A B).map fB.toMonoidHom = valueGroupSubgroup A' B' := by
    ext u'
    simp only [Subgroup.mem_map, valueGroupSubgroup, MonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨uA, rfl⟩, rfl⟩
      refine ⟨Units.map (mapValueGroupWithZero A A').toMonoidHom uA, Units.ext ?_⟩
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := A) uA.1
      change mapValueGroupWithZero A' B' (mapValueGroupWithZero A A' uA.1) =
        mapValueGroupWithZero B B' (mapValueGroupWithZero A B uA.1)
      rw [← ha, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation B') (hcomm a).symm
    · rintro ⟨uA', rfl⟩
      obtain ⟨γA, hγA⟩ := hsurjA uA'.1
      have hγA0 : γA ≠ 0 := by rintro rfl; rw [map_zero] at hγA; exact uA'.ne_zero hγA.symm
      let uA : (ValuativeRel.ValueGroupWithZero A)ˣ := Units.mk0 γA hγA0
      refine ⟨Units.map (mapValueGroupWithZero A B).toMonoidHom uA, ⟨uA, rfl⟩, Units.ext ?_⟩
      obtain ⟨a, ha⟩ := ValuativeRel.valuation_surjective (K := A) γA
      have huA : uA.1 = ValuativeRel.valuation A a := ha.symm
      change mapValueGroupWithZero B B' (mapValueGroupWithZero A B uA.1) =
        mapValueGroupWithZero A' B' uA'.1
      rw [huA, ← hγA, ← ha, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
      exact congrArg (ValuativeRel.valuation B') (hcomm a)
  exact Nat.card_congr
    (QuotientGroup.congr (valueGroupSubgroup A B) (valueGroupSubgroup A' B') fB hmap_sub).toEquiv

end AbsoluteIntersection

open AbsoluteIntersection

end PrivateHelpers

section RamificationIntersection

open AbsoluteIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(b)** (`𝓀[L ∩ K^r] = 𝓀[L ∩ K^i]`): for any algebraic extension `L / K`
of a henselian valued field, the canonical map `𝓀[L ∩ K^i] → 𝓀[L ∩ K^r]` is surjective. -/
theorem residueField_inf_absoluteRamificationField_surjective
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      RingHom.toAlgebra (IntermediateField.inclusion
        (inf_le_inf_left L
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Function.Surjective (algebraMap
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let V₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteRamificationField K
  have hT₀V₀ : T₀ ≤ V₀ :=
    inf_le_inf_left L (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap V₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  let Kr := IntermediateField.extendScalars
    (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)
  let := ValuativeRel.comap (algebraMap Kr (AlgebraicClosure K))
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKV₀ : ValuativeExtension K V₀ := valuativeExtension_of_intermediateField V₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  have hKiKr : ValuativeExtension (ValuativeRel.absoluteInertiaField K) Kr :=
    valuativeExtension_extendScalars _
  have hKKr : ValuativeExtension K Kr :=
    ValuativeExtension.comp (K := K) (F := ValuativeRel.absoluteInertiaField K) (L := Kr)
  let : Algebra T₀ V₀ := RingHom.toAlgebra (IntermediateField.inclusion hT₀V₀).toRingHom
  let : Algebra T₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : T₀ ≤ L)).toRingHom
  let : Algebra V₀ L :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_left : V₀ ≤ L)).toRingHom
  let : Algebra V₀ Kr :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : V₀ ≤ _)).toRingHom
  have : IsScalarTower K T₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T₀ V₀ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K V₀ Kr := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀V₀_ext : ValuativeExtension T₀ V₀ :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hT₀L_ext : ValuativeExtension T₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀L_ext : ValuativeExtension V₀ L :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hV₀Kr_ext : ValuativeExtension V₀ Kr :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  intro α
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  have hα_sep_Kr : IsSeparable 𝓀[K] (algebraMap 𝓀[V₀] 𝓀[Kr] α) := by
    obtain ⟨γ, hγ⟩ := residueField_absoluteRamificationField_surjective K (algebraMap 𝓀[V₀] 𝓀[Kr] α)
    rw [← hγ]
    have h1 := hsep_Ki.isSeparable 𝓀[K] γ
    rwa [IsSeparable, ← minpoly.algHom_eq
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[Kr])
      (algebraMap 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[Kr]).injective] at h1
  have hα_sep : IsSeparable 𝓀[K] α := by
    change IsSeparable 𝓀[K] ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[Kr]) α) at hα_sep_Kr
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[Kr])
      (algebraMap 𝓀[V₀] 𝓀[Kr]).injective] at hα_sep_Kr
  have hαL_sep : algebraMap 𝓀[V₀] 𝓀[L] α ∈ separableClosure 𝓀[K] 𝓀[L] := by
    rw [mem_separableClosure_iff]
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[V₀] 𝓀[L])
      (algebraMap 𝓀[V₀] 𝓀[L]).injective] at hα_sep
  rw [← fieldRange_residueField_inf_absoluteInertiaField_eq_separableClosure L] at hαL_sep
  obtain ⟨β, hβ⟩ := hαL_sep
  refine ⟨β, (algebraMap 𝓀[V₀] 𝓀[L]).injective ?_⟩
  rw [← IsScalarTower.algebraMap_apply 𝓀[T₀] 𝓀[V₀] 𝓀[L]]
  exact hβ

/-- **Kuhlmann, Lemma 7.32(b)** (`𝓀[L ∩ K^i] ≃+* 𝓀[L ∩ K^r]`): canonical residue-field isomorphism
between `L ∩ K^i` and `L ∩ K^r` for any algebraic extension `L / K` of a henselian valued field. -/
noncomputable def residueFieldInfAbsoluteInertiaEquivRamification
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      RingHom.toAlgebra (IntermediateField.inclusion
        (inf_le_inf_left L
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
    haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K))
        (L ⊓ ValuativeRel.absoluteRamificationField K :
          IntermediateField K (AlgebraicClosure K)) :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))] ≃+*
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))] :=
  letI := ValuativeRel.absoluteValuativeRel K
  letI := ValuativeRel.comap
    (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
  letI := ValuativeRel.comap
    (algebraMap (L ⊓ ValuativeRel.absoluteRamificationField K :
      IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
  letI : Algebra (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K))
      (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_inf_left L
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))).toRingHom
  haveI : ValuativeExtension (L ⊓ ValuativeRel.absoluteInertiaField K :
      IntermediateField K (AlgebraicClosure K))
      (L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K)) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  RingEquiv.ofBijective
    (algebraMap
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[(L ⊓ ValuativeRel.absoluteRamificationField K :
        IntermediateField K (AlgebraicClosure K))])
    ⟨RingHom.injective _, residueField_inf_absoluteRamificationField_surjective L⟩

end RamificationIntersection

end ValuativeExtension
