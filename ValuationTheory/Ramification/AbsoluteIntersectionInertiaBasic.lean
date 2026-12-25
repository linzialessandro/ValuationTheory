/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteIntersectionHelpers
public import Mathlib.FieldTheory.SeparableDegree

/-!
# Intersection with the absolute inertia field, part 1 (Kuhlmann, Lemma 7.32(a))

First half of the proof of **Kuhlmann, Lemma 7.32(a)** for an algebraic extension `L` of a
henselian valued field `(K, v)`, with `K^i` the absolute inertia field. It contains the internal
transport lemmas (namespace `ValuativeExtension.AbsoluteIntersection`) and two statements; the
rest is in `AbsoluteIntersectionInertia`.

* `ValuativeExtension.mapValueGroupWithZero_inf_absoluteInertiaField_surjective` :
  `v(L ∩ K^i) = vK` (arbitrary algebraic `L`).
* `ValuativeExtension.isSeparable_residueField_inf_absoluteInertiaField` :
  `𝓀[L ∩ K^i] / 𝓀[K]` is separable (arbitrary algebraic `L`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32(a).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeExtension

section PrivateHelpers

/-- Subextension of a purely inseparable extension is purely inseparable. -/
private theorem isPurelyInseparable_left {A B C : Type*} [Field A] [Field B] [Field C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (h : IsPurelyInseparable A C) : IsPurelyInseparable A B := by
  rw [isPurelyInseparable_iff_pow_mem A (ringExpChar A)]
  intro x
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem A (ringExpChar A)).mp h (algebraMap B C x)
  refine ⟨n, a, (algebraMap B C).injective ?_⟩
  rw [map_pow, ← IsScalarTower.algebraMap_apply A B C, ha]

namespace AbsoluteIntersection

/-- Diamond criterion for pure inseparability via `Field.finSepDegree`. -/
theorem isPurelyInseparable_of_finSepDegree_diamond
    {k₀ k₁ k₂ k₃ : Type*} [Field k₀] [Field k₁] [Field k₂] [Field k₃]
    [Algebra k₀ k₁] [Algebra k₀ k₂] [Algebra k₀ k₃] [Algebra k₁ k₃] [Algebra k₂ k₃]
    [IsScalarTower k₀ k₁ k₃] [IsScalarTower k₀ k₂ k₃]
    [FiniteDimensional k₀ k₁] [FiniteDimensional k₀ k₂] [FiniteDimensional k₀ k₃]
    [Algebra.IsSeparable k₀ k₁]
    (h13 : Field.finSepDegree k₁ k₃ = 1)
    (h23 : Field.finSepDegree k₂ k₃ = Module.finrank k₀ k₁) :
    IsPurelyInseparable k₀ k₂ := by
  have : FiniteDimensional k₁ k₃ := Module.Finite.of_restrictScalars_finite k₀ k₁ k₃
  have : FiniteDimensional k₂ k₃ := Module.Finite.of_restrictScalars_finite k₀ k₂ k₃
  have : Algebra.IsAlgebraic k₁ k₃ := Algebra.IsAlgebraic.of_finite k₁ k₃
  have : Algebra.IsAlgebraic k₂ k₃ := Algebra.IsAlgebraic.of_finite k₂ k₃
  have hmul1 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k₀ k₁ k₃
  have hmul2 := Field.finSepDegree_mul_finSepDegree_of_isAlgebraic k₀ k₂ k₃
  rw [Field.finSepDegree_eq_finrank_of_isSeparable k₀ k₁, h13, mul_one] at hmul1
  rw [h23] at hmul2
  have hpos : 0 < Module.finrank k₀ k₁ := Module.finrank_pos
  have h1 : Field.finSepDegree k₀ k₂ = 1 :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [hmul2, ← hmul1, one_mul])
  exact (isPurelyInseparable_iff_finSepDegree_eq_one k₀ k₂).mpr h1

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Transporting `IsPurelyInseparable` along commuting ring equivalences. -/
theorem isPurelyInseparable_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : (algebraMap A' B').comp eA.toRingHom = eB.toRingHom.comp (algebraMap A B))
    (hpi : IsPurelyInseparable A B) : IsPurelyInseparable A' B' := by
  have hp : ringExpChar A' = ringExpChar A := by
    have : ExpChar A' (ringExpChar A) :=
      expChar_of_injective_ringHom (f := eA.toRingHom) eA.injective (ringExpChar A)
    exact ringExpChar.eq A' (ringExpChar A)
  rw [isPurelyInseparable_iff_pow_mem A' (ringExpChar A')]
  intro x
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem A (ringExpChar A)).mp hpi (eB.symm x)
  refine ⟨n, eA a, ?_⟩
  have h1 : algebraMap A' B' (eA a) = eB (algebraMap A B a) := RingHom.congr_fun hcomm a
  rw [hp, h1, ha, map_pow, eB.apply_symm_apply]

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Transporting `Algebra.IsSeparable` along commuting ring equivalences. -/
theorem isSeparable_of_ringEquiv {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : (algebraMap A' B').comp eA.toRingHom = eB.toRingHom.comp (algebraMap A B))
    (hsep : Algebra.IsSeparable A B) : Algebra.IsSeparable A' B' := by
  refine ⟨fun x ↦ ?_⟩
  have hx := hsep.isSeparable A (eB.symm x)
  have hmap : ((minpoly A (eB.symm x)).map eA.toRingHom).Separable := Polynomial.Separable.map hx
  have hdvd : minpoly A' x ∣ (minpoly A (eB.symm x)).map eA.toRingHom := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomm]
    have h0 : Polynomial.eval₂ (eB.toRingHom.comp (algebraMap A B)) (eB.toRingHom (eB.symm x))
        (minpoly A (eB.symm x)) = 0 := by
      rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    simpa [RingEquiv.apply_symm_apply] using h0
  exact hmap.of_dvd hdvd

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Residue-field equivalence induced by a valuation-preserving ring equivalence. -/
noncomputable def residueFieldEquivOfRingEquiv {A A' : Type*}
    [Field A] [Field A'] [ValuativeRel A] [ValuativeRel A']
    (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) : 𝓀[A] ≃+* 𝓀[A'] := by
  let eO : 𝒪[A] ≃+* 𝒪[A'] :=
    { toFun := fun x ↦ ⟨e x.1, by
        change ValuativeRel.valuation A' (e x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A'), ← (ValuativeRel.valuation A').vle_iff_le,
          ← map_one e, hv, (ValuativeRel.valuation A).vle_iff_le, map_one]
        exact x.2⟩
      invFun := fun x ↦ ⟨e.symm x.1, by
        change ValuativeRel.valuation A (e.symm x.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation A), ← (ValuativeRel.valuation A).vle_iff_le,
          ← hv, map_one, e.apply_symm_apply, (ValuativeRel.valuation A').vle_iff_le, map_one]
        exact x.2⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  have : IsLocalHom eO.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eO.symm.toRingHom⟩
  exact IsLocalRing.ResidueField.mapEquiv eO

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

theorem residueFieldEquivOfRingEquiv_comp {A B A' B' : Type*}
    [Field A] [Field B] [Field A'] [Field B'] [Algebra A B] [Algebra A' B']
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel A'] [ValuativeRel B']
    [ValuativeExtension A B] [ValuativeExtension A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y) (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    (algebraMap 𝓀[A'] 𝓀[B']).comp (residueFieldEquivOfRingEquiv eA hvA).toRingHom =
      (residueFieldEquivOfRingEquiv eB hvB).toRingHom.comp (algebraMap 𝓀[A] 𝓀[B]) := by
  ext ζ
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective ζ
  change algebraMap 𝓀[A'] 𝓀[B']
      (IsLocalRing.ResidueField.map _ (IsLocalRing.residue 𝒪[A] a)) =
    IsLocalRing.ResidueField.map _ (algebraMap 𝓀[A] 𝓀[B] (IsLocalRing.residue 𝒪[A] a))
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.algebraMap_residue,
    IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.map_residue]
  congr 1
  exact Subtype.ext (hcomm a.1).symm

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- For a henselian base `F`, a normal extension `Ω / F`, and any finite intermediate field
`E ≤ inertiaField F Ω`, we have `[E : F] = inertiaDeg F E` and `𝓀[E] / 𝓀[F]` is separable. -/
theorem finrank_eq_inertiaDeg_and_isSeparable_of_le_inertiaField_base
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    [ValuativeRel F] [ValuativeRel Ω] [ValuativeExtension F Ω] [ValuativeRel.IsHenselian F]
    (E : IntermediateField F Ω) [FiniteDimensional F E]
    (hE : E ≤ ValuativeRel.inertiaField F (L := Ω)) :
    letI := ValuativeRel.comap (algebraMap E Ω)
    haveI : ValuativeExtension F E := valuativeExtension_of_intermediateField E
    Module.finrank F E = inertiaDeg F E ∧ Algebra.IsSeparable 𝓀[F] 𝓀[E] := by
  let := ValuativeRel.comap (algebraMap E Ω)
  have hFE : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  constructor
  · have hZ : ValuativeRel.decompositionField F (L := Ω) ≤ (⊥ : IntermediateField F Ω) := by
      rw [ValuativeRel.decompositionField_eq_bot_of_isHenselian]
    let Ebot := IntermediateField.extendScalars (bot_le : (⊥ : IntermediateField F Ω) ≤ E)
    have hfin_bot : FiniteDimensional (⊥ : IntermediateField F Ω) Ebot := by
      let eAlg : E ≃ₐ[F] Ebot :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
      have : FiniteDimensional F Ebot := eAlg.toLinearEquiv.finiteDimensional
      exact Module.Finite.of_restrictScalars_finite F _ _
    have h1 := finrank_eq_inertiaDeg_of_le_inertiaField (K := F) (L := Ω) hZ bot_le hE
    let eBot : (⊥ : IntermediateField F Ω) ≃+* F := (IntermediateField.botEquiv F Ω).toRingEquiv
    let eTop : Ebot ≃+* E :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    have hcomm : ∀ a : (⊥ : IntermediateField F Ω),
        eTop (algebraMap (⊥ : IntermediateField F Ω) Ebot a) = algebraMap F E (eBot a) := by
      intro ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
      apply Subtype.ext
      change algebraMap F Ω c = algebraMap F Ω (eBot ⟨algebraMap F Ω c, _⟩)
      congr 1
      exact ((IntermediateField.botEquiv F Ω).commutes c).symm
    have hfin_eq : Module.finrank (⊥ : IntermediateField F Ω) Ebot = Module.finrank F E :=
      Algebra.finrank_eq_of_equiv_equiv eBot eTop (RingHom.ext fun a ↦ (hcomm a).symm)
    let := ValuativeRel.comap (algebraMap (⊥ : IntermediateField F Ω) Ω)
    let := ValuativeRel.comap (algebraMap Ebot Ω)
    have : ValuativeExtension (⊥ : IntermediateField F Ω) Ebot :=
      valuativeExtension_extendScalars bot_le
    have hvBot : ∀ x y : (⊥ : IntermediateField F Ω), eBot x ≤ᵥ eBot y ↔ x ≤ᵥ y := by
      intro ⟨x, hx⟩ ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hx
      obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hy
      have ha : eBot ⟨algebraMap F Ω a, hx⟩ = a := (IntermediateField.botEquiv F Ω).commutes a
      have hb : eBot ⟨algebraMap F Ω b, hy⟩ = b := (IntermediateField.botEquiv F Ω).commutes b
      rw [ha, hb, ValuativeRel.comap_vle_iff]
      exact (ValuativeExtension.vle_iff_vle (A := F) (B := Ω) a b).symm
    have hvTop : ∀ x y : Ebot, eTop x ≤ᵥ eTop y ↔ x ≤ᵥ y := fun _ _ ↦ by
      rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
    have hf_eq : inertiaDeg (⊥ : IntermediateField F Ω) Ebot = inertiaDeg F E :=
      Algebra.finrank_eq_of_equiv_equiv
        (residueFieldEquivOfRingEquiv eBot hvBot) (residueFieldEquivOfRingEquiv eTop hvTop)
        (residueFieldEquivOfRingEquiv_comp eBot eTop hvBot hvTop hcomm)
    rw [← hfin_eq, ← hf_eq]
    exact h1
  · let Ti := ValuativeRel.inertiaField F (L := Ω)
    let := ValuativeRel.comap (algebraMap Ti Ω)
    have : ValuativeExtension F Ti := valuativeExtension_of_intermediateField Ti
    let : Algebra E Ti := RingHom.toAlgebra (IntermediateField.inclusion hE).toRingHom
    have : IsScalarTower F E Ti := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : ValuativeExtension E Ti :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hsep_Ti : Algebra.IsSeparable 𝓀[F] 𝓀[Ti] :=
      isSeparable_residueField_inertiaField (K := F) (L := Ω)
    refine ⟨fun x ↦ ?_⟩
    have hx : IsSeparable 𝓀[F] ((IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Ti]) x) :=
      hsep_Ti.isSeparable 𝓀[F] (algebraMap 𝓀[E] 𝓀[Ti] x)
    rwa [IsSeparable, minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[F] 𝓀[E] 𝓀[Ti])
      (algebraMap 𝓀[E] 𝓀[Ti]).injective] at hx

end AbsoluteIntersection

open AbsoluteIntersection

end PrivateHelpers

section InertiaIntersection

open AbsoluteIntersection

variable {K : Type u} [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Lemma 7.32(a)** (`v(L ∩ K^i) = vK`): for any algebraic extension `L / K` of a
henselian valued field, the value-group map `vK → v(L ∩ K^i)` is surjective. -/
theorem mapValueGroupWithZero_inf_absoluteInertiaField_surjective
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    Function.Surjective (mapValueGroupWithZero K
      (L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra T₀ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_right : T₀ ≤ ValuativeRel.absoluteInertiaField K)).toRingHom
  have : IsScalarTower K T₀ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀Ki : ValuativeExtension T₀ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  intro γ
  obtain ⟨δ, hδ⟩ := mapValueGroupWithZero_absoluteInertiaField_surjective K
    (mapValueGroupWithZero T₀ (ValuativeRel.absoluteInertiaField K) γ)
  refine ⟨δ, (mapValueGroupWithZero_strictMono (A := T₀)
    (B := ValuativeRel.absoluteInertiaField K)).injective ?_⟩
  rw [← hδ]
  exact congrArg (fun f : _ →*₀ _ ↦ f δ)
    (mapValueGroupWithZero_comp (K := K) (F := T₀) (L := ValuativeRel.absoluteInertiaField K))

namespace AbsoluteIntersection

/-- Separability of the residue field extension for any subextension `K₀ ≤ K₁ ≤ K^i`. -/
theorem isSeparable_residueField_of_le_absoluteInertiaField
    {K₀ K₁ : IntermediateField K (AlgebraicClosure K)}
    (h01 : K₀ ≤ K₁) (hK₁ : K₁ ≤ ValuativeRel.absoluteInertiaField K) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars h01) (AlgebraicClosure K))
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars h01) :=
      valuativeExtension_extendScalars h01
    Algebra.IsSeparable 𝓀[K₀] 𝓀[IntermediateField.extendScalars h01] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K₀ (AlgebraicClosure K))
  let E₁ := IntermediateField.extendScalars h01
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKK₀ : ValuativeExtension K K₀ := valuativeExtension_of_intermediateField K₀
  have hK₀E₁ : ValuativeExtension K₀ E₁ := valuativeExtension_extendScalars h01
  have hKE₁ : ValuativeExtension K E₁ := ValuativeExtension.comp (K := K) (F := K₀) (L := E₁)
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra E₁ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion hK₁).toRingHom
  have : IsScalarTower K E₁ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE₁Ki : ValuativeExtension E₁ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  have hsep_K_E₁ : Algebra.IsSeparable 𝓀[K] 𝓀[E₁] := by
    refine ⟨fun x ↦ ?_⟩
    have hx : IsSeparable 𝓀[K]
        ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K]) x) :=
      hsep_Ki.isSeparable 𝓀[K] (algebraMap 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K] x)
    rwa [IsSeparable, minpoly.algHom_eq
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K])
      (algebraMap 𝓀[E₁] 𝓀[ValuativeRel.absoluteInertiaField K]).injective] at hx
  exact ⟨fun x ↦ IsSeparable.tower_top 𝓀[K₀] (hsep_K_E₁.isSeparable 𝓀[K] x)⟩

end AbsoluteIntersection

open AbsoluteIntersection

/-- **Kuhlmann, Lemma 7.32(a)** (separability of `𝓀[L ∩ K^i] / 𝓀[K]`): for any algebraic
extension `L / K` of a henselian valued field, `𝓀[L ∩ K^i]` is separable over `𝓀[K]`. -/
theorem isSeparable_residueField_inf_absoluteInertiaField
    (L : IntermediateField K (AlgebraicClosure K)) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    haveI : ValuativeExtension K (L ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) := by
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    Algebra.IsSeparable 𝓀[K]
      𝓀[(L ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T₀ : IntermediateField K (AlgebraicClosure K) := L ⊓ ValuativeRel.absoluteInertiaField K
  let := ValuativeRel.comap (algebraMap T₀ (AlgebraicClosure K))
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have hKT₀ : ValuativeExtension K T₀ := valuativeExtension_of_intermediateField T₀
  have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  let : Algebra T₀ (ValuativeRel.absoluteInertiaField K) :=
    RingHom.toAlgebra (IntermediateField.inclusion
      (inf_le_right : T₀ ≤ ValuativeRel.absoluteInertiaField K)).toRingHom
  have : IsScalarTower K T₀ (ValuativeRel.absoluteInertiaField K) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hT₀Ki : ValuativeExtension T₀ (ValuativeRel.absoluteInertiaField K) :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hsep_Ki : Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K] :=
    isSeparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  refine ⟨fun x ↦ ?_⟩
  have hx : IsSeparable 𝓀[K]
      ((IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K]) x) :=
    hsep_Ki.isSeparable 𝓀[K] (algebraMap 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K] x)
  rwa [IsSeparable, minpoly.algHom_eq
    (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K])
    (algebraMap 𝓀[T₀] 𝓀[ValuativeRel.absoluteInertiaField K]).injective] at hx

namespace AbsoluteIntersection

/-- For a normal extension `N` of `K` inside `AlgebraicClosure K` and any intermediate field
`N ⊓ K^i ≤ M ≤ N`, the residue field extension `𝓀[M] / 𝓀[N ⊓ K^i]` is purely inseparable. -/
theorem isPurelyInseparable_residueField_of_inf_absoluteInertiaField_le
    {N M : IntermediateField K (AlgebraicClosure K)} [Normal K N]
    (hTM : N ⊓ ValuativeRel.absoluteInertiaField K ≤ M) (hMN : M ≤ N) :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap
      (algebraMap (N ⊓ ValuativeRel.absoluteInertiaField K :
        IntermediateField K (AlgebraicClosure K)) (AlgebraicClosure K))
    letI := ValuativeRel.comap
      (algebraMap (IntermediateField.extendScalars hTM) (AlgebraicClosure K))
    haveI : ValuativeExtension
        (N ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))
        (IntermediateField.extendScalars hTM) :=
      valuativeExtension_extendScalars hTM
    IsPurelyInseparable
      𝓀[(N ⊓ ValuativeRel.absoluteInertiaField K : IntermediateField K (AlgebraicClosure K))]
      𝓀[IntermediateField.extendScalars hTM] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let T : IntermediateField K (AlgebraicClosure K) := N ⊓ ValuativeRel.absoluteInertiaField K
  let MT := IntermediateField.extendScalars hTM
  let := ValuativeRel.comap (algebraMap T (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap MT (AlgebraicClosure K))
  have hTM_ext : ValuativeExtension T MT := valuativeExtension_extendScalars hTM
  let := ValuativeRel.comap (algebraMap N (AlgebraicClosure K))
  have hKN : ValuativeExtension K N := valuativeExtension_of_intermediateField N
  let TN : IntermediateField K N := ValuativeRel.inertiaField K (L := N)
  let := ValuativeRel.comap (algebraMap TN N)
  have hTNN : ValuativeExtension TN N := ValuativeExtension.of_comap TN N
  have hlift : T = IntermediateField.lift TN := by
    change N ⊓ ValuativeRel.absoluteInertiaField K = IntermediateField.lift TN
    rw [inf_comm]
    exact ValuativeRel.absoluteInertiaField_inf_eq_lift N
  have hpi_N : IsPurelyInseparable 𝓀[TN] 𝓀[N] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := N)
  let eT : TN ≃+* T :=
    { toFun := fun x ↦ ⟨x.1.1, hlift ▸ ⟨x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, by
        have hx : x.1 ∈ IntermediateField.lift TN := hlift ▸ x.2
        obtain ⟨y, hy, hyx⟩ := hx
        exact (Subtype.ext hyx : y = ⟨x.1, x.2.1⟩) ▸ hy⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hvT : ∀ x y : TN, eT x ≤ᵥ eT y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  let : Algebra T N := RingHom.toAlgebra (IntermediateField.inclusion
    (inf_le_left : T ≤ N)).toRingHom
  let : Algebra MT N := RingHom.toAlgebra (IntermediateField.inclusion hMN).toRingHom
  have : IsScalarTower T MT N := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hTN_ext : ValuativeExtension T N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hMTN : ValuativeExtension MT N :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hpi_T_N : IsPurelyInseparable 𝓀[T] 𝓀[N] :=
    isPurelyInseparable_of_ringEquiv
      (residueFieldEquivOfRingEquiv eT hvT)
      (residueFieldEquivOfRingEquiv (RingEquiv.refl N) (fun _ _ ↦ Iff.rfl))
      (residueFieldEquivOfRingEquiv_comp eT (RingEquiv.refl N) hvT (fun _ _ ↦ Iff.rfl)
        (fun _ ↦ rfl))
      hpi_N
  exact isPurelyInseparable_left (C := 𝓀[N]) hpi_T_N

end AbsoluteIntersection

open AbsoluteIntersection

namespace AbsoluteIntersection

/-- Helper for Lemma 7.32(a): for finite `L ≤ M ≤ L ⊔ K^i`,
`Field.finSepDegree 𝓀[L] 𝓀[M] = [M : L]`. -/
theorem finSepDegree_residueField_eq_finrank_of_le_sup_inertia
    {L M : IntermediateField K (AlgebraicClosure K)}
    (hLM : L ≤ M) (hMLi : M ≤ L ⊔ ValuativeRel.absoluteInertiaField K)
    [FiniteDimensional L (IntermediateField.extendScalars hLM)] :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    letI := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
    letI : Algebra L M := RingHom.toAlgebra (IntermediateField.inclusion hLM).toRingHom
    haveI : ValuativeExtension L M :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    Field.finSepDegree 𝓀[L] 𝓀[M] =
      Module.finrank L (IntermediateField.extendScalars hLM) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let M_L := IntermediateField.extendScalars hLM
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M (AlgebraicClosure K))
  let := ValuativeRel.comap (algebraMap M_L (AlgebraicClosure K))
  let : Algebra L M := RingHom.toAlgebra (IntermediateField.inclusion hLM).toRingHom
  have hLM_ext : ValuativeExtension L M :=
    ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hKL : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  have hL_alg : ValuativeExtension L (AlgebraicClosure K) := ValuativeExtension.of_comap L _
  have hL_hens : ValuativeRel.IsHenselian L :=
    ValuativeRel.IsHenselian.of_algebraic (K := K) (L := L)
  have : Normal L (AlgebraicClosure K) := Normal.tower_top_of_normal K L (AlgebraicClosure K)
  have hM_le_Li : M_L ≤ ValuativeRel.inertiaField L (L := AlgebraicClosure K) := by
    intro x hx
    have hx' : x ∈ L ⊔ ValuativeRel.absoluteInertiaField K := hMLi hx
    rw [← ValuativeRel.inertiaField_algebraic_restrictScalars_eq_sup_absoluteInertiaField L] at hx'
    exact hx'
  obtain ⟨hdeg, hsep⟩ := finrank_eq_inertiaDeg_and_isSeparable_of_le_inertiaField_base M_L hM_le_Li
  have hL_M : ValuativeExtension L M_L := valuativeExtension_of_intermediateField M_L
  let eM : M_L ≃+* M :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hvM : ∀ x y : M_L, eM x ≤ᵥ eM y ↔ x ≤ᵥ y := fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl
  have hcomm := residueFieldEquivOfRingEquiv_comp (RingEquiv.refl L) eM (fun _ _ ↦ Iff.rfl) hvM
    (fun _ ↦ rfl)
  have hsep' : Algebra.IsSeparable 𝓀[L] 𝓀[M] :=
    isSeparable_of_ringEquiv
      (residueFieldEquivOfRingEquiv (RingEquiv.refl L) (fun _ _ ↦ Iff.rfl))
      (residueFieldEquivOfRingEquiv eM hvM) hcomm hsep
  rw [Field.finSepDegree_eq_finrank_of_isSeparable 𝓀[L] 𝓀[M], hdeg]
  exact (Algebra.finrank_eq_of_equiv_equiv
    (residueFieldEquivOfRingEquiv (RingEquiv.refl L) (fun _ _ ↦ Iff.rfl))
    (residueFieldEquivOfRingEquiv eM hvM) hcomm).symm

end AbsoluteIntersection

open AbsoluteIntersection

end InertiaIntersection

end ValuativeExtension
