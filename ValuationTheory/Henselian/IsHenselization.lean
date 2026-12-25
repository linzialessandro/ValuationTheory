/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.UniversalProperty
public import Mathlib.Algebra.Field.ULift

/-!
# Intrinsic predicate `IsHenselization` and uniqueness of henselizations

This file defines the universe-polymorphic predicate `ValuativeRel.IsHenselization K H`
characterizing a henselization of a valued field `(K, v)` as a minimal henselian separable
algebraic valuative extension of `(K, v)`.

We prove:
* `henselization w` and `Henselization K` satisfy `IsHenselization`.
* `IsHenselization K H` is equivalent to being valuation-preserving `K`-isomorphic to
  `henselization w` for some (equivalently every) `w : extensions K (AlgebraicClosure K)`.
* **Universal property** (Kuhlmann, Theorem 7.39): for any `IsHenselization K H` and any
  henselian valuative extension `F` of `K` (in any universe), there is a unique
  valuation-preserving `K`-algebra homomorphism `IsHenselization.lift : H →ₐ[K] F`.
* **Uniqueness up to unique isomorphism**: any two henselizations `H₁, H₂` of `K` are linked by
  a unique valuation-preserving `K`-algebra equivalence `IsHenselization.equiv : H₁ ≃ₐ[K] H₂`.
* **Converse**: any henselian valuative extension satisfying the universal property is a
  henselization (`IsHenselization.of_universal`).
* **Corollary 7.37**: `IsHenselization K K ↔ IsHenselian K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8, Lemma 7.35, Corollary 7.37,
  Theorem 7.39.
-/

@[expose] public section

open scoped ValuativeRel

universe u v w

namespace ValuativeRel

/-- A valued extension `(H, wH)` of `(K, v)` is a *henselization* of `(K, v)` if it is a
separable algebraic henselian valuative extension containing no proper henselian intermediate
field over `K`.

This is equivalent to being valuation-preserving `K`-isomorphic to `(K̃|K, w)^d`
(`isHenselization_iff_exists_algEquiv_henselization`) and to satisfying the universal property of
[F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.39
(`IsHenselization.existsUnique_algHom`, `IsHenselization.of_universal`). -/
class IsHenselization (K : Type u) (H : Type v) [Field K] [Field H] [Algebra K H]
    [ValuativeRel K] [ValuativeRel H] : Prop extends ValuativeExtension K H where
  /-- A henselization is separable algebraic over `K`. -/
  isSeparable : Algebra.IsSeparable K H
  /-- A henselization is henselian. -/
  isHenselian : IsHenselian H
  /-- A henselization contains no proper henselian intermediate field over `K`. -/
  eq_top_of_isHenselian : ∀ E : IntermediateField K H,
    (letI := ValuativeRel.comap (algebraMap E H); IsHenselian E) → E = ⊤

attribute [instance] IsHenselization.isSeparable IsHenselization.isHenselian

/-- `henselization w` equipped with `henselizationValuativeRel w` satisfies `IsHenselization`. -/
theorem henselization_isHenselization {K : Type u} [Field K] [ValuativeRel K]
    (w : extensions K (AlgebraicClosure K)) :
    letI := henselizationValuativeRel w
    IsHenselization K (henselization w) := by
  let := henselizationValuativeRel w
  have : ValuativeExtension K (henselization w) := henselization_valuativeExtension w
  have : IsHenselian (henselization w) := henselization_isHenselian w
  refine ⟨inferInstance, inferInstance, fun E hE ↦ ?_⟩
  let E' : IntermediateField K (AlgebraicClosure K) := IntermediateField.lift E
  let e : E ≃ₐ[K] E' :=
    { toFun := fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, IntermediateField.lift_le E y.2⟩,
        (IntermediateField.mem_lift ⟨y.1, IntermediateField.lift_le E y.2⟩).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hE'_hens :
      letI := @ValuativeRel.comap E' (AlgebraicClosure K) _ _ w.1
        (algebraMap E' (AlgebraicClosure K))
      IsHenselian E' := by
    let := ValuativeRel.comap (algebraMap E (henselization w))
    let := @ValuativeRel.comap E' (AlgebraicClosure K) _ _ w.1 (algebraMap E' (AlgebraicClosure K))
    exact IsHenselian.of_ringEquiv e.symm.toRingEquiv (by
      ext x y
      rw [@comap_vle_iff E' E _ _ (ValuativeRel.comap (algebraMap E (henselization w))),
        @comap_vle_iff E (henselization w) _ _ (henselizationValuativeRel w),
        @comap_vle_iff _ (AlgebraicClosure K) _ _ w.1,
        @comap_vle_iff E' (AlgebraicClosure K) _ _ w.1]
      rfl)
  have hle : henselization w ≤ E' := henselization_le_of_isHenselian w E' hE'_hens
  rw [eq_top_iff]
  intro x _
  exact (IntermediateField.mem_lift x).mp (hle x.2)

/-- The canonical `Henselization K` satisfies `IsHenselization K (Henselization K)`. -/
instance Henselization.instIsHenselization (K : Type u) [Field K] [ValuativeRel K] :
    IsHenselization K (Henselization K) :=
  henselization_isHenselization (defaultExtension K)

/-- Any `IsHenselization K H` is valuation-preserving `K`-isomorphic to `henselization w` for any
chosen extension `w : extensions K (AlgebraicClosure K)`. -/
theorem IsHenselization.exists_algEquiv_henselization {K : Type u} {H : Type v}
    [Field K] [Field H] [Algebra K H] [ValuativeRel K] [wH : ValuativeRel H]
    [IsHenselization K H] (w : extensions K (AlgebraicClosure K)) :
    ∃ e : H ≃ₐ[K] henselization w,
      @ValuativeRel.comap H (henselization w) _ _ (henselizationValuativeRel w) e.toRingHom =
        wH := by
  obtain ⟨φ, hφ_comap, -⟩ := existsUnique_algHom_of_henselization (F := H) w
  let R : IntermediateField K H := φ.fieldRange
  let eR : henselization w ≃ₐ[K] R := AlgEquiv.ofInjectiveField φ
  have hR_hens : letI := ValuativeRel.comap (algebraMap R H); IsHenselian R := by
    let := henselizationValuativeRel w
    have := henselization_isHenselian w
    let := ValuativeRel.comap (algebraMap R H)
    refine IsHenselian.of_ringEquiv eR.symm.toRingEquiv ?_
    ext x y
    rw [@comap_vle_iff R (henselization w) _ _ (henselizationValuativeRel w), ← hφ_comap,
      @comap_vle_iff _ H _ _ wH φ.toRingHom, @comap_vle_iff R H _ _ wH (algebraMap R H)]
    have happly (z : R) : φ (eR.symm z) = z.1 := congrArg Subtype.val (eR.apply_symm_apply z)
    change φ (eR.symm x) ≤ᵥ φ (eR.symm y) ↔ x.1 ≤ᵥ y.1
    rw [happly x, happly y]
  have hR_top : R = ⊤ := IsHenselization.eq_top_of_isHenselian R hR_hens
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    have hy : y ∈ R := hR_top ▸ IntermediateField.mem_top
    exact hy
  let e : H ≃ₐ[K] henselization w := (AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩).symm
  refine ⟨e, ?_⟩
  ext x y
  rw [@comap_vle_iff H (henselization w) _ _ (henselizationValuativeRel w), ← hφ_comap,
    @comap_vle_iff _ H _ _ wH φ.toRingHom]
  have hcancel (z : H) : φ (e z) = z :=
    (AlgEquiv.ofBijective φ ⟨φ.injective, hφ_surj⟩).apply_symm_apply z
  change φ (e x) ≤ᵥ φ (e y) ↔ x ≤ᵥ y
  rw [hcancel x, hcancel y]

/-- `IsHenselization K H` holds if and only if `H` is valuation-preserving `K`-isomorphic to
`henselization w` for some `w : extensions K (AlgebraicClosure K)`. -/
theorem isHenselization_iff_exists_algEquiv_henselization {K : Type u} {H : Type v}
    [Field K] [Field H] [Algebra K H] [ValuativeRel K] [wH : ValuativeRel H] :
    IsHenselization K H ↔
      ∃ (w : extensions K (AlgebraicClosure K)) (e : H ≃ₐ[K] henselization w),
        @ValuativeRel.comap H (henselization w) _ _ (henselizationValuativeRel w) e.toRingHom =
          wH := by
  constructor
  · intro _
    exact ⟨defaultExtension K, IsHenselization.exists_algEquiv_henselization (defaultExtension K)⟩
  · rintro ⟨w, e, he⟩
    let := henselizationValuativeRel w
    have hmodel := henselization_isHenselization w
    have hvalExt : ValuativeExtension K H := ⟨fun x y ↦ by
      rw [← he, @comap_vle_iff H (henselization w) _ _ (henselizationValuativeRel w)]
      change (henselizationValuativeRel w).vle (e (algebraMap K H x)) (e (algebraMap K H y)) ↔ _
      rw [e.commutes, e.commutes]
      exact ValuativeExtension.vle_iff_vle x y⟩
    have hsep : Algebra.IsSeparable K H := AlgEquiv.Algebra.isSeparable e.symm
    have hhens : IsHenselian H := IsHenselian.of_ringEquiv e.toRingEquiv he
    refine ⟨hsep, hhens, fun E hE ↦ ?_⟩
    let E' : IntermediateField K (henselization w) := E.map e.toAlgHom
    let eE : E ≃ₐ[K] E' :=
      { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := (IntermediateField.mem_map E).mp y.2
          simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        commutes' := fun k ↦ Subtype.ext (e.commutes k) }
    have hE'_hens : letI := ValuativeRel.comap (algebraMap E' (henselization w));
        IsHenselian E' := by
      let := ValuativeRel.comap (algebraMap E H)
      let := ValuativeRel.comap (algebraMap E' (henselization w))
      refine IsHenselian.of_ringEquiv eE.symm.toRingEquiv ?_
      ext x y
      rw [@comap_vle_iff E' E _ _ (ValuativeRel.comap (algebraMap E H)),
        @comap_vle_iff E H _ _ wH (algebraMap E H), ← he,
        @comap_vle_iff H (henselization w) _ _ (henselizationValuativeRel w) e.toRingHom,
        @comap_vle_iff E' (henselization w) _ _ (henselizationValuativeRel w)]
      change (henselizationValuativeRel w).vle (e (e.symm x.1)) (e (e.symm y.1)) ↔
        (henselizationValuativeRel w).vle x.1 y.1
      simp
    have hE'_top : E' = ⊤ := hmodel.eq_top_of_isHenselian E' hE'_hens
    rw [eq_top_iff]
    intro x _
    have hx : e x ∈ E' := hE'_top ▸ IntermediateField.mem_top
    obtain ⟨y, hy, hyx⟩ := (IntermediateField.mem_map E).mp hx
    exact (e.injective hyx) ▸ hy

/-- **Kuhlmann, Theorem 7.39** (universal property of any henselization, full universe
generality): for any `IsHenselization K H` and any henselian valuative extension `F` of `K`, there
exists a unique valuation-preserving `K`-algebra homomorphism `H →ₐ[K] F`. -/
theorem IsHenselization.existsUnique_algHom {K : Type u} {H : Type v} {F : Type w}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [wH : ValuativeRel H] [wF : ValuativeRel F]
    [IsHenselization K H] [ValuativeExtension K F] [IsHenselian F] :
    ∃! φ : H →ₐ[K] F, ValuativeRel.comap φ.toRingHom = wH := by
  let w₀ := defaultExtension K
  obtain ⟨e, he⟩ := IsHenselization.exists_algEquiv_henselization (H := H) w₀
  obtain ⟨ψ, hψ_comap, hψ_uniq⟩ := existsUnique_algHom_of_henselization (F := F) w₀
  refine ⟨ψ.comp e.toAlgHom, ?_, fun φ hφ ↦ ?_⟩
  · change @ValuativeRel.comap H F _ _ wF (ψ.toRingHom.comp e.toRingHom) = wH
    rw [← @comap_comap H (henselization w₀) F _ _ _ wF ψ.toRingHom e.toRingHom, hψ_comap, he]
  · have hcomap : ValuativeRel.comap (φ.comp e.symm.toAlgHom).toRingHom =
        henselizationValuativeRel w₀ := by
      change @ValuativeRel.comap (henselization w₀) F _ _ wF (φ.toRingHom.comp e.symm.toRingHom) = _
      rw [← @comap_comap (henselization w₀) H F _ _ _ wF φ.toRingHom e.symm.toRingHom, hφ, ← he,
        @comap_comap (henselization w₀) H (henselization w₀) _ _ _
          (henselizationValuativeRel w₀) e.toRingHom e.symm.toRingHom]
      have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id _ := by ext x; simp
      rw [hid, @comap_id _ _ (henselizationValuativeRel w₀)]
    have hEq := hψ_uniq (φ.comp e.symm.toAlgHom) hcomap
    ext x
    have := congrArg (fun f : henselization w₀ →ₐ[K] F ↦ f (e x)) hEq
    simpa using this

/-- The unique valuation-preserving `K`-algebra homomorphism from a henselization `H` of `K` into
a henselian valuative extension `F` of `K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.39). -/
noncomputable def IsHenselization.lift {K : Type u} {H : Type v} {F : Type w}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [ValuativeRel H] [ValuativeRel F]
    [IsHenselization K H] [ValuativeExtension K F] [IsHenselian F] : H →ₐ[K] F :=
  (IsHenselization.existsUnique_algHom (K := K) (H := H) (F := F)).choose

/-- `IsHenselization.lift` preserves the valuative relation. -/
theorem IsHenselization.lift_comap {K : Type u} {H : Type v} {F : Type w}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [wH : ValuativeRel H] [ValuativeRel F]
    [IsHenselization K H] [ValuativeExtension K F] [IsHenselian F] :
    ValuativeRel.comap (IsHenselization.lift (K := K) (H := H) (F := F)).toRingHom = wH :=
  (IsHenselization.existsUnique_algHom (K := K) (H := H) (F := F)).choose_spec.1

/-- Any valuation-preserving `K`-algebra homomorphism from a henselization `H` into a henselian
valuative extension `F` equals `IsHenselization.lift`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.39). -/
theorem IsHenselization.algHom_eq_lift {K : Type u} {H : Type v} {F : Type w}
    [Field K] [Field H] [Field F] [Algebra K H] [Algebra K F]
    [ValuativeRel K] [wH : ValuativeRel H] [ValuativeRel F]
    [IsHenselization K H] [ValuativeExtension K F] [IsHenselian F]
    (φ : H →ₐ[K] F) (hφ : ValuativeRel.comap φ.toRingHom = wH) :
    φ = IsHenselization.lift (K := K) (H := H) (F := F) :=
  (IsHenselization.existsUnique_algHom (K := K) (H := H) (F := F)).choose_spec.2 φ hφ

/-- Uniqueness of henselizations up to unique valuation-preserving `K`-algebra isomorphism
(consequence of [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 7.39). -/
noncomputable def IsHenselization.equiv {K : Type u} {H₁ : Type v} {H₂ : Type w}
    [Field K] [Field H₁] [Field H₂] [Algebra K H₁] [Algebra K H₂]
    [ValuativeRel K] [ValuativeRel H₁] [ValuativeRel H₂]
    [IsHenselization K H₁] [IsHenselization K H₂] : H₁ ≃ₐ[K] H₂ :=
  AlgEquiv.ofAlgHom
    (IsHenselization.lift (K := K) (H := H₁) (F := H₂))
    (IsHenselization.lift (K := K) (H := H₂) (F := H₁))
    (by
      have hcomp : ValuativeRel.comap
          ((IsHenselization.lift (K := K) (H := H₁) (F := H₂)).comp
            (IsHenselization.lift (K := K) (H := H₂) (F := H₁))).toRingHom =
          (inferInstance : ValuativeRel H₂) := by
        change ValuativeRel.comap
          ((IsHenselization.lift (K := K) (H := H₁) (F := H₂)).toRingHom.comp
            (IsHenselization.lift (K := K) (H := H₂) (F := H₁)).toRingHom) = _
        rw [← comap_comap, lift_comap, lift_comap]
      exact (algHom_eq_lift _ hcomp).trans (algHom_eq_lift (AlgHom.id K H₂) comap_id).symm)
    (by
      have hcomp : ValuativeRel.comap
          ((IsHenselization.lift (K := K) (H := H₂) (F := H₁)).comp
            (IsHenselization.lift (K := K) (H := H₁) (F := H₂))).toRingHom =
          (inferInstance : ValuativeRel H₁) := by
        change ValuativeRel.comap
          ((IsHenselization.lift (K := K) (H := H₂) (F := H₁)).toRingHom.comp
            (IsHenselization.lift (K := K) (H := H₁) (F := H₂)).toRingHom) = _
        rw [← comap_comap, lift_comap, lift_comap]
      exact (algHom_eq_lift _ hcomp).trans (algHom_eq_lift (AlgHom.id K H₁) comap_id).symm)

theorem IsHenselization.equiv_comap {K : Type u} {H₁ : Type v} {H₂ : Type w}
    [Field K] [Field H₁] [Field H₂] [Algebra K H₁] [Algebra K H₂]
    [ValuativeRel K] [w₁ : ValuativeRel H₁] [ValuativeRel H₂]
    [IsHenselization K H₁] [IsHenselization K H₂] :
    ValuativeRel.comap (IsHenselization.equiv (K := K) (H₁ := H₁) (H₂ := H₂)).toRingHom = w₁ :=
  IsHenselization.lift_comap (K := K) (H := H₁) (F := H₂)

theorem IsHenselization.algEquiv_eq_equiv {K : Type u} {H₁ : Type v} {H₂ : Type w}
    [Field K] [Field H₁] [Field H₂] [Algebra K H₁] [Algebra K H₂]
    [ValuativeRel K] [w₁ : ValuativeRel H₁] [ValuativeRel H₂]
    [IsHenselization K H₁] [IsHenselization K H₂]
    (e : H₁ ≃ₐ[K] H₂) (he : ValuativeRel.comap e.toRingHom = w₁) :
    e = IsHenselization.equiv (K := K) (H₁ := H₁) (H₂ := H₂) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact IsHenselization.algHom_eq_lift e.toAlgHom he

/-- Any henselian valuative extension `H/K` satisfying the universal property (into henselian
extensions in the universe `max u v`) is a henselization of `K`. -/
theorem IsHenselization.of_universal {K : Type u} {H : Type v}
    [Field K] [Field H] [Algebra K H] [ValuativeRel K] [wH : ValuativeRel H]
    [ValuativeExtension K H] [IsHenselian H]
    (huniv : ∀ (F : Type (max u v)) [Field F] [Algebra K F] [ValuativeRel F]
      [ValuativeExtension K F] [IsHenselian F],
      ∃! φ : H →ₐ[K] F, ValuativeRel.comap φ.toRingHom = wH) :
    IsHenselization K H := by
  let w₀ := defaultExtension K
  let M := ULift.{v} (henselization w₀)
  let eM : M ≃ₐ[K] henselization w₀ :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let wM : ValuativeRel M :=
    @ValuativeRel.comap M (henselization w₀) _ _ (henselizationValuativeRel w₀) eM.toRingHom
  have hM_ext : letI := wM; ValuativeExtension K M := by
    let := wM
    let := henselizationValuativeRel w₀
    have := henselization_valuativeExtension w₀
    exact ⟨fun x y ↦ by rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle x y⟩
  have hM_hens : letI := wM; IsHenselian M := by
    let := wM
    let := henselizationValuativeRel w₀
    have := henselization_isHenselian w₀
    exact IsHenselian.of_ringEquiv eM.toRingEquiv rfl
  let := wM
  obtain ⟨φ, hφ_comap, -⟩ := huniv M
  obtain ⟨ψ₀, hψ₀_comap, -⟩ := existsUnique_algHom_of_henselization (F := H) w₀
  let ψ : M →ₐ[K] H := ψ₀.comp eM.toAlgHom
  have hψ_comap : ValuativeRel.comap ψ.toRingHom = wM := by
    change @ValuativeRel.comap M H _ _ wH (ψ₀.toRingHom.comp eM.toRingHom) = wM
    rw [← @comap_comap M (henselization w₀) H _ _ _ wH ψ₀.toRingHom eM.toRingHom, hψ₀_comap]
  have hψφ : ψ.comp φ = AlgHom.id K H := by
    let eH : H ≃ₐ[K] ULift.{u} H :=
      { toFun := ULift.up
        invFun := ULift.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    let wU : ValuativeRel (ULift.{u} H) := @ValuativeRel.comap _ H _ _ wH eH.symm.toRingHom
    have hU_ext : letI := wU; ValuativeExtension K (ULift.{u} H) := by
      let := wU
      exact ⟨fun x y ↦ by rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle x y⟩
    have hU_hens : letI := wU; IsHenselian (ULift.{u} H) := by
      let := wU
      exact IsHenselian.of_ringEquiv eH.symm.toRingEquiv rfl
    let := wU
    obtain ⟨g, -, hg_uniq⟩ := huniv (ULift.{u} H)
    have heH_comap : @ValuativeRel.comap H (ULift.{u} H) _ _ wU eH.toRingHom = wH := by
      rw [@comap_comap H (ULift.{u} H) H _ _ _ wH eH.symm.toRingHom eH.toRingHom]
      exact comap_id
    have h1 : eH.toAlgHom.comp (ψ.comp φ) = g := hg_uniq _ (by
      change @ValuativeRel.comap H (ULift.{u} H) _ _ wU
        (eH.toRingHom.comp (ψ.toRingHom.comp φ.toRingHom)) = wH
      rw [← @comap_comap _ H (ULift.{u} H) _ _ _ wU eH.toRingHom _, heH_comap,
        ← @comap_comap _ M H _ _ _ wH ψ.toRingHom φ.toRingHom, hψ_comap, hφ_comap])
    have h2 : eH.toAlgHom = g := hg_uniq _ heH_comap
    ext x
    exact eH.injective (by
      simpa using congrArg (fun h : H →ₐ[K] ULift.{u} H ↦ h x) (h1.trans h2.symm))
  have hφψ : φ.comp ψ = AlgHom.id K M := by
    let := henselizationValuativeRel w₀
    have := henselization_valuativeExtension w₀
    have := henselization_isHenselian w₀
    have hcomp0 : ValuativeRel.comap (eM.toAlgHom.comp (φ.comp ψ₀)).toRingHom =
        henselizationValuativeRel w₀ := by
      change @ValuativeRel.comap _ (henselization w₀) _ _ (henselizationValuativeRel w₀)
        (eM.toRingHom.comp (φ.toRingHom.comp ψ₀.toRingHom)) = _
      rw [← @comap_comap _ M (henselization w₀) _ _ _ (henselizationValuativeRel w₀) eM.toRingHom _]
      change @ValuativeRel.comap _ M _ _ wM (φ.toRingHom.comp ψ₀.toRingHom) = _
      rw [← @comap_comap _ H M _ _ _ wM φ.toRingHom ψ₀.toRingHom, hφ_comap, hψ₀_comap]
    have heq := (existsUnique_algHom_of_henselization (F := henselization w₀) w₀).choose_spec.2
    have h1 := heq (eM.toAlgHom.comp (φ.comp ψ₀)) hcomp0
    have h2 := heq (AlgHom.id K (henselization w₀)) (@comap_id _ _ (henselizationValuativeRel w₀))
    apply AlgHom.ext
    intro x
    exact eM.injective (by
      simpa [ψ] using congrArg (fun f : henselization w₀ →ₐ[K] henselization w₀ ↦ f (eM x))
        (h1.trans h2.symm))
  rw [isHenselization_iff_exists_algEquiv_henselization]
  refine ⟨w₀, (AlgEquiv.ofAlgHom φ ψ hφψ hψφ).trans eM, ?_⟩
  change @ValuativeRel.comap H (henselization w₀) _ _ (henselizationValuativeRel w₀)
    (eM.toRingHom.comp φ.toRingHom) = wH
  rw [← @comap_comap H M (henselization w₀) _ _ _ (henselizationValuativeRel w₀) eM.toRingHom _]
  exact hφ_comap

/-- **Kuhlmann, Corollary 7.37** (`IsHenselization` form): `K` is its own henselization if and
only if `K` is henselian. -/
theorem isHenselization_self_iff_isHenselian (K : Type u) [Field K] [ValuativeRel K] :
    IsHenselization K K ↔ IsHenselian K := by
  refine ⟨fun h ↦ h.isHenselian, fun _ ↦ ?_⟩
  have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
  exact ⟨inferInstance, inferInstance, fun E _ ↦ eq_top_iff.mpr fun x _ ↦ E.algebraMap_mem x⟩

end ValuativeRel
