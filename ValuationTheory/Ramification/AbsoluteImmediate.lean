/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteProps

/-!
# Immediate extensions of henselian fields (Kuhlmann, Lemma 7.30)

Let `(L / K, v)` be an immediate extension of henselian valued fields (not necessarily algebraic),
and let `φ : AlgebraicClosure K →+* AlgebraicClosure L` be any ring embedding extending
`algebraMap K L` (i.e. `φ.comp (algebraMap K K̃) = (algebraMap L L̃).comp (algebraMap K L)`).
This file proves **Kuhlmann, Lemma 7.30**:

* `ValuativeExtension.absoluteInertiaField_eq_adjoin_of_isImmediate` : `L^i = L.K^i`, i.e.
  `ValuativeRel.absoluteInertiaField L = IntermediateField.adjoin L (φ '' K^i)`.
* `ValuativeExtension.absoluteRamificationField_eq_adjoin_of_isImmediate` : `L^r = L.K^r`, i.e.
  `ValuativeRel.absoluteRamificationField L = IntermediateField.adjoin L (φ '' K^r)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.30.
-/

@[expose] public section

open scoped Polynomial ValuativeRel

universe u v

namespace ValuativeExtension

section Lemma730

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [ValuativeRel.IsHenselian K] [ValuativeRel.IsHenselian L]

/-- Any ring embedding `φ : AlgebraicClosure K →+* AlgebraicClosure L` extending `algebraMap K L`
pulls back the unique extending valuative relation on `AlgebraicClosure L` to that on
`AlgebraicClosure K`. -/
private theorem comap_absoluteValuativeRel_eq (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    @ValuativeRel.comap _ (AlgebraicClosure L) _ _ (ValuativeRel.absoluteValuativeRel L) φ =
      ValuativeRel.absoluteValuativeRel K := by
  let := ValuativeRel.absoluteValuativeRel L
  have := ValuativeRel.absoluteValuativeExtension L
  let w : ValuativeRel.extensions K (AlgebraicClosure K) :=
    ⟨ValuativeRel.comap φ, by
      let := ValuativeRel.comap φ
      exact ⟨fun x y ↦ by
        rw [ValuativeRel.comap_vle_iff]
        have h1 : φ (algebraMap K (AlgebraicClosure K) x) =
            algebraMap L (AlgebraicClosure L) (algebraMap K L x) :=
          RingHom.congr_fun hφ x
        have h2 : φ (algebraMap K (AlgebraicClosure K) y) =
            algebraMap L (AlgebraicClosure L) (algebraMap K L y) :=
          RingHom.congr_fun hφ y
        rw [h1, h2, ValuativeExtension.vle_iff_vle (A := L) (B := AlgebraicClosure L),
          ValuativeExtension.vle_iff_vle (A := K) (B := L)]⟩⟩
  exact congrArg Subtype.val (ValuativeRel.defaultExtension_eq_of_isHenselian K w).symm

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [ValuativeRel.IsHenselian K] [ValuativeRel.IsHenselian L] in
private theorem exists_eq_apply_of_ringHom (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L))
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (a : AlgebraicClosure K) :
    ∃ b : AlgebraicClosure K, φ b = σ (φ a) := by
  have ha_alg : IsAlgebraic K a := Algebra.IsAlgebraic.isAlgebraic a
  have hsplit : ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  obtain ⟨s, hs⟩ := hsplit
  have ha_root : Polynomial.eval₂ (φ.comp (algebraMap K (AlgebraicClosure K))) (φ a)
      (minpoly K a) = 0 := by
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hσ_comp : σ.toRingHom.comp (φ.comp (algebraMap K (AlgebraicClosure K))) =
      φ.comp (algebraMap K (AlgebraicClosure K)) := by
    rw [hφ, ← RingHom.comp_assoc]
    congr 1
    exact σ.toAlgHom.comp_algebraMap
  have hσ_root : Polynomial.eval₂ (φ.comp (algebraMap K (AlgebraicClosure K))) (σ (φ a))
      (minpoly K a) = 0 := by
    have h1 := congrArg σ ha_root
    rw [map_zero] at h1
    rw [← hσ_comp]
    change Polynomial.eval₂ (σ.toRingHom.comp (φ.comp (algebraMap K (AlgebraicClosure K))))
      (σ.toRingHom (φ a)) (minpoly K a) = 0
    rw [← Polynomial.hom_eval₂]
    exact h1
  rw [Polynomial.eval₂_eq_eval_map, ← Polynomial.map_map, hs, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map] at hσ_root
  have hlc : φ ((minpoly K a).map (algebraMap K (AlgebraicClosure K))).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K _).injective,
      (minpoly.monic ha_alg.isIntegral).leadingCoeff, map_one, map_one]
    exact one_ne_zero
  have hprod0 := (mul_eq_zero.mp hσ_root).resolve_left hlc
  obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  refine ⟨b, ?_⟩
  have : σ (φ a) - φ b = 0 := by simpa [Function.comp] using hb
  exact (sub_eq_zero.mp this).symm

/-- Restricting an `L`-automorphism of `AlgebraicClosure L` to the image of
`φ : AlgebraicClosure K →+* AlgebraicClosure L` yields a `K`-automorphism of
`AlgebraicClosure K`. -/
private noncomputable def restrictToAlgClosure (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L))
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  let g : AlgebraicClosure K → AlgebraicClosure K :=
    fun a ↦ Classical.choose (exists_eq_apply_of_ringHom φ hφ σ a)
  have hg : ∀ a, φ (g a) = σ (φ a) :=
    fun a ↦ Classical.choose_spec (exists_eq_apply_of_ringHom φ hφ σ a)
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    { toFun := g
      map_one' := φ.injective (by rw [hg, map_one, map_one])
      map_mul' := fun x y ↦ φ.injective (by rw [hg, map_mul, map_mul, map_mul, ← hg, ← hg])
      map_zero' := φ.injective (by rw [hg, map_zero, map_zero])
      map_add' := fun x y ↦ φ.injective (by rw [hg, map_add, map_add, map_add, ← hg, ← hg])
      commutes' := fun k ↦ φ.injective (by
        have hk : φ (algebraMap K (AlgebraicClosure K) k) =
            algebraMap L (AlgebraicClosure L) (algebraMap K L k) :=
          RingHom.congr_fun hφ k
        rw [hg, hk, σ.commutes]) }
  AlgEquiv.ofBijective f (f.normal_bijective K (AlgebraicClosure K) (AlgebraicClosure K))

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
  [ValuativeRel.IsHenselian K] [ValuativeRel.IsHenselian L] in
private theorem φ_restrictToAlgClosure (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L))
    (σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L) (a : AlgebraicClosure K) :
    φ (restrictToAlgClosure φ hφ σ a) = σ (φ a) :=
  Classical.choose_spec (exists_eq_apply_of_ringHom φ hφ σ a)

/-- `L.K^i ≤ L^i` inside `AlgebraicClosure L`. -/
private theorem adjoin_absoluteInertiaField_le (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    IntermediateField.adjoin L (φ '' (ValuativeRel.absoluteInertiaField K :
        Set (AlgebraicClosure K))) ≤
      ValuativeRel.absoluteInertiaField L := by
  let := ValuativeRel.absoluteValuativeRel L
  have hcomap := comap_absoluteValuativeRel_eq φ hφ
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  change φ x ∈ (ValuativeRel.valuation (AlgebraicClosure L)).valuationSubring.inertiaField L
  rw [ValuationSubring.mem_inertiaField_iff]
  have hx' : (∀ τ ∈ (letI := ValuativeRel.absoluteValuativeRel K;
      (ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.inertiaGroup K), τ x = x) ∧
      IsSeparable K x := by
    let := ValuativeRel.absoluteValuativeRel K
    exact ValuationSubring.mem_inertiaField_iff.mp hx
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · let τ := restrictToAlgClosure φ hφ σ
    have hτ : letI := ValuativeRel.absoluteValuativeRel K
        τ ∈ (ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.inertiaGroup K := by
      let := ValuativeRel.absoluteValuativeRel K
      rw [ValuationSubring.mem_inertiaGroup_iff]
      intro a ha
      have hφa : φ a ∈ (ValuativeRel.valuation (AlgebraicClosure L)).valuationSubring := by
        rw [Valuation.mem_valuationSubring_iff,
          ← map_one (ValuativeRel.valuation (AlgebraicClosure L)),
          ← (ValuativeRel.valuation (AlgebraicClosure L)).vle_iff_le]
        rw [Valuation.mem_valuationSubring_iff,
          ← map_one (ValuativeRel.valuation (AlgebraicClosure K)),
          ← (ValuativeRel.valuation (AlgebraicClosure K)).vle_iff_le] at ha
        change (ValuativeRel.absoluteValuativeRel K).vle a 1 at ha
        rw [← hcomap, ValuativeRel.comap_vle_iff, map_one] at ha
        exact ha
      have hnu := (ValuationSubring.mem_inertiaGroup_iff.mp hσ) (φ a) hφa
      have hlt : ValuativeRel.valuation (AlgebraicClosure L) (φ (τ a - a)) < 1 := by
        rw [map_sub, φ_restrictToAlgClosure]
        exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu
      rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one,
        ← map_one (ValuativeRel.valuation (AlgebraicClosure K)), ← not_le,
        ← (ValuativeRel.valuation (AlgebraicClosure K)).vle_iff_le]
      change ¬ (ValuativeRel.absoluteValuativeRel K).vle 1 (τ a - a)
      rw [← hcomap, ValuativeRel.comap_vle_iff, map_one]
      rw [← map_one (ValuativeRel.valuation (AlgebraicClosure L)), ← not_le,
        ← (ValuativeRel.valuation (AlgebraicClosure L)).vle_iff_le] at hlt
      exact hlt
    rw [← φ_restrictToAlgClosure φ hφ σ x, hx'.1 τ hτ]
  · have hsep_L : ((minpoly K x).map (algebraMap K L)).Separable := Polynomial.Separable.map hx'.2
    have hdvd : minpoly L (φ x) ∣ (minpoly K x).map (algebraMap K L) := by
      apply minpoly.dvd
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hφ, ← Polynomial.hom_eval₂,
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    exact hsep_L.of_dvd hdvd

/-- `L.K^r ≤ L^r` inside `AlgebraicClosure L`. -/
private theorem adjoin_absoluteRamificationField_le
    (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    IntermediateField.adjoin L (φ '' (ValuativeRel.absoluteRamificationField K :
        Set (AlgebraicClosure K))) ≤
      ValuativeRel.absoluteRamificationField L := by
  let := ValuativeRel.absoluteValuativeRel L
  have hcomap := comap_absoluteValuativeRel_eq φ hφ
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  change φ x ∈ (ValuativeRel.valuation (AlgebraicClosure L)).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff]
  have hx' : (∀ τ ∈ (letI := ValuativeRel.absoluteValuativeRel K;
      (ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.ramificationGroup K),
        τ x = x) ∧
      IsSeparable K x := by
    let := ValuativeRel.absoluteValuativeRel K
    exact ValuationSubring.mem_ramificationField_iff.mp hx
  refine ⟨fun σ hσ ↦ ?_, ?_⟩
  · let τ := restrictToAlgClosure φ hφ σ
    have hτ : letI := ValuativeRel.absoluteValuativeRel K
        τ ∈ (ValuativeRel.valuation (AlgebraicClosure K)).valuationSubring.ramificationGroup K := by
      let := ValuativeRel.absoluteValuativeRel K
      rw [ValuationSubring.mem_ramificationGroup_iff]
      intro a ha0
      have hφa0 : φ a ≠ 0 := by intro h0; exact ha0 (φ.injective (by simpa using h0))
      have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hσ) (φ a) hφa0
      have hlt : ValuativeRel.valuation (AlgebraicClosure L) (φ (τ a / a - 1)) < 1 := by
        rw [map_sub, map_div₀, map_one, φ_restrictToAlgClosure]
        exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp hnu
      rw [ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one,
        ← map_one (ValuativeRel.valuation (AlgebraicClosure K)), ← not_le,
        ← (ValuativeRel.valuation (AlgebraicClosure K)).vle_iff_le]
      change ¬ (ValuativeRel.absoluteValuativeRel K).vle 1 (τ a / a - 1)
      rw [← hcomap, ValuativeRel.comap_vle_iff, map_one]
      rw [← map_one (ValuativeRel.valuation (AlgebraicClosure L)), ← not_le,
        ← (ValuativeRel.valuation (AlgebraicClosure L)).vle_iff_le] at hlt
      exact hlt
    rw [← φ_restrictToAlgClosure φ hφ σ x, hx'.1 τ hτ]
  · have hsep_L : ((minpoly K x).map (algebraMap K L)).Separable := Polynomial.Separable.map hx'.2
    have hdvd : minpoly L (φ x) ∣ (minpoly K x).map (algebraMap K L) := by
      apply minpoly.dvd
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hφ, ← Polynomial.hom_eval₂,
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    exact hsep_L.of_dvd hdvd

/-- Any immediate subextension `E₀ ≤ E ≤ L^r` of a henselian field `L` is trivial (`E = E₀`),
by **Kuhlmann, Lemma 7.29**. -/
private theorem eq_of_isImmediate_le_absoluteRamificationField
    {E₀ E : IntermediateField L (AlgebraicClosure L)}
    (h0E : E₀ ≤ E) (hEL : E ≤ ValuativeRel.absoluteRamificationField L)
    (himm : letI := ValuativeRel.absoluteValuativeRel L
      letI := ValuativeRel.comap (algebraMap E₀ (AlgebraicClosure L))
      letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars h0E)
        (AlgebraicClosure L))
      haveI : ValuativeExtension E₀ (IntermediateField.extendScalars h0E) :=
        valuativeExtension_extendScalars h0E
      IsImmediate E₀ (IntermediateField.extendScalars h0E)) : E = E₀ := by
  let := ValuativeRel.absoluteValuativeRel L
  have := ValuativeRel.absoluteValuativeExtension L
  let := ValuativeRel.comap (algebraMap E₀ (AlgebraicClosure L))
  let EE := IntermediateField.extendScalars h0E
  let := ValuativeRel.comap (algebraMap EE (AlgebraicClosure L))
  have hE₀EE : ValuativeExtension E₀ EE := valuativeExtension_extendScalars h0E
  apply le_antisymm _ h0E
  intro x hx
  let K₁ : IntermediateField L (AlgebraicClosure L) :=
    (IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L))).restrictScalars L
  have h01 : E₀ ≤ K₁ := fun y hy ↦
    (IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L))).algebraMap_mem ⟨y, hy⟩
  have h1E : K₁ ≤ E := by
    intro y hy
    change y ∈ IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L)) at hy
    have hle : IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L)) ≤ EE := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z rfl
      exact hx
    exact hle hy
  let E₁ := IntermediateField.extendScalars h01
  have hfin : FiniteDimensional E₀ E₁ := by
    have hx_int : IsIntegral E₀ x := (Algebra.IsAlgebraic.isAlgebraic (R := E₀) x).isIntegral
    have hfin_adj : FiniteDimensional E₀
        (IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L))) :=
      IntermediateField.adjoin.finiteDimensional hx_int
    let e : IntermediateField.adjoin E₀ ({x} : Set (AlgebraicClosure L)) ≃ₐ[E₀] E₁ :=
      { toFun := fun z ↦ ⟨z.1, z.2⟩, invFun := fun z ↦ ⟨z.1, z.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
    exact e.toLinearEquiv.finiteDimensional
  let := ValuativeRel.comap (algebraMap E₁ (AlgebraicClosure L))
  have hE₀E₁ : ValuativeExtension E₀ E₁ := valuativeExtension_extendScalars h01
  let : Algebra E₁ EE := RingHom.toAlgebra (IntermediateField.inclusion h1E).toRingHom
  have : IsScalarTower E₀ E₁ EE := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hE₁EE : ValuativeExtension E₁ EE := ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
  have hdeg := finrank_eq_ramificationIdx_mul_inertiaDeg_of_le_absoluteRamificationField
    h01 (h1E.trans hEL)
  have he_surj : Function.Surjective (mapValueGroupWithZero E₀ E₁) := by
    intro γ
    obtain ⟨δ, hδ⟩ := himm.1 (mapValueGroupWithZero E₁ EE γ)
    refine ⟨δ, (mapValueGroupWithZero_strictMono (A := E₁) (B := EE)).injective ?_⟩
    rw [← hδ]
    exact congrArg (fun f : _ →*₀ _ ↦ f δ)
      (mapValueGroupWithZero_comp (K := E₀) (F := E₁) (L := EE))
  have hf_surj : Function.Surjective (algebraMap 𝓀[E₀] 𝓀[E₁]) := by
    intro α
    obtain ⟨β, hβ⟩ := himm.2 (algebraMap 𝓀[E₁] 𝓀[EE] α)
    refine ⟨β, (algebraMap 𝓀[E₁] 𝓀[EE]).injective ?_⟩
    rw [← hβ, ← IsScalarTower.algebraMap_apply 𝓀[E₀] 𝓀[E₁] 𝓀[EE]]
  have he1 : ramificationIdx E₀ E₁ = 1 := ramificationIdx_eq_one_iff.mpr he_surj
  have hf1 : inertiaDeg E₀ E₁ = 1 := by
    rw [ValuativeExtension.inertiaDeg]
    exact (LinearEquiv.ofBijective (Algebra.linearMap 𝓀[E₀] 𝓀[E₁])
      ⟨(algebraMap 𝓀[E₀] 𝓀[E₁]).injective, hf_surj⟩).symm.finrank_eq.trans
      (Module.finrank_self 𝓀[E₀])
  rw [he1, hf1, mul_one] at hdeg
  have hbot : E₁ = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    exact hdeg
  have hx_mem : x ∈ E₁ := IntermediateField.mem_adjoin_simple_self E₀ x
  rw [hbot] at hx_mem
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx_mem
  exact hc ▸ c.2

/-- If a monic polynomial over `F` splits in `F`, then every root of it in a field extension
`E / F` lies in the image of `algebraMap F E`. -/
private theorem exists_algebraMap_eq_of_splits_of_aeval_eq_zero {F E : Type*} [Field F] [Field E]
    [Algebra F E] {p : F[X]} (hp : p.Monic) (hsplit : p.Splits) {α : E}
    (hroot : Polynomial.aeval α p = 0) : ∃ β : F, algebraMap F E β = α := by
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  obtain ⟨s, hs⟩ := hsplit
  rw [hs, map_mul, map_multiset_prod, Multiset.map_map] at hroot
  have hlc : Polynomial.aeval α (Polynomial.C p.leadingCoeff) ≠ 0 := by
    rw [Polynomial.aeval_C, hp.leadingCoeff, map_one]
    exact one_ne_zero
  have hprod0 := (mul_eq_zero.mp hroot).resolve_left hlc
  obtain ⟨β, _, hβ⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  refine ⟨β, ?_⟩
  have : α - algebraMap F E β = 0 := by simpa [Function.comp] using hβ
  exact (sub_eq_zero.mp this).symm

/-- **Kuhlmann, Lemma 7.30** (`L^i = L.K^i`): for an immediate extension `(L / K, v)` of henselian
valued fields and any ring embedding `φ : AlgebraicClosure K →+* AlgebraicClosure L` extending
`algebraMap K L`, the absolute inertia field of `L` equals the compositum `L.φ(K^i)`. -/
theorem absoluteInertiaField_eq_adjoin_of_isImmediate (himm : IsImmediate K L)
    (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    ValuativeRel.absoluteInertiaField L =
      IntermediateField.adjoin L
        (φ '' (ValuativeRel.absoluteInertiaField K : Set (AlgebraicClosure K))) := by
  let := ValuativeRel.absoluteValuativeRel L
  have := ValuativeRel.absoluteValuativeExtension L
  let E₀ : IntermediateField L (AlgebraicClosure L) :=
    IntermediateField.adjoin L
      (φ '' (ValuativeRel.absoluteInertiaField K : Set (AlgebraicClosure K)))
  have h0L : E₀ ≤ ValuativeRel.absoluteInertiaField L := adjoin_absoluteInertiaField_le φ hφ
  refine eq_of_isImmediate_le_absoluteRamificationField h0L
    (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField L) ?_
  let := ValuativeRel.comap (algebraMap E₀ (AlgebraicClosure L))
  let Li := IntermediateField.extendScalars h0L
  let := ValuativeRel.comap (algebraMap Li (AlgebraicClosure L))
  have hE₀Li : ValuativeExtension E₀ Li := valuativeExtension_extendScalars h0L
  have hLE₀ : ValuativeExtension L E₀ := valuativeExtension_of_intermediateField E₀
  have hLLi : ValuativeExtension L Li := valuativeExtension_of_intermediateField _
  constructor
  · intro γ
    obtain ⟨δ, hδ⟩ := mapValueGroupWithZero_absoluteInertiaField_surjective L γ
    refine ⟨mapValueGroupWithZero L E₀ δ, ?_⟩
    rw [← hδ]
    exact congrArg (fun f : _ →*₀ _ ↦ f δ) (mapValueGroupWithZero_comp (K := L) (F := E₀) (L := Li))
  · intro α
    let := ValuativeRel.absoluteInertiaFieldValuativeRel K
    have hcomap := comap_absoluteValuativeRel_eq φ hφ
    let ψ : ValuativeRel.absoluteInertiaField K →+* E₀ :=
      { toFun := fun x ↦ ⟨φ x.1, IntermediateField.subset_adjoin L _ ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1)
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1) }
    let : Algebra (ValuativeRel.absoluteInertiaField K) E₀ := ψ.toAlgebra
    have hKiE₀ : ValuativeExtension (ValuativeRel.absoluteInertiaField K) E₀ :=
      ⟨fun x y ↦ by
        let := ValuativeRel.absoluteValuativeRel K
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        change (ValuativeRel.absoluteValuativeRel L).vle (φ x.1) (φ y.1) ↔
          (ValuativeRel.absoluteValuativeRel K).vle x.1 y.1
        rw [← hcomap, ValuativeRel.comap_vle_iff]⟩
    have hKKi : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) := by
      let := ValuativeRel.absoluteValuativeRel K
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    have hsep_Li : Algebra.IsSeparable 𝓀[L] 𝓀[Li] :=
      isSeparable_residueField_inertiaField (K := L) (L := AlgebraicClosure L)
    have hα_sep : IsSeparable 𝓀[L] α := hsep_Li.isSeparable 𝓀[L] α
    let eKL : 𝓀[K] ≃+* 𝓀[L] :=
      RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[L]) ⟨(algebraMap 𝓀[K] 𝓀[L]).injective, himm.2⟩
    let f₀ : 𝓀[K][X] := (minpoly 𝓀[L] α).map eKL.symm.toRingHom
    have hf₀_sep : f₀.Separable := Polynomial.Separable.map hα_sep
    have hSC : IsSepClosed 𝓀[ValuativeRel.absoluteInertiaField K] :=
      isSepClosed_residueField_absoluteInertiaField K
    have hsplit_Ki : (f₀.map (algebraMap 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K])).Splits :=
      IsSepClosed.splits_codomain _ hf₀_sep
    have hcomp_res : (algebraMap 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[E₀]).comp
        (algebraMap 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K]) =
        (algebraMap 𝓀[L] 𝓀[E₀]).comp (algebraMap 𝓀[K] 𝓀[L]) := by
      ext z
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
      change IsLocalRing.residue 𝒪[E₀] ⟨ψ (algebraMap K _ a.1), _⟩ =
        IsLocalRing.residue 𝒪[E₀] ⟨algebraMap L E₀ (algebraMap K L a.1), _⟩
      congr 1
      apply Subtype.ext
      apply Subtype.ext
      exact RingHom.congr_fun hφ a.1
    let pE : 𝓀[E₀][X] := (minpoly 𝓀[L] α).map (algebraMap 𝓀[L] 𝓀[E₀])
    have hpE_monic : pE.Monic := (minpoly.monic hα_sep.isIntegral).map _
    have hpE_split : pE.Splits := by
      have h1 : pE =
          (f₀.map (algebraMap 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K])).map
            (algebraMap 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[E₀]) := by
        dsimp only [pE]
        rw [Polynomial.map_map, hcomp_res, ← Polynomial.map_map]
        congr 1
        dsimp only [f₀]
        rw [Polynomial.map_map]
        have he : (algebraMap 𝓀[K] 𝓀[L]).comp eKL.symm.toRingHom = RingHom.id 𝓀[L] := by
          ext x; exact eKL.apply_symm_apply x
        rw [he, Polynomial.map_id]
      rw [h1]
      exact hsplit_Ki.map _
    have hpE_root : Polynomial.aeval α pE = 0 := by
      dsimp only [pE]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap 𝓀[E₀] 𝓀[Li]).comp (algebraMap 𝓀[L] 𝓀[E₀]) = algebraMap 𝓀[L] 𝓀[Li] :=
        (IsScalarTower.algebraMap_eq 𝓀[L] 𝓀[E₀] 𝓀[Li]).symm
      rw [hcomp]
      exact minpoly.aeval 𝓀[L] α
    exact exists_algebraMap_eq_of_splits_of_aeval_eq_zero hpE_monic hpE_split hpE_root

/-- **Kuhlmann, Lemma 7.30** (`L^r = L.K^r`): for an immediate extension `(L / K, v)` of henselian
valued fields and any ring embedding `φ : AlgebraicClosure K →+* AlgebraicClosure L` extending
`algebraMap K L`, the absolute ramification field of `L` equals the compositum `L.φ(K^r)`. -/
theorem absoluteRamificationField_eq_adjoin_of_isImmediate (himm : IsImmediate K L)
    (φ : AlgebraicClosure K →+* AlgebraicClosure L)
    (hφ : φ.comp (algebraMap K (AlgebraicClosure K)) =
      (algebraMap L (AlgebraicClosure L)).comp (algebraMap K L)) :
    ValuativeRel.absoluteRamificationField L =
      IntermediateField.adjoin L
        (φ '' (ValuativeRel.absoluteRamificationField K : Set (AlgebraicClosure K))) := by
  let := ValuativeRel.absoluteValuativeRel L
  have := ValuativeRel.absoluteValuativeExtension L
  let E₀ : IntermediateField L (AlgebraicClosure L) :=
    IntermediateField.adjoin L
      (φ '' (ValuativeRel.absoluteRamificationField K : Set (AlgebraicClosure K)))
  have h0L : E₀ ≤ ValuativeRel.absoluteRamificationField L :=
    adjoin_absoluteRamificationField_le φ hφ
  refine eq_of_isImmediate_le_absoluteRamificationField h0L le_rfl ?_
  let := ValuativeRel.comap (algebraMap E₀ (AlgebraicClosure L))
  let Lr := IntermediateField.extendScalars h0L
  let := ValuativeRel.comap (algebraMap Lr (AlgebraicClosure L))
  have hE₀Lr : ValuativeExtension E₀ Lr := valuativeExtension_extendScalars h0L
  have hLE₀ : ValuativeExtension L E₀ := valuativeExtension_of_intermediateField E₀
  have hLLr : ValuativeExtension L Lr := valuativeExtension_of_intermediateField _
  have hLrLbar : ValuativeExtension Lr (AlgebraicClosure L) := ValuativeExtension.of_comap Lr _
  constructor
  · intro γ
    by_cases hγ0 : γ = 0
    · exact ⟨0, by rw [hγ0, map_zero]⟩
    let γu : (ValuativeRel.ValueGroupWithZero Lr)ˣ := Units.mk0 γ hγ0
    have hmem : Units.map (mapValueGroupWithZero Lr (AlgebraicClosure L)).toMonoidHom γu ∈
        ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[L])
          (valueGroupSubgroup L (AlgebraicClosure L)) := by
      let := ValuativeRel.absoluteRamificationFieldValuativeRel L
      have : ValuativeExtension (ValuativeRel.absoluteRamificationField L) (AlgebraicClosure L) :=
        ValuativeExtension.of_comap _ _
      rw [← valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure L]
      exact ⟨γu, rfl⟩
    obtain ⟨m, hm_pos, hm_cop, ⟨uL, huL⟩⟩ := hmem
    obtain ⟨xK, hxK⟩ := himm.1 (uL : ValuativeRel.ValueGroupWithZero L)
    have hxK0 : xK ≠ 0 := by rintro rfl; rw [map_zero] at hxK; exact uL.ne_zero hxK.symm
    let uK : (ValuativeRel.ValueGroupWithZero K)ˣ := Units.mk0 xK hxK0
    have hchar : ringExpChar 𝓀[K] = ringExpChar 𝓀[L] := by
      have : ExpChar 𝓀[L] (ringExpChar 𝓀[K]) :=
        expChar_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective (ringExpChar 𝓀[K])
      exact (ringExpChar.eq 𝓀[L] (ringExpChar 𝓀[K])).symm
    let := ValuativeRel.absoluteRamificationFieldValuativeRel K
    have hKKr : ValuativeExtension K (ValuativeRel.absoluteRamificationField K) := by
      let := ValuativeRel.absoluteValuativeRel K
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    let uKr : (ValuativeRel.ValueGroupWithZero (ValuativeRel.absoluteRamificationField K))ˣ :=
      Units.map (mapValueGroupWithZero K (ValuativeRel.absoluteRamificationField K)).toMonoidHom uK
    obtain ⟨δKr, hδKr⟩ := isPPrimeDivisible_valueGroup_absoluteRamificationField K uKr
      hm_pos (hchar ▸ hm_cop)
    have hcomap := comap_absoluteValuativeRel_eq φ hφ
    let ψ : ValuativeRel.absoluteRamificationField K →+* E₀ :=
      { toFun := fun x ↦ ⟨φ x.1, IntermediateField.subset_adjoin L _ ⟨x.1, x.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one φ)
        map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1)
        map_zero' := Subtype.ext (map_zero φ)
        map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1) }
    let : Algebra (ValuativeRel.absoluteRamificationField K) E₀ := ψ.toAlgebra
    have hKrE₀ : ValuativeExtension (ValuativeRel.absoluteRamificationField K) E₀ :=
      ⟨fun x y ↦ by
        let := ValuativeRel.absoluteValuativeRel K
        rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
        change (ValuativeRel.absoluteValuativeRel L).vle (φ x.1) (φ y.1) ↔
          (ValuativeRel.absoluteValuativeRel K).vle x.1 y.1
        rw [← hcomap, ValuativeRel.comap_vle_iff]⟩
    let δE₀ : (ValuativeRel.ValueGroupWithZero E₀)ˣ :=
      Units.map (mapValueGroupWithZero (ValuativeRel.absoluteRamificationField K) E₀).toMonoidHom
        δKr
    refine ⟨δE₀.1, ?_⟩
    have hpow : (Units.map (mapValueGroupWithZero E₀ Lr).toMonoidHom δE₀) ^ m = γu ^ m := by
      apply Units.map_injective
        (f := (mapValueGroupWithZero Lr (AlgebraicClosure L)).toMonoidHom)
        (mapValueGroupWithZero_strictMono (A := Lr) (B := AlgebraicClosure L)).injective
      apply Units.ext
      rw [map_pow, map_pow, ← huL, Units.val_pow_eq_pow_val]
      change (mapValueGroupWithZero Lr (AlgebraicClosure L)
          (mapValueGroupWithZero E₀ Lr (mapValueGroupWithZero
            (ValuativeRel.absoluteRamificationField K) E₀ δKr.1))) ^ m =
        mapValueGroupWithZero L (AlgebraicClosure L) uL.1
      rw [← map_pow, ← map_pow, ← map_pow,
        show (δKr.1 : ValuativeRel.ValueGroupWithZero (ValuativeRel.absoluteRamificationField K)) ^
          m = mapValueGroupWithZero K (ValuativeRel.absoluteRamificationField K) xK from
            congrArg Units.val hδKr]
      obtain ⟨k, hk⟩ := ValuativeRel.valuation_surjective (K := K) xK
      rw [← hk, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
        mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
      have hkx : ValuativeRel.valuation L (algebraMap K L k) = uL.1 := by
        rw [← mapValueGroupWithZero_valuation, hk, hxK]
      rw [← hkx, mapValueGroupWithZero_valuation]
      congr 1
      exact RingHom.congr_fun hφ k
    have heq_u : Units.map (mapValueGroupWithZero E₀ Lr).toMonoidHom δE₀ = γu :=
      (pow_left_strictMono hm_pos.ne').injective hpow
    exact congrArg Units.val heq_u
  · have hLi_le : ValuativeRel.absoluteInertiaField L ≤ E₀ := by
      rw [absoluteInertiaField_eq_adjoin_of_isImmediate himm φ hφ, IntermediateField.adjoin_le_iff]
      exact Set.Subset.trans
        (Set.image_mono (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K))
        (IntermediateField.subset_adjoin L _)
    let := ValuativeRel.absoluteInertiaFieldValuativeRel L
    let : Algebra (ValuativeRel.absoluteInertiaField L) E₀ :=
      RingHom.toAlgebra (IntermediateField.inclusion hLi_le).toRingHom
    let : Algebra (ValuativeRel.absoluteInertiaField L) Lr :=
      RingHom.toAlgebra (IntermediateField.inclusion
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField L)).toRingHom
    have : IsScalarTower (ValuativeRel.absoluteInertiaField L) E₀ Lr :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hLiE₀ : ValuativeExtension (ValuativeRel.absoluteInertiaField L) E₀ :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    have hLiLr : ValuativeExtension (ValuativeRel.absoluteInertiaField L) Lr :=
      ⟨fun _ _ ↦ by rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]; rfl⟩
    intro α
    obtain ⟨β, hβ⟩ := residueField_absoluteRamificationField_surjective L α
    refine ⟨algebraMap 𝓀[ValuativeRel.absoluteInertiaField L] 𝓀[E₀] β, ?_⟩
    rw [← IsScalarTower.algebraMap_apply 𝓀[ValuativeRel.absoluteInertiaField L] 𝓀[E₀] 𝓀[Lr]]
    exact hβ

end Lemma730

end ValuativeExtension
