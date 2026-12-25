/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Ramification.AbsoluteProps

/-!
# Algebraic and valuative helpers for intersections with `K^i` and `K^r`

This file provides small, reusable helper lemmas for **Kuhlmann, Lemma 7.32**:

* `ValuativeRel.mem_of_aeval_minpoly_eq_zero_of_normal` : roots in `Ω` of `minpoly K x` for
  `x ∈ E` lie in `E` when `E / K` is normal.
* `ValuativeRel.normal_inf_of_normal` and `ValuativeRel.isGalois_inf_of_normal_of_isGalois` :
  for `N / K` normal and `E / K` Galois inside `Ω`, `(N ⊓ E) / K` is Galois.
* `ValuativeRel.isGalois_sup_over_left` : if `Ω / K` is normal and `E / K` is Galois inside `Ω`,
  then `(L ⊔ E) / L` is Galois.
* `ValuativeRel.finrank_sup_eq_finrank_inf_of_isGalois` : the Galois diamond degree identity
  `[L ⊔ E : L] = [E : L ⊓ E]` for finite Galois `E / K` inside a normal extension `Ω / K`
  (cf. Kuhlmann, Lemma 24.14).
* `ValuativeRel.decompositionField_eq_bot_of_isHenselian` : the decomposition field of any normal
  algebraic extension of a henselian valued field is `⊥`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7, Lemma 7.32.
-/

@[expose] public section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

section GaloisDiamond

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- If `E / K` is normal inside `Ω` and `x ∈ E`, then every root in `Ω` of `minpoly K (x : E)`
belongs to `E`. -/
theorem mem_of_aeval_minpoly_eq_zero_of_normal {E : IntermediateField K Ω} [Normal K E]
    (x : E) {y : Ω} (hy : Polynomial.aeval y (minpoly K x) = 0) : y ∈ E := by
  have hsplit : ((minpoly K x).map (algebraMap K E)).Splits := Normal.splits ‹Normal K E› x
  rw [Polynomial.splits_iff_exists_multiset] at hsplit
  obtain ⟨s, hs⟩ := hsplit
  have hmap : (minpoly K x).map (algebraMap K Ω) =
      ((minpoly K x).map (algebraMap K E)).map E.val.toRingHom := by
    rw [Polynomial.map_map]; rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap, hs, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
    Multiset.map_map] at hy
  have hlc : E.val ((minpoly K x).map (algebraMap K E)).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective,
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) x)).leadingCoeff, map_one, map_one]
    exact one_ne_zero
  have hprod0 := (mul_eq_zero.mp hy).resolve_left hlc
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  have hsub : y - r.1 = 0 := by simpa [Function.comp] using hr
  exact (sub_eq_zero.mp hsub).symm ▸ r.2

/-- If `N / K` is normal and `E / K` is normal inside `Ω`, then `(N ⊓ E) / K` is normal. -/
theorem normal_inf_of_normal {N E : IntermediateField K Ω} [Normal K N] [Normal K E] :
    Normal K (N ⊓ E : IntermediateField K Ω) := by
  have : Algebra.IsAlgebraic K (N ⊓ E : IntermediateField K Ω) := by
    refine ⟨fun x ↦ ?_⟩
    have hxN : IsAlgebraic K (⟨x.1, x.2.1⟩ : N) := Algebra.IsAlgebraic.isAlgebraic _
    have h1 := minpoly.algHom_eq (N ⊓ E : IntermediateField K Ω).val Subtype.val_injective x
    have h2 := minpoly.algHom_eq N.val Subtype.val_injective (⟨x.1, x.2.1⟩ : N)
    have hmin : minpoly K x = minpoly K (⟨x.1, x.2.1⟩ : N) := h1.symm.trans h2
    exact isAlgebraic_iff_isIntegral.mpr
      ⟨minpoly K x, by rw [hmin]; exact minpoly.monic hxN.isIntegral, minpoly.aeval K x⟩
  refine ⟨fun x ↦ ?_⟩
  have h1 := minpoly.algHom_eq (N ⊓ E : IntermediateField K Ω).val Subtype.val_injective x
  have h2 := minpoly.algHom_eq N.val Subtype.val_injective (⟨x.1, x.2.1⟩ : N)
  have h3 := minpoly.algHom_eq E.val Subtype.val_injective (⟨x.1, x.2.2⟩ : E)
  have hminN : minpoly K x = minpoly K (⟨x.1, x.2.1⟩ : N) := h1.symm.trans h2
  have hminE : minpoly K x = minpoly K (⟨x.1, x.2.2⟩ : E) := h1.symm.trans h3
  have hsplitN : ((minpoly K x).map (algebraMap K N)).Splits := by
    rw [hminN]; exact Normal.splits ‹Normal K N› ⟨x.1, x.2.1⟩
  rw [Polynomial.splits_iff_exists_multiset] at hsplitN ⊢
  obtain ⟨s, hs⟩ := hsplitN
  have hs_mem : ∀ r ∈ s, (r : Ω) ∈ (N ⊓ E : IntermediateField K Ω) := by
    intro r hr
    refine ⟨r.2, ?_⟩
    have hr_root : ((minpoly K x).map (algebraMap K N)).eval r = 0 := by
      rw [hs, Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
      have h0 : (0 : N) ∈ s.map (Polynomial.eval r ∘ fun a ↦ Polynomial.X - Polynomial.C a) :=
        Multiset.mem_map.mpr ⟨r, hr, by simp⟩
      rw [Multiset.prod_eq_zero h0, mul_zero]
    have hr_aeval : Polynomial.aeval (r : Ω) (minpoly K (⟨x.1, x.2.2⟩ : E)) = 0 := by
      rw [← hminE, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have hmap : (minpoly K x).map (algebraMap K Ω) =
          ((minpoly K x).map (algebraMap K N)).map N.val.toRingHom := by
        rw [Polynomial.map_map]; rfl
      rw [hmap]
      change Polynomial.eval (N.val.toRingHom r)
        (Polynomial.map N.val.toRingHom ((minpoly K x).map (algebraMap K N))) = 0
      rw [Polynomial.eval_map_apply, hr_root, map_zero]
    exact mem_of_aeval_minpoly_eq_zero_of_normal (⟨x.1, x.2.2⟩ : E) hr_aeval
  let s' : Multiset (N ⊓ E : IntermediateField K Ω) :=
    s.pmap (fun r hr ↦ ⟨r.1, hs_mem r hr⟩) (fun _ h ↦ h)
  refine ⟨s', ?_⟩
  apply Polynomial.map_injective (N ⊓ E : IntermediateField K Ω).val.toRingHom
    Subtype.val_injective
  have hmap :
      ((minpoly K x).map (algebraMap K (N ⊓ E : IntermediateField K Ω))).map
        (N ⊓ E : IntermediateField K Ω).val.toRingHom =
      ((minpoly K x).map (algebraMap K N)).map N.val.toRingHom := by
    rw [Polynomial.map_map, Polynomial.map_map]; rfl
  rw [hmap, hs, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod,
    Multiset.map_map]
  congr 1
  · congr 1
    simp only [Polynomial.leadingCoeff_map_of_injective (algebraMap K _).injective,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    change (N ⊓ E : IntermediateField K Ω).val (algebraMap K _ _) = N.val (algebraMap K N _)
    rw [AlgHom.commutes, AlgHom.commutes]
  · congr 1
    dsimp only [s']
    rw [Multiset.map_pmap]
    simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact (Multiset.pmap_eq_map (p := (· ∈ s))
      (fun r : N ↦ Polynomial.X - Polynomial.C (r : Ω)) s (fun _ h ↦ h)).symm

/-- If `N / K` is normal and `E / K` is Galois inside `Ω`, then `(N ⊓ E) / K` is Galois. -/
theorem isGalois_inf_of_normal_of_isGalois {N E : IntermediateField K Ω}
    [Normal K N] [IsGalois K E] :
    IsGalois K (N ⊓ E : IntermediateField K Ω) := by
  have : Normal K (N ⊓ E : IntermediateField K Ω) := normal_inf_of_normal
  have : Algebra.IsSeparable K (N ⊓ E : IntermediateField K Ω) := by
    refine ⟨fun x ↦ ?_⟩
    have hsep := Algebra.IsSeparable.isSeparable K (⟨x.1, x.2.2⟩ : E)
    have h1 := minpoly.algHom_eq (N ⊓ E : IntermediateField K Ω).val Subtype.val_injective x
    have h2 := minpoly.algHom_eq E.val Subtype.val_injective (⟨x.1, x.2.2⟩ : E)
    have hmin : minpoly K x = minpoly K (⟨x.1, x.2.2⟩ : E) := h1.symm.trans h2
    rwa [IsSeparable, hmin]
  exact ⟨⟩

/-- In a finite Galois extension `E / F`, a subgroup whose fixed field is `⊥` equals `⊤`. -/
private theorem eq_top_of_fixedField_eq_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E] (H : Subgroup (E ≃ₐ[F] E))
    (h : IntermediateField.fixedField H = ⊥) : H = ⊤ := by
  have hcard : Nat.card H = Nat.card (E ≃ₐ[F] E) := by
    have h1 : Module.finrank (IntermediateField.fixedField H) E = Nat.card H :=
      IntermediateField.finrank_fixedField_eq_card H
    have hfin_bot : Module.finrank F (IntermediateField.fixedField H) = 1 := by
      rw [h, IntermediateField.finrank_bot]
    have h2 := Module.finrank_mul_finrank F (IntermediateField.fixedField H) E
    rw [hfin_bot, one_mul] at h2
    rw [← h1, h2, IsGalois.card_aut_eq_finrank F E]
  have : Finite (E ≃ₐ[F] E) := Finite.of_fintype _
  exact Subgroup.eq_top_of_card_eq H hcard

/-- If `Ω / K` is normal and `E / K` is Galois inside `Ω`, then `(L ⊔ E) / L` is Galois. -/
theorem isGalois_sup_over_left [Normal K Ω] (L E : IntermediateField K Ω) [IsGalois K E] :
    IsGalois L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) := by
  let LE : IntermediateField L Ω := IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)
  have hLE_le_sep : LE ≤ separableClosure L Ω := by
    have hsup : L ⊔ E ≤ (separableClosure L Ω).restrictScalars K := by
      refine sup_le ?_ ?_
      · intro y hy
        exact (separableClosure L Ω).algebraMap_mem ⟨y, hy⟩
      · intro y hy
        change IsSeparable L y
        have hK : IsSeparable K (⟨y, hy⟩ : E) := Algebra.IsSeparable.isSeparable K (⟨y, hy⟩ : E)
        have hKΩ : IsSeparable K y := by
          rwa [IsSeparable, ← minpoly.algHom_eq E.val Subtype.val_injective (⟨y, hy⟩ : E)] at hK
        exact IsSeparable.tower_top L hKΩ
    exact fun y hy ↦ hsup hy
  have : Algebra.IsSeparable L LE := by
    refine ⟨fun x ↦ ?_⟩
    have hx : IsSeparable L x.1 := mem_separableClosure_iff.mp (hLE_le_sep x.2)
    rw [IsSeparable, ← minpoly.algHom_eq LE.val Subtype.val_injective x]
    exact hx
  have : Normal L Ω := Normal.tower_top_of_normal K L Ω
  have hstab : ∀ σ : Ω ≃ₐ[L] Ω, LE.map σ.toAlgHom = LE := by
    intro σ
    have hle : ∀ τ : Ω ≃ₐ[L] Ω, LE.map τ.toAlgHom ≤ LE := by
      intro τ
      have hsup : L ⊔ E ≤ (LE.comap τ.toAlgHom).restrictScalars K := by
        refine sup_le ?_ ?_
        · intro y hy
          change τ y ∈ L ⊔ E
          have hτy : τ y = y := τ.commutes ⟨y, hy⟩
          rw [hτy]
          exact (le_sup_left : L ≤ L ⊔ E) hy
        · intro y hy
          change τ y ∈ L ⊔ E
          have hroot : Polynomial.aeval (τ y) (minpoly K (⟨y, hy⟩ : E)) = 0 := by
            have h1 : Polynomial.aeval y (minpoly K (⟨y, hy⟩ : E)) = 0 := by
              rw [← minpoly.algHom_eq E.val Subtype.val_injective (⟨y, hy⟩ : E)]
              exact minpoly.aeval K y
            have h2 := congrArg (τ.restrictScalars K) h1
            rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h2
          exact (le_sup_right : E ≤ L ⊔ E)
            (mem_of_aeval_minpoly_eq_zero_of_normal (⟨y, hy⟩ : E) hroot)
      rintro _ ⟨y, hy, rfl⟩
      exact hsup hy
    refine le_antisymm (hle σ) fun y hy ↦ ?_
    exact (IntermediateField.mem_map _).mpr
      ⟨σ.symm y, hle σ.symm ⟨y, hy, rfl⟩, σ.apply_symm_apply y⟩
  have : Normal L LE := by
    refine ⟨fun x ↦ ?_⟩
    have hmin_eq : minpoly L x = minpoly L (x.1 : Ω) :=
      (minpoly.algHom_eq LE.val Subtype.val_injective x).symm
    have hsplits_Ω : ((minpoly L x).map (algebraMap L Ω)).Splits := by
      rw [hmin_eq]
      exact Normal.splits ‹Normal L Ω› (x.1 : Ω)
    rw [Polynomial.splits_iff_exists_multiset] at hsplits_Ω ⊢
    obtain ⟨s, hs⟩ := hsplits_Ω
    have hs_mem : ∀ y ∈ s, y ∈ LE := by
      intro y hy
      have hy_root : ((minpoly L x).map (algebraMap L Ω)).eval y = 0 := by
        rw [hs, Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : Ω) ∈ s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      have hy_aeval : Polynomial.aeval y (minpoly L (x.1 : Ω)) = 0 := by
        rw [← hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hy_root
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := L) (x.1 : Ω)) hy_aeval
      have hmem : y ∈ LE.map σ.toAlgHom := (IntermediateField.mem_map _).mpr ⟨x.1, x.2, hσ⟩
      rwa [hstab σ] at hmem
    let sE : Multiset LE := s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h)
    refine ⟨sE, ?_⟩
    apply Polynomial.map_injective (algebraMap LE Ω) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq L LE Ω, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      simp [Polynomial.leadingCoeff_map_of_injective (algebraMap L LE).injective]
    · congr 1
      symm
      dsimp only [sE]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Multiset.pmap_eq_map (p := (· ∈ s)) (fun r ↦ Polynomial.X - Polynomial.C r) s
        (fun _ h ↦ h)
  exact ⟨⟩

/-- Galois diamond degree identity (cf. Kuhlmann, Lemma 24.14): if `Ω / K` is normal, `E / K` is a
finite Galois intermediate field of `Ω / K`, and `L ⊔ E` is finite over `L`, then
`[L ⊔ E : L] = [E : L ⊓ E]`. -/
theorem finrank_sup_eq_finrank_inf_of_isGalois [Normal K Ω] (L E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E]
    [FiniteDimensional L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E))] :
    Module.finrank L (IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)) =
      Module.finrank (L ⊓ E : IntermediateField K Ω)
        (IntermediateField.extendScalars (inf_le_right : L ⊓ E ≤ E)) := by
  let E₀ : IntermediateField K Ω := L ⊓ E
  let EE : IntermediateField E₀ Ω := IntermediateField.extendScalars (inf_le_right : E₀ ≤ E)
  let LE : IntermediateField L Ω := IntermediateField.extendScalars (le_sup_left : L ≤ L ⊔ E)
  have : IsGalois L LE := isGalois_sup_over_left L E
  let : Algebra E₀ E :=
    RingHom.toAlgebra (IntermediateField.inclusion (inf_le_right : E₀ ≤ E)).toRingHom
  have : IsScalarTower K E₀ E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eEE : E ≃ₐ[E₀] EE :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have : IsGalois E₀ EE := by
    have : IsGalois E₀ E := IsGalois.tower_top_of_isGalois K E₀ E
    exact IsGalois.of_algEquiv eEE
  have : FiniteDimensional E₀ EE := by
    have : FiniteDimensional E₀ E := Module.Finite.of_restrictScalars_finite K E₀ E
    exact eEE.toLinearEquiv.finiteDimensional
  have hpres : ∀ (σ : LE ≃ₐ[L] LE) (x : EE),
      (σ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩).1 ∈ E := by
    intro σ x
    let xLE : LE := ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩
    let xE : E := ⟨x.1, x.2⟩
    have h1 := minpoly.algHom_eq (LE.val.restrictScalars K) Subtype.val_injective xLE
    have h2 := minpoly.algHom_eq E.val Subtype.val_injective xE
    have hmin : minpoly K xLE = minpoly K xE := h1.symm.trans h2
    have hroot : Polynomial.aeval (σ xLE) (minpoly K xE) = 0 := by
      have h0 : Polynomial.aeval xLE (minpoly K xE) = 0 := by rw [← hmin, minpoly.aeval]
      have h0' := congrArg (σ.restrictScalars K) h0
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h0'
    have hrootΩ : Polynomial.aeval (σ xLE).1 (minpoly K xE) = 0 := by
      have h0' := congrArg (LE.val.restrictScalars K) hroot
      rwa [map_zero, ← Polynomial.aeval_algHom_apply] at h0'
    exact mem_of_aeval_minpoly_eq_zero_of_normal xE hrootΩ
  let toLE : EE → LE := fun x ↦ ⟨x.1, (le_sup_right : E ≤ L ⊔ E) x.2⟩
  let res : (LE ≃ₐ[L] LE) →* (EE ≃ₐ[E₀] EE) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ (toLE x)).1, hpres σ x⟩
          invFun := fun x ↦ ⟨(σ.symm (toLE x)).1, hpres σ.symm x⟩
          left_inv := fun x ↦ Subtype.ext (congrArg (Subtype.val : LE → Ω)
            (σ.symm_apply_apply (toLE x)))
          right_inv := fun x ↦ Subtype.ext (congrArg (Subtype.val : LE → Ω)
            (σ.apply_symm_apply (toLE x)))
          map_mul' := fun x y ↦ Subtype.ext (congrArg (Subtype.val : LE → Ω)
            (map_mul σ (toLE x) (toLE y)))
          map_add' := fun x y ↦ Subtype.ext (congrArg (Subtype.val : LE → Ω)
            (map_add σ (toLE x) (toLE y)))
          commutes' := fun c ↦ by
            apply Subtype.ext
            have hc : toLE (algebraMap E₀ EE c) = algebraMap L LE ⟨c.1, c.2.1⟩ := rfl
            change (σ (toLE (algebraMap E₀ EE c))).1 = c.1
            rw [hc, σ.commutes]
            rfl }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  have hres_inj : Function.Injective res := by
    intro σ τ hστ
    have hfix : σ⁻¹ * τ = 1 := by
      have hE : ∀ x (hx : x ∈ E), ((σ⁻¹ * τ) ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩).1 = x := by
        intro x hx
        have h1 : res σ ⟨x, hx⟩ = res τ ⟨x, hx⟩ := congrArg (fun f ↦ f ⟨x, hx⟩) hστ
        have h2 : τ ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ =
            σ ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩ :=
          Subtype.ext (congrArg (Subtype.val : EE → Ω) h1).symm
        change (σ.symm (τ ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩)).1 = x
        rw [h2, σ.symm_apply_apply]
      have hL : ∀ x (hx : x ∈ L), ((σ⁻¹ * τ) ⟨x, (le_sup_left : L ≤ L ⊔ E) hx⟩).1 = x :=
        fun x hx ↦ congrArg (Subtype.val : LE → Ω) ((σ⁻¹ * τ).commutes ⟨x, hx⟩)
      let F : IntermediateField K Ω :=
        ((IntermediateField.fixedField (Subgroup.zpowers (σ⁻¹ * τ))).restrictScalars K).map
          (LE.val.restrictScalars K)
      have hsup : L ⊔ E ≤ F := by
        refine sup_le ?_ ?_
        · intro x hx
          let a : LE := ⟨x, (le_sup_left : L ≤ L ⊔ E) hx⟩
          refine ⟨a, ?_, rfl⟩
          change a ∈ IntermediateField.fixedField (Subgroup.zpowers (σ⁻¹ * τ))
          rw [IntermediateField.mem_fixedField_iff]
          intro ρ hρ
          exact (Subgroup.zpowers_le (H := MulAction.stabilizer (LE ≃ₐ[L] LE) a)).mpr
            (Subtype.ext (hL x hx)) hρ
        · intro x hx
          let a : LE := ⟨x, (le_sup_right : E ≤ L ⊔ E) hx⟩
          refine ⟨a, ?_, rfl⟩
          change a ∈ IntermediateField.fixedField (Subgroup.zpowers (σ⁻¹ * τ))
          rw [IntermediateField.mem_fixedField_iff]
          intro ρ hρ
          exact (Subgroup.zpowers_le (H := MulAction.stabilizer (LE ≃ₐ[L] LE) a)).mpr
            (Subtype.ext (hE x hx)) hρ
      ext x
      obtain ⟨y, hy, hyx⟩ := hsup x.2
      have hy_eq : y = x := Subtype.ext hyx
      subst hy_eq
      exact congrArg (Subtype.val : LE → Ω) ((IntermediateField.mem_fixedField_iff _ _).mp hy
        (σ⁻¹ * τ) (Subgroup.mem_zpowers _))
    exact inv_mul_eq_one.mp hfix
  have hres_surj : Function.Surjective res := by
    have hbot : IntermediateField.fixedField res.range = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      have hxL : toLE x ∈ IntermediateField.fixedField (⊤ : Subgroup (LE ≃ₐ[L] LE)) := by
        rw [IntermediateField.mem_fixedField_iff]
        intro σ _
        exact Subtype.ext (congrArg (Subtype.val : EE → Ω) (hx (res σ) ⟨σ, rfl⟩))
      rw [IsGalois.fixedField_top] at hxL
      obtain ⟨l, hl⟩ := IntermediateField.mem_bot.mp hxL
      have hxl : x.1 ∈ E₀ := ⟨(congrArg Subtype.val hl) ▸ l.2, x.2⟩
      exact IntermediateField.mem_bot.mpr ⟨⟨x.1, hxl⟩, Subtype.ext rfl⟩
    have htop : res.range = ⊤ := eq_top_of_fixedField_eq_bot res.range hbot
    intro τ
    have hmem : τ ∈ res.range := htop ▸ Subgroup.mem_top τ
    exact hmem
  have hcard : Nat.card (LE ≃ₐ[L] LE) = Nat.card (EE ≃ₐ[E₀] EE) :=
    Nat.card_congr (Equiv.ofBijective res ⟨hres_inj, hres_surj⟩)
  rw [← IsGalois.card_aut_eq_finrank L LE, ← IsGalois.card_aut_eq_finrank E₀ EE, hcard]

end GaloisDiamond

section HenselianHelpers

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

/-- For a henselian field `K` and any normal algebraic extension `N / K`, the decomposition field
of `N / K` is `⊥`. -/
theorem decompositionField_eq_bot_of_isHenselian
    {N : Type*} [Field N] [Algebra K N] [Normal K N]
    [ValuativeRel N] [ValuativeExtension K N] :
    decompositionField K (L := N) = ⊥ := by
  have := IsHenselian.subsingleton_extensions (K := K) (L := N)
  let w : extensions K N := ⟨‹ValuativeRel N›, ‹ValuativeExtension K N›⟩
  have htop : (valuation N).valuationSubring.decompositionSubgroup K = ⊤ :=
    (ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top
      (A := (valuation K).valuationSubring) (B := (valuation N).valuationSubring)
      (extensionsEquivLyingOver K N w).2).mp
      ((extensionsEquivLyingOver K N).subsingleton_congr.mp inferInstance)
  change (valuation N).valuationSubring.decompositionField K = ⊥
  rw [ValuationSubring.decompositionField, htop]
  ext x
  simp only [IntermediateField.mem_inf, IntermediateField.mem_fixedField_iff, Subgroup.mem_top,
    forall_const, IntermediateField.mem_bot]
  constructor
  · rintro ⟨hx_fix, hx_sep⟩
    have hgal : IsGalois K (separableClosure K N) := inferInstance
    have hx_top : (⟨x, hx_sep⟩ : separableClosure K N) ∈ IntermediateField.fixedField
        (⊤ : Subgroup (separableClosure K N ≃ₐ[K] separableClosure K N)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro τ _
      let σ : N ≃ₐ[K] N := τ.liftNormal N
      have h1 := hx_fix σ
      have h2 : (τ ⟨x, hx_sep⟩ : N) = σ x :=
        (AlgEquiv.liftNormal_commutes τ N ⟨x, hx_sep⟩).symm
      exact Subtype.ext (h2.trans h1)
    have hfixed_top : IntermediateField.fixedField
        (⊤ : Subgroup (separableClosure K N ≃ₐ[K] separableClosure K N)) = ⊥ := by
      rw [← IntermediateField.fixingSubgroup_bot]
      exact InfiniteGalois.fixedField_fixingSubgroup ⊥
    rw [hfixed_top] at hx_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hx_top
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨fun σ ↦ σ.commutes c, (separableClosure K N).algebraMap_mem c⟩

end HenselianHelpers

end ValuativeRel
