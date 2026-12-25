/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Henselization

/-!
# Relative separable closure and universal property of `henselization w₀`

This file proves:

* `ValuativeRel.IsHenselian.of_ringEquiv` : henselianity transfers backward across
  valuation-preserving ring equivalences (in arbitrary universes).
* `ValuativeRel.isHenselian_separableClosure` : the relative separable-algebraic closure of `K`
  in any henselian valued extension `F` is again henselian (Kuhlmann, Corollary 7.38).
* `ValuativeRel.existsUnique_algHom_of_henselization` : for every henselian valuative extension
  `F` of `K` (not necessarily algebraic, in any universe), there is a unique valuation-preserving
  `K`-algebra homomorphism `henselization w₀ →ₐ[K] F` (Kuhlmann, Theorem 7.39).

The intrinsic predicate `ValuativeRel.IsHenselization` and uniqueness of henselizations are
developed in `ValuationTheory.Henselian.IsHenselization`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.8, Corollary 7.38 and Theorem 7.39.
-/

@[expose] public section

open Polynomial
open scoped ValuativeRel

universe u v

namespace ValuativeRel

private theorem mem_integer_iff_vle_one {K : Type*} [Field K] [ValuativeRel K] (x : K) :
    x ∈ 𝒪[K] ↔ x ≤ᵥ 1 := by
  change valuation K x ≤ 1 ↔ x ≤ᵥ 1
  rw [← map_one (valuation K), (valuation K).vle_iff_le]

private theorem isUnit_integer_iff_one_vle {K : Type*} [Field K] [ValuativeRel K] (x : 𝒪[K]) :
    IsUnit x ↔ (1 : K) ≤ᵥ (x : K) := by
  constructor
  · rintro ⟨u, rfl⟩
    have hmul : (u.inv : K) * (u.val : K) = 1 := congrArg Subtype.val u.inv_val
    have hinv : (u.inv : K) ≤ᵥ 1 := (mem_integer_iff_vle_one _).mp u.inv.2
    have h1 := ValuativeRel.mul_vle_mul_left hinv (u.val : K)
    rwa [hmul, one_mul] at h1
  · intro h
    have hx0 : (x : K) ≠ 0 := fun h0 ↦ zero_vlt_one (h0 ▸ h)
    have hinv : (x : K)⁻¹ ≤ᵥ 1 := by
      have h1 := ValuativeRel.mul_vle_mul_left h (x : K)⁻¹
      rwa [one_mul, mul_inv_cancel₀ hx0] at h1
    exact isUnit_iff_exists_inv.mpr
      ⟨⟨(x : K)⁻¹, (mem_integer_iff_vle_one _).mpr hinv⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩

private theorem mem_maximalIdeal_integer_iff_vlt_one {K : Type*} [Field K] [ValuativeRel K]
    (x : 𝒪[K]) : x ∈ IsLocalRing.maximalIdeal 𝒪[K] ↔ (x : K) <ᵥ 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_integer_iff_one_vle, not_vle]

private theorem isSeparable_of_aeval_derivative_ne_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {f : K[X]} {x : L} (hf : f ≠ 0) (hx : aeval x f = 0)
    (hderiv : aeval x f.derivative ≠ 0) : IsSeparable K x := by
  have hint : IsIntegral K x := isAlgebraic_iff_isIntegral.mp ⟨f, hf, hx⟩
  obtain ⟨q, hq⟩ := minpoly.dvd K x hx
  have hd : (minpoly K x).derivative ≠ 0 := by
    intro h0
    have := congrArg (aeval x ∘ derivative) hq
    simp only [Function.comp_apply, derivative_mul, h0, zero_mul, zero_add, map_mul,
      minpoly.aeval, zero_mul] at this
    exact hderiv this
  have hndvd : ¬ (minpoly K x) ∣ (minpoly K x).derivative := fun hdvd ↦
    not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hd)
      (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hint).ne')
  exact (minpoly.irreducible hint).coprime_iff_not_dvd.mpr hndvd

/-- Henselianity transfers backward along a valuation-preserving ring equivalence (in arbitrary
universes). -/
theorem IsHenselian.of_ringEquiv {K : Type u} {L : Type v} [Field K] [Field L]
    [wK : ValuativeRel K] [ValuativeRel L] [IsHenselian L] (e : K ≃+* L)
    (he : ValuativeRel.comap e.toRingHom = wK) : IsHenselian K := by
  have hvle (x y : K) : e x ≤ᵥ e y ↔ x ≤ᵥ y := by
    change e.toRingHom x ≤ᵥ e.toRingHom y ↔ x ≤ᵥ y
    rw [← comap_vle_iff e.toRingHom, he]
  let i : 𝒪[K] ≃+* 𝒪[L] :=
    { toFun := fun x ↦ ⟨e x.1, (mem_integer_iff_vle_one _).mpr <| by
        simpa [map_one] using (hvle x.1 1).mpr ((mem_integer_iff_vle_one _).mp x.2)⟩
      invFun := fun y ↦ ⟨e.symm y.1, (mem_integer_iff_vle_one _).mpr <| by
        have h : e (e.symm y.1) ≤ᵥ e 1 := by
          simpa [map_one] using (mem_integer_iff_vle_one _).mp y.2
        exact (hvle _ 1).mp h⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  refine ⟨⟨fun f hf a₀ ha₀ hderiv ↦ ?_⟩⟩
  let g : 𝒪[L][X] := f.map i.toRingHom
  have hmax (x : 𝒪[K]) : i x ∈ IsLocalRing.maximalIdeal 𝒪[L] ↔
      x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [mem_maximalIdeal_integer_iff_vlt_one, mem_maximalIdeal_integer_iff_vlt_one,
      ← not_vle, ← not_vle]
    exact not_congr (by simpa [i, map_one] using hvle 1 x.1)
  have hga₀ : g.eval (i a₀) ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    have h1 : g.eval (i a₀) = i (f.eval a₀) := eval_map_apply i.toRingHom a₀
    rw [h1, hmax]
    exact ha₀
  have hgderiv : IsUnit (g.derivative.eval (i a₀)) := by
    have h1 : g.derivative.eval (i a₀) = i (f.derivative.eval a₀) := by
      rw [show g.derivative = f.derivative.map i.toRingHom from derivative_map f _]
      exact eval_map_apply i.toRingHom a₀
    rw [h1]
    exact hderiv.map i.toRingHom
  obtain ⟨b, hb_root, hb_sub⟩ := HenselianLocalRing.is_henselian g (hf.map _) (i a₀) hga₀ hgderiv
  refine ⟨i.symm b, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def] at hb_root ⊢
    apply i.injective
    have h1 : g.eval (i (i.symm b)) = i (f.eval (i.symm b)) := eval_map_apply i.toRingHom (i.symm b)
    rw [i.apply_symm_apply, hb_root] at h1
    rw [map_zero, ← h1]
  · rw [← hmax, map_sub, i.apply_symm_apply]
    exact hb_sub

/-- **Kuhlmann, Corollary 7.38**: the relative separable-algebraic closure of `K` in any henselian
valued extension `F` (of arbitrary transcendence degree and in any universe) is again henselian. -/
theorem isHenselian_separableClosure (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F]
    [ValuativeRel F] [IsHenselian F] :
    letI := ValuativeRel.comap (algebraMap (separableClosure K F) F)
    IsHenselian (separableClosure K F) := by
  let E := separableClosure K F
  let := ValuativeRel.comap (algebraMap E F)
  let i : 𝒪[E] →+* 𝒪[F] :=
    ((algebraMap E F).comp 𝒪[E].subtype).codRestrict 𝒪[F] fun x ↦ by
      have hx : x.1 ≤ᵥ (1 : E) := (mem_integer_iff_vle_one _).mp x.2
      rw [comap_vle_iff, map_one] at hx
      exact (mem_integer_iff_vle_one _).mpr hx
  have hi_inj : Function.Injective i := fun x y h ↦
    Subtype.ext ((algebraMap E F).injective (congrArg (fun z : 𝒪[F] ↦ (z : F)) h))
  have hi_max (x : 𝒪[E]) : i x ∈ IsLocalRing.maximalIdeal 𝒪[F] ↔
      x ∈ IsLocalRing.maximalIdeal 𝒪[E] := by
    rw [mem_maximalIdeal_integer_iff_vlt_one, mem_maximalIdeal_integer_iff_vlt_one,
      ← not_vle, ← not_vle]
    exact not_congr (by
      simpa [i, map_one] using (comap_vle_iff (algebraMap E F) (x := 1) (y := x.1)).symm)
  refine ⟨⟨fun f hf a₀ ha₀ hderiv ↦ ?_⟩⟩
  have hfa₀ : (f.map i).eval (i a₀) ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
    rw [eval_map_apply i a₀, hi_max]
    exact ha₀
  have hfderiv : IsUnit ((f.map i).derivative.eval (i a₀)) := by
    rw [derivative_map, eval_map_apply i a₀]
    exact hderiv.map i
  obtain ⟨b, hb_root, hb_sub⟩ :=
    HenselianLocalRing.is_henselian (f.map i) (hf.map i) (i a₀) hfa₀ hfderiv
  have hb_deriv_unit : IsUnit ((f.map i).derivative.eval b) := by
    have hres_eq : IsLocalRing.residue 𝒪[F] b = IsLocalRing.residue 𝒪[F] (i a₀) := by
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      exact hb_sub
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at hfderiv ⊢
    have heval_res (x : 𝒪[F]) :
        IsLocalRing.residue 𝒪[F] ((f.map i).derivative.eval x) =
          ((f.map i).derivative.map (IsLocalRing.residue 𝒪[F])).eval
            (IsLocalRing.residue 𝒪[F] x) :=
      (eval_map_apply (IsLocalRing.residue 𝒪[F]) x).symm
    rw [heval_res b, hres_eq, ← heval_res (i a₀)]
    exact hfderiv
  have hb_mem_E : (b : F) ∈ E := by
    let fE : E[X] := f.map 𝒪[E].subtype
    have hfE_ne : fE ≠ 0 := (hf.map _).ne_zero
    have hf_mapF : fE.map (algebraMap E F) = (f.map i).map 𝒪[F].subtype := by
      simp only [fE, map_map]
      rfl
    have hrootF : aeval (b : F) fE = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, hf_mapF]
      change ((f.map i).map 𝒪[F].subtype).eval (𝒪[F].subtype b) = 0
      rw [eval_map_apply 𝒪[F].subtype b, hb_root, map_zero]
    have hderivF : aeval (b : F) fE.derivative ≠ 0 := by
      intro h0
      rw [aeval_def, eval₂_eq_eval_map, ← derivative_map, hf_mapF, derivative_map] at h0
      have h1 : 𝒪[F].subtype ((f.map i).derivative.eval b) = 0 := by
        rwa [← eval_map_apply 𝒪[F].subtype b]
      have h2 : (f.map i).derivative.eval b = 0 := Subtype.ext h1
      exact not_isUnit_zero (h2 ▸ hb_deriv_unit)
    exact IsSeparable.of_algebra_isSeparable_of_isSeparable K
      (isSeparable_of_aeval_derivative_ne_zero hfE_ne hrootF hderivF)
  let bE : 𝒪[E] := ⟨⟨(b : F), hb_mem_E⟩, (mem_integer_iff_vle_one _).mpr <| by
    change (⟨(b : F), hb_mem_E⟩ : E) ≤ᵥ 1
    rw [comap_vle_iff, map_one]
    exact (mem_integer_iff_vle_one _).mp b.2⟩
  have hibE : i bE = b := Subtype.ext rfl
  refine ⟨bE, ?_, ?_⟩
  · rw [Polynomial.IsRoot.def] at hb_root ⊢
    apply hi_inj
    rw [map_zero, ← eval_map_apply i bE, hibE, hb_root]
  · rw [← hi_max, map_sub, hibE]
    exact hb_sub

/-- **Kuhlmann, Theorem 7.39** for `henselization w₀`: for any henselian valuative extension
`(F, wF)` of `(K, v)` (not necessarily algebraic, in any universe), there is a unique
valuation-preserving `K`-algebra homomorphism `henselization w₀ →ₐ[K] F`. -/
theorem existsUnique_algHom_of_henselization {K : Type u} {F : Type v}
    [Field K] [Field F] [Algebra K F] [ValuativeRel K] [wF : ValuativeRel F]
    [ValuativeExtension K F] [IsHenselian F] (w₀ : extensions K (AlgebraicClosure K)) :
    ∃! φ : henselization w₀ →ₐ[K] F,
      ValuativeRel.comap φ.toRingHom = henselizationValuativeRel w₀ := by
  let E := separableClosure K F
  let wE : ValuativeRel E := ValuativeRel.comap (algebraMap E F)
  have hE_hens : letI := wE; IsHenselian E := isHenselian_separableClosure K F
  let j : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E' : IntermediateField K (AlgebraicClosure K) := j.fieldRange
  let e : E ≃ₐ[K] E' := AlgEquiv.ofInjectiveField j
  let wE' : ValuativeRel E' := @ValuativeRel.comap E' E _ _ wE e.symm.toRingHom
  obtain ⟨w_raw, hw_ext⟩ :=
    @ValuativeExtension.exists_valuativeRel E' (AlgebraicClosure K) _ _ _ wE'
  have hw_comap_E' : @ValuativeRel.comap E' (AlgebraicClosure K) _ _ w_raw
      (algebraMap E' (AlgebraicClosure K)) = wE' := by
    let := w_raw
    let := wE'
    ext x y
    rw [comap_vle_iff, ValuativeExtension.vle_iff_vle]
  have hw_comap_j : @ValuativeRel.comap E (AlgebraicClosure K) _ _ w_raw j.toRingHom = wE := by
    have hj_comp : j.toRingHom = (algebraMap E' (AlgebraicClosure K)).comp e.toRingHom := rfl
    rw [hj_comp, ← @comap_comap E E' (AlgebraicClosure K) _ _ _ w_raw
        (algebraMap E' (AlgebraicClosure K)) e.toRingHom, hw_comap_E',
      @comap_comap E E' E _ _ _ wE e.symm.toRingHom e.toRingHom]
    have hid : e.symm.toRingHom.comp e.toRingHom = RingHom.id E := by ext x; simp
    rw [hid, @comap_id E _ wE]
  have hw_mem : w_raw ∈ extensions K (AlgebraicClosure K) := by
    rw [mem_extensions]
    let := w_raw
    refine ⟨fun x y ↦ ?_⟩
    rw [← j.commutes x, ← j.commutes y]
    change j.toRingHom (algebraMap K E x) ≤ᵥ j.toRingHom (algebraMap K E y) ↔ x ≤ᵥ y
    rw [← @comap_vle_iff E (AlgebraicClosure K) _ _ w_raw j.toRingHom, hw_comap_j]
    change wE.vle (algebraMap K E x) (algebraMap K E y) ↔ x ≤ᵥ y
    rw [@comap_vle_iff E F _ _ wF (algebraMap E F),
      ← IsScalarTower.algebraMap_apply K E F, ← IsScalarTower.algebraMap_apply K E F,
      ValuativeExtension.vle_iff_vle]
  let w : extensions K (AlgebraicClosure K) := ⟨w_raw, hw_mem⟩
  have hE'_hens :
      letI := @ValuativeRel.comap E' (AlgebraicClosure K) _ _ w.1
        (algebraMap E' (AlgebraicClosure K))
      IsHenselian E' := by
    let := wE
    let := @ValuativeRel.comap E' (AlgebraicClosure K) _ _ w.1 (algebraMap E' (AlgebraicClosure K))
    exact IsHenselian.of_ringEquiv e.symm.toRingEquiv hw_comap_E'.symm
  obtain ⟨φ', hφ'_comap, hφ'_uniq⟩ :=
    existsUnique_algHom_of_isHenselian_intermediateField w₀ w E' hE'_hens
  let emb : henselization w₀ →ₐ[K] F := E.val.comp (e.symm.toAlgHom.comp φ')
  have hemb_comap : ValuativeRel.comap emb.toRingHom = henselizationValuativeRel w₀ := by
    change @ValuativeRel.comap _ F _ _ wF
      ((algebraMap E F).comp (e.symm.toRingHom.comp φ'.toRingHom)) = _
    rw [← @comap_comap _ E F _ _ _ wF (algebraMap E F) (e.symm.toRingHom.comp φ'.toRingHom)]
    change @ValuativeRel.comap _ E _ _ wE (e.symm.toRingHom.comp φ'.toRingHom) = _
    rw [← @comap_comap _ E' E _ _ _ wE e.symm.toRingHom φ'.toRingHom]
    change @ValuativeRel.comap _ E' _ _ wE' φ'.toRingHom = _
    rw [← hw_comap_E']
    exact hφ'_comap
  refine ⟨emb, hemb_comap, fun ψ hψ ↦ ?_⟩
  have hψ_mem (x : henselization w₀) : ψ x ∈ E :=
    (map_mem_separableClosure_iff ψ).mpr (Algebra.IsSeparable.isSeparable K x)
  let ψE : henselization w₀ →ₐ[K] E :=
    { toFun := fun x ↦ ⟨ψ x, hψ_mem x⟩
      map_one' := Subtype.ext (map_one ψ)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      map_zero' := Subtype.ext (map_zero ψ)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _)
      commutes' := fun k ↦ Subtype.ext (ψ.commutes k) }
  let ψ' : henselization w₀ →ₐ[K] E' := e.toAlgHom.comp ψE
  have hψ'_comap :
      @ValuativeRel.comap _ E' _ _
        (@ValuativeRel.comap E' (AlgebraicClosure K) _ _ w.1 (algebraMap E' (AlgebraicClosure K)))
        ψ'.toRingHom = henselizationValuativeRel w₀ := by
    rw [hw_comap_E']
    change @ValuativeRel.comap _ E' _ _
        (@ValuativeRel.comap E' E _ _ wE e.symm.toRingHom) (e.toRingHom.comp ψE.toRingHom) = _
    rw [@comap_comap _ E' E _ _ _ wE e.symm.toRingHom (e.toRingHom.comp ψE.toRingHom)]
    have hcancel : e.symm.toRingHom.comp (e.toRingHom.comp ψE.toRingHom) = ψE.toRingHom := by
      ext x; simp
    rw [hcancel, @comap_comap _ E F _ _ _ wF (algebraMap E F) ψE.toRingHom]
    exact hψ
  have hEq : ψ' = φ' := hφ'_uniq ψ' hψ'_comap
  ext x
  have hx := congrArg (fun f : henselization w₀ →ₐ[K] E' ↦ (e.symm (f x) : F)) hEq
  simpa [ψ', ψE, emb] using hx

end ValuativeRel
