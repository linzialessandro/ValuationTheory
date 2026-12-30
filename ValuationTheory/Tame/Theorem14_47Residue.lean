/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_47Core
public import Mathlib.GroupTheory.Sylow

/-!
# Residue-field and real-closed degree-2 helpers for Theorem 14.47
-/

@[expose] public section

noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_isHenselian_comap_ringEquiv {R S : Type u} [Field R] [Field S]
    {v : ValuativeRel S} (hv : @IsHenselian S _ v) (e : R ≃+* S) :
    @IsHenselian R _ (@ValuativeRel.comap R S _ _ v e.toRingHom) := by
  let v' := @ValuativeRel.comap R S _ _ v e.toRingHom
  let φ : (letI := v; 𝒪[S]) ≃+* (letI := v'; 𝒪[R]) :=
    { toFun := fun x ↦ ⟨e.symm x.1, (mem_integer_iff_vle_one v' _).mpr
        ((@comap_vle_iff R S _ _ v e.toRingHom _ _).mpr (by
          change v.vle (e (e.symm x.1)) (e 1); rw [e.apply_symm_apply, map_one]
          exact (mem_integer_iff_vle_one v x.1).mp x.2))⟩
      invFun := fun y ↦ ⟨e y.1, (mem_integer_iff_vle_one v _).mpr (by
        have h := (@comap_vle_iff R S _ _ v e.toRingHom y.1 1).mp
          ((mem_integer_iff_vle_one v' y.1).mp y.2); rwa [map_one] at h)⟩
      left_inv := fun x ↦ Subtype.ext (e.apply_symm_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul e.symm x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add e.symm x.1 y.1) }
  exact (@isHenselian_and_residueEquiv_of_surj S R _ _ v v' hv φ.toRingHom φ.surjective fun x ↦ by
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
      _root_.mem_nonunits_iff, _root_.mem_nonunits_iff]
    exact not_congr ⟨fun hu ↦ φ.symm_apply_apply x ▸ hu.map φ.symm.toRingHom,
      fun hu ↦ hu.map φ.toRingHom⟩).1

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_isAlgClosed_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [IsAlgClosed R] : IsAlgClosed S := by
  refine IsAlgClosed.of_exists_root S fun p _ hp_irr ↦ ?_
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map e.symm.toRingHom) (by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne')
  refine ⟨e r, e.symm.injective ?_⟩
  change e.symm.toRingHom (p.eval (e r)) = e.symm.toRingHom 0
  rw [map_zero, ← Polynomial.eval_map_apply]; simpa using hr

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_isSemireal_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [IsSemireal R] : IsSemireal S :=
  IsSemireal.of_not_isSumSq_neg_one fun hsum ↦ IsSemireal.not_isSumSq_neg_one R <| by
    have hmap : ∀ {x : S}, IsSumSq x → IsSumSq (e.symm x) := fun hx ↦ by
      induction hx with
      | zero => rw [map_zero]; exact IsSumSq.zero
      | sq_add a _ ih => rw [map_add, map_mul]; exact IsSumSq.sq_add (e.symm a) ih
    have hneg := hmap hsum
    rwa [map_neg, map_one] at hneg

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_mem_integer_of_sq_eq_neg_one {F : Type u} [Field F] [ValuativeRel F]
    {a : F} (ha : a ^ 2 = -1) : a ∈ 𝒪[F] :=
  mem_integer_iff_valuation_le_one.mpr <| le_of_not_gt fun hgt ↦
    lt_irrefl (1 : ValueGroupWithZero F) (by
      have hsq : (1 : ValueGroupWithZero F) < valuation F (a ^ 2) := by
        rw [map_pow, sq]; exact lt_trans hgt
          (by simpa only [mul_one] using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt))
      rwa [ha, Valuation.map_neg, map_one] at hsq)

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_exists_residueEquiv_coarsening {F : Type u} [Field F]
    {v₁ v₂ : ValuativeRel F} (h : v₁.IsCoarsening v₂) (hv₁ : @IsHenselian F _ v₁) :
    ∃ r : (letI := v₂; ValuativeRel 𝓀[F]),
      Nonempty ((letI := v₁; 𝓀[F]) ≃+* (letI := v₂; letI := r; 𝓀[𝓀[F]])) := by
  have hH : letI := v₁; IsConvexSubgroup (@coarseningKernel F _ v₁ v₂ h) :=
    @isConvexSubgroup_coarseningKernel F _ v₁ v₂ h
  have hw_eq : v₂ = @coarseningByConvexSubgroup F _ v₁ (@coarseningKernel F _ v₁ v₂ h) :=
    @eq_coarseningByConvexSubgroup_of_isCoarsening F _ v₁ v₂ h
  generalize @coarseningKernel F _ v₁ v₂ h = H at hH hw_eq; subst hw_eq
  let w := @coarseningByConvexSubgroup F _ v₁ H; let := v₁
  let Ow := (letI := w; 𝒪[F]); let Fw := (letI := w; 𝓀[F])
  let res : Ow →+* Fw := (letI := w; IsLocalRing.residue 𝒪[F])
  let r : ValuativeRel Fw := @residueValuativeRelOfCoarsening F _ v₁ H hH
  let incl (x : 𝒪[F]) : Ow := ⟨x.1, (isCoarsening_iff_integer_le v₁ w).mp h x.2⟩
  let ψ : 𝒪[F] →+* (letI := r; 𝒪[Fw]) :=
    { toFun := fun x ↦ ⟨res (incl x), (mem_integer_iff_vle_one r _).mpr (by
        rw [← map_one res]; exact (@residueValuativeRelOfCoarsening_vle_iff F _ v₁ H hH (incl x)
          1 (by rw [map_one]; exact one_ne_zero)).mpr ((mem_integer_iff_vle_one v₁ x.1).mp x.2))⟩
      map_one' := Subtype.ext (by change res 1 = 1; rw [map_one])
      map_mul' := fun x y ↦ Subtype.ext (map_mul res (incl x) (incl y))
      map_zero' := Subtype.ext (by change res 0 = 0; rw [map_zero])
      map_add' := fun x y ↦ Subtype.ext (map_add res (incl x) (incl y)) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := @IsLocalRing.residue_surjective Ow _ _ y.1
    have hv1 : v₁.vle x.1 1 := (@residueValuativeRelOfCoarsening_vle_iff F _ v₁ H hH x 1
      (by rw [map_one]; exact one_ne_zero)).mp
      (by rw [hx, map_one]; exact (mem_integer_iff_vle_one r y.1).mp y.2)
    exact ⟨⟨x.1, (mem_integer_iff_vle_one v₁ x.1).mpr hv1⟩, Subtype.ext hx⟩
  have hψ_max (x : 𝒪[F]) :
      (letI := r; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Fw]) ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
    have hvle : r.vle 1 (res (incl x)) ↔ v₁.vle 1 x.1 := by
      by_cases h0 : res (incl x) = 0
      · refine ⟨fun h1 ↦ (r.not_vle_one_zero (h0 ▸ h1)).elim, fun h1 ↦ ?_⟩
        have hw_lt : letI := w; valuation F x.1 < 1 := by
          let := w; exact (mem_maximalIdeal_iff_valuation_lt_one _).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
        have hv_lt : valuation F x.1 < 1 := by
          rw [← map_one (valuation F)]; exact valuation_lt_of_coarsening_lt h (by rwa [map_one])
        exact (not_le_of_gt hv_lt (by simpa using ((valuation F).vle_iff_le).mp h1)).elim
      · rw [← map_one res]; exact @residueValuativeRelOfCoarsening_vle_iff F _ v₁ H hH 1 _ h0
    let := r; rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one,
      ← not_le, ← not_le, ← map_one (valuation Fw), ← (valuation Fw).vle_iff_le,
      ← map_one (valuation F), ← (valuation F).vle_iff_le]
    exact not_congr hvle
  exact ⟨r, (@isHenselian_and_residueEquiv_of_surj F Fw _ _ v₁ r hv₁ ψ hψ_surj hψ_max).2⟩

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_isSquare_of_isRealClosed_finrank_two {R S : Type u} [Field R] [Field S]
    [Algebra R S] [IsRealClosed R] (h2 : Module.finrank R S = 2) {i : S} (hi2 : i ^ 2 = -1) :
    ∀ z : S, IsSquare z := by
  have : FiniteDimensional R S := Module.finite_of_finrank_pos (by omega)
  have : CharZero R := inferInstance
  have hi_not : ∀ c : R, algebraMap R S c ≠ i := fun c hc ↦
    IsSemireal.not_isSumSq_neg_one R (IsSquare.isSumSq ⟨c, (algebraMap R S).injective
      (by rw [map_neg, map_one, map_mul, hc, ← sq, hi2])⟩)
  let lin : R × R →ₗ[R] S :=
    { toFun := fun p ↦ algebraMap R S p.1 + algebraMap R S p.2 * i
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
      map_smul' := fun _ _ ↦ by
        rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          RingHom.id_apply, Algebra.smul_def]
        ring }
  have hlin_inj : Function.Injective lin := (injective_iff_map_eq_zero lin).mpr fun ⟨a, b⟩ h0 ↦ by
    change algebraMap R S a + algebraMap R S b * i = 0 at h0
    have hb : b = 0 := by
      by_contra hb0
      refine hi_not (-a / b) ?_
      rw [map_div₀, map_neg]
      refine (div_eq_iff ((map_ne_zero_iff _ (algebraMap R S).injective).mpr hb0)).mpr ?_
      rw [mul_comm]
      exact (eq_neg_of_add_eq_zero_right h0).symm
    exact Prod.ext ((algebraMap R S).injective (by simpa [hb] using h0)) hb
  have hlin_surj : Function.Surjective lin := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq ((LinearMap.finrank_range_of_inj hlin_inj).trans
      (by rw [Module.finrank_prod, Module.finrank_self, h2])))
  have hsq2 : IsSquare (2 : R) := (IsRealClosed.isSquare_or_isSquare_neg (2 : R)).resolve_right
    fun ⟨c, hc⟩ ↦ IsSemireal.not_isSumSq_neg_one R <|
      (show (-1 : R) = 1 * 1 + c * c by linear_combination hc) ▸
        (IsSumSq.mul_self 1).add (IsSumSq.mul_self c)
  intro z; obtain ⟨⟨a, b⟩, rfl⟩ := hlin_surj z
  change IsSquare (algebraMap R S a + algebraMap R S b * i)
  by_cases hb : b = 0
  · subst hb; rw [map_zero, zero_mul, add_zero]
    rcases IsRealClosed.isSquare_or_isSquare_neg a with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨algebraMap R S u, by rw [← map_mul, hu]⟩
    · exact ⟨algebraMap R S u * i, by
        rw [← neg_neg (algebraMap R S a), ← map_neg, hu, map_mul]
        linear_combination -(algebraMap R S u) ^ 2 * hi2⟩
  · have hsum : IsSquare (a ^ 2 + b ^ 2) := (IsRealClosed.isSquare_or_isSquare_neg _).resolve_right
      fun ⟨c, hc⟩ ↦ IsSemireal.not_isSumSq_neg_one R <|
        (show (-1 : R) = (a / b) * (a / b) + (c / b) * (c / b) by
          have h4 : b ^ 2 * ((a / b) * (a / b) + (c / b) * (c / b) + 1) = 0 := by
            rw [(by field_simp; ring : b ^ 2 * ((a / b) * (a / b) + (c / b) * (c / b) + 1) =
              a ^ 2 + b ^ 2 + c * c)]; linear_combination -hc
          exact (eq_neg_of_add_eq_zero_left
            ((mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 hb))).symm) ▸
          (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    obtain ⟨r, hr⟩ := hsum; have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by rw [sq, ← hr]
    obtain ⟨s, hs2, ⟨x, hx⟩⟩ : ∃ s : R, s ^ 2 = a ^ 2 + b ^ 2 ∧ IsSquare (s + a) := by
      rcases IsRealClosed.isSquare_or_isSquare_neg (r + a) with h | ⟨t, ht⟩
      · exact ⟨r, hr2, h⟩
      · have ht0 : t ≠ 0 := fun h0 ↦ hb <| eq_zero_of_pow_eq_zero (show b ^ 2 = 0 by
          have hra : r + a = 0 := neg_eq_zero.mp (by rw [ht, h0, mul_zero])
          linear_combination -hr2 + (r - a) * hra)
        refine ⟨-r, by rw [neg_sq]; exact hr2, ⟨b / t, ?_⟩⟩
        have hmul : (t * t) * (-r + a) = b ^ 2 := by linear_combination hr2 + (r - a) * ht
        field_simp; linear_combination hmul
    obtain ⟨y, hy⟩ := hsq2; let u : R := x / y
    have hu2 : u ^ 2 = (s + a) / 2 := by dsimp only [u]; rw [div_pow, sq, sq, ← hx, ← hy]
    have hu2' : 2 * u ^ 2 = s + a := by rw [hu2]; exact mul_div_cancel₀ (s + a) two_ne_zero
    have hu0 : u ≠ 0 := fun h0 ↦ hb <| eq_zero_of_pow_eq_zero (n := 2) <| by
      have hsa : s + a = 0 := (div_eq_zero_iff.mp
        (by rw [← hu2, h0, zero_pow two_ne_zero] : (s + a) / 2 = 0)).resolve_right two_ne_zero
      linear_combination -hs2 + (s - a) * hsa
    let v : R := b / (2 * u)
    have h2u : (2 * u : R) ≠ 0 := mul_ne_zero two_ne_zero hu0
    have h4u2 : (4 * u ^ 2 : R) ≠ 0 := by
      rw [show (4 * u ^ 2 : R) = (2 * u) ^ 2 by ring]; exact pow_ne_zero 2 h2u
    have huv1 : u ^ 2 - v ^ 2 = a := mul_left_cancel₀ h4u2 <| by
      have h1 : (4 * u ^ 2) * (u ^ 2 - v ^ 2) = (2 * u ^ 2) ^ 2 - b ^ 2 := by
        dsimp only [v]
        rw [mul_sub, div_pow b (2 * u), show (2 * u : R) ^ 2 = 4 * u ^ 2 by ring,
          mul_div_cancel₀ (b ^ 2) h4u2]
        ring
      have h2' : (4 * u ^ 2) * a = 2 * (2 * u ^ 2) * a := by ring
      rw [h1, h2', hu2']; linear_combination hs2
    have huv2 : 2 * u * v = b := mul_div_cancel₀ b h2u
    refine ⟨algebraMap R S u + algebraMap R S v * i, ?_⟩
    rw [← huv1, ← huv2, map_sub, map_pow, map_pow, map_mul, map_mul, map_ofNat]
    linear_combination -(algebraMap R S v) ^ 2 * hi2

/-- Helper for Kuhlmann Theorem 14.47. -/
lemma t1447_isAlgClosed_of_isRealClosed_finrank_two {R S : Type u} [Field R] [Field S]
    [Algebra R S] [IsRealClosed R] (h2 : Module.finrank R S = 2) {i : S} (hi2 : i ^ 2 = -1) :
    IsAlgClosed S := by
  have : FiniteDimensional R S := Module.finite_of_finrank_pos (by omega)
  have : CharZero R := inferInstance
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap R S).injective
  have hsq_S := t1447_isSquare_of_isRealClosed_finrank_two h2 hi2
  refine IsAlgClosed.of_exists_root S fun f _ hf_irr ↦ ?_
  let E_alg := AlgebraicClosure S
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero E_alg f
    (Polynomial.degree_pos_of_irreducible hf_irr).ne'
  let M₀ : IntermediateField S E_alg := IntermediateField.adjoin S ({α} : Set E_alg)
  have : FiniteDimensional S M₀ :=
    IntermediateField.adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := S) α).isIntegral
  let M₁ : IntermediateField R E_alg := M₀.restrictScalars R
  have : FiniteDimensional R M₁ := by
    let : Algebra R M₀ := Algebra.compHom M₀ (algebraMap R S)
    have : IsScalarTower R S M₀ := .of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional R M₀ := Module.Finite.trans S M₀
    let e : M₀ →ₗ[R] M₁ :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_surjective e fun y ↦ ⟨⟨y.1, y.2⟩, rfl⟩
  let E : IntermediateField R E_alg := IntermediateField.normalClosure R M₁ E_alg
  have : FiniteDimensional R E := normalClosure.is_finiteDimensional R M₁ E_alg
  have : Normal R E := normalClosure.normal R M₁ E_alg
  have : Algebra.IsSeparable R E := (Algebra.IsAlgebraic.of_finite R E).isSeparable_of_perfectField
  have : IsGalois R E := ⟨⟩
  let ιSE : S →ₐ[R] E :=
    { toFun := fun s ↦ ⟨algebraMap S E_alg s, IntermediateField.le_normalClosure M₁
        (M₀.algebraMap_mem s)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun r ↦ Subtype.ext (IsScalarTower.algebraMap_apply R S E_alg r).symm }
  let : Algebra S E := ιSE.toRingHom.toAlgebra
  have : IsScalarTower R S E := .of_algebraMap_eq fun r ↦ (ιSE.commutes r).symm
  have : FiniteDimensional S E := FiniteDimensional.right R S E
  have : IsGalois S E := IsGalois.tower_top_of_isGalois R S E
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 (E ≃ₐ[R] E) := Sylow.nonempty.some
  let F : IntermediateField R E := IntermediateField.fixedField (P : Subgroup (E ≃ₐ[R] E))
  have : FiniteDimensional R F := Module.Finite.of_injective F.val.toLinearMap F.val.injective
  have : FiniteDimensional F E := FiniteDimensional.right R F E
  have : Algebra.IsSeparable R F := (Algebra.IsAlgebraic.of_finite R F).isSeparable_of_perfectField
  have hF_eq : Module.finrank R F = P.index :=
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := P.1)) <| by
      rw [Subgroup.index_mul_card P.1, ← IntermediateField.finrank_fixedField_eq_card,
        Module.finrank_mul_finrank R F E, ← IsGalois.card_aut_eq_finrank R E]
  have hF_odd : Odd (Module.finrank R F) :=
    Nat.odd_iff.mpr (by have h := P.not_dvd_index; rw [← hF_eq] at h; omega)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element R F
  have hβ_int : IsIntegral R β := Algebra.IsIntegral.isIntegral β
  have hβ_deg : (minpoly R β).natDegree = Module.finrank R F := by
    rw [← IntermediateField.adjoin.finrank hβ_int, hβ, IntermediateField.finrank_top']
  obtain ⟨r₀, hr₀⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hβ_deg.symm ▸ hF_odd)
  obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr hr₀
  have hq₀_u : IsUnit q₀ := ((minpoly.irreducible hβ_int).isUnit_or_isUnit hq₀).resolve_left
    (Polynomial.irreducible_X_sub_C r₀).not_isUnit
  have hP_idx : P.index = 1 := by
    rw [← hF_eq, ← hβ_deg, hq₀,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₀) hq₀_u.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hq₀_u]
  obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show Nat.card (E ≃ₐ[S] E) ∣ 2 ^ n by
    rw [IsGalois.card_aut_eq_finrank S E, ← hn, ← one_mul (Nat.card P), ← hP_idx,
      Subgroup.index_mul_card P.1, IsGalois.card_aut_eq_finrank R E,
      ← Module.finrank_mul_finrank R S E]; exact dvd_mul_left _ _)
  have hm0 : m = 0 := by
    by_contra hm_ne
    obtain ⟨H, hH_card⟩ := Sylow.exists_subgroup_card_pow_prime (G := E ≃ₐ[S] E) 2 (n := m - 1)
      (hm.symm ▸ pow_dvd_pow 2 (Nat.sub_le m 1))
    let M : IntermediateField S E := IntermediateField.fixedField H
    have : FiniteDimensional M E := FiniteDimensional.right S M E
    have hM2 : Module.finrank S M = 2 := Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (m - 1)) <| by
      rw [← hH_card, ← IntermediateField.finrank_fixedField_eq_card,
        Module.finrank_mul_finrank S M E, ← IsGalois.card_aut_eq_finrank S E, hm,
        IntermediateField.finrank_fixedField_eq_card, hH_card, ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
    obtain ⟨x, hxM, hx_bot⟩ : ∃ x ∈ M, x ∉ (⊥ : IntermediateField S E) := by
      by_contra hall; push Not at hall
      have hM_bot : M = (⊥ : IntermediateField S E) := le_antisymm (fun x hx ↦ hall x hx) bot_le
      rw [hM_bot, IntermediateField.finrank_bot] at hM2; omega
    let γ : M := ⟨x, hxM⟩; let p := minpoly S γ
    have : FiniteDimensional S M := Module.Finite.of_injective M.val.toLinearMap M.val.injective
    have hγ_int : IsIntegral S γ := Algebra.IsIntegral.isIntegral γ
    have hp_deg : p.natDegree = 2 := by
      refine (Nat.prime_two.eq_one_or_self_of_dvd _ (hM2 ▸ minpoly.degree_dvd hγ_int)).resolve_left
        fun hp1 ↦ hx_bot (IntermediateField.mem_bot.mpr ⟨-p.coeff 0, ?_⟩)
      have hp_lin : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        have h1 := Polynomial.eq_X_add_C_of_natDegree_le_one hp1.le
        have hp1_lc : p.coeff 1 = 1 := by rw [← hp1]; exact (minpoly.monic hγ_int).leadingCoeff
        rwa [hp1_lc, map_one, one_mul] at h1
      have hγ_add : γ + algebraMap S M (p.coeff 0) = 0 := by
        have h' : Polynomial.aeval γ p = 0 := minpoly.aeval S γ
        rwa [hp_lin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h'
      have hγ_eq : algebraMap S M (-p.coeff 0) = γ := by
        rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hγ_add).symm
      exact congrArg Subtype.val hγ_eq
    have hp_eq : p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X +
        Polynomial.C (p.coeff 0) := by
      ext k; rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases k with _ | _ | _ | k
      · simp
      · simp
      · have hp2 : p.coeff 2 = 1 := by rw [← hp_deg]; exact (minpoly.monic hγ_int).leadingCoeff
        simp [hp2]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    obtain ⟨d, hd⟩ := hsq_S (p.coeff 1 ^ 2 - 4 * p.coeff 0)
    let r : S := (-p.coeff 1 + d) / 2
    have hroot : p.eval r = 0 := by
      rw [hp_eq, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C]
      have h4 : (4 : S) * (r ^ 2 + p.coeff 1 * r + p.coeff 0) = 0 := by
        have : (2 : S) ≠ 0 := two_ne_zero
        have h4eq : (4 : S) * (r ^ 2 + p.coeff 1 * r + p.coeff 0) =
            d * d - (p.coeff 1 ^ 2 - 4 * p.coeff 0) := by
          dsimp only [r]; field_simp; ring
        rw [h4eq, hd, sub_self]
      exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hq_u : IsUnit q := ((minpoly.irreducible hγ_int).isUnit_or_isUnit hq).resolve_left
      (Polynomial.irreducible_X_sub_C _).not_isUnit
    have hp1 : p.natDegree = 1 := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq_u.ne_zero,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hq_u]
    omega
  have hEbot : (⊤ : IntermediateField S E) = ⊥ := IntermediateField.finrank_eq_one_iff.mp <| by
    rw [IntermediateField.finrank_top', ← IsGalois.card_aut_eq_finrank S E, hm, hm0, pow_zero]
  have hαE : α ∈ E := IntermediateField.le_normalClosure M₁
    (IntermediateField.mem_adjoin_simple_self S α)
  obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp
    (hEbot ▸ (IntermediateField.mem_top : (⟨α, hαE⟩ : E) ∈ (⊤ : IntermediateField S E)))
  refine ⟨s, (algebraMap S E_alg).injective ?_⟩
  rw [map_zero, ← Polynomial.eval_map_apply, ← Polynomial.eval₂_eq_eval_map,
    ← Polynomial.aeval_def]
  rw [show (algebraMap S E_alg) s = α from congrArg Subtype.val hs]; exact hα

end ValuativeRel

end
