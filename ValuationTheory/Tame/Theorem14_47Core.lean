/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_47Helpers

/-!
# Henselian-by-finite valued fields (Kuhlmann, §14.13, Theorem 14.47 — Core)

Formalizes the first half of **Kuhlmann, §14.13, Theorem 14.47**: for a henselian-by-finite valued
field `(K, v)` with henselian part `vh = henselianPart v` and henselization `Kh = Henselization K`,
1. `K_vh` is real closed of characteristic zero, and the unique extension `vhKh` of `vh` to `Kh`
   has algebraically closed residue field of characteristic zero with `f(Kh / K, vh) = 2`
   (`isRealClosed_and_isAlgClosed_henselianPart`);
2. `[Kh : K] = 2` and `Kh = K(i)` with `i ^ 2 = -1` (`henselization_eq_adjoin_sqrt_neg_one`);
3. `v` has exactly `2` extensions to `Kh` (`natCard_extensions_henselization_eq_two`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47.
-/

@[expose] public section
noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Private helpers for coarsenings and residue valuations -/

private lemma core_mem_residueValuationSubring_iff {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) (x : letI := w; 𝒪[K]) :
    (letI := w; IsLocalRing.residue 𝒪[K] x ∈ residueValuationSubringOfIsCoarsening v w) ↔
      (letI := v; x.1 ∈ 𝒪[K]) := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hsub_w : (letI := w; valuation K (x.1 - y.1) < 1) := by
    let := w; exact (mem_maximalIdeal_iff_valuation_lt_one (x - y)).mp
      ((IsLocalRing.residue_eq_zero_iff (x - y)).mp (by rw [map_sub, hyx, sub_self]))
  have hsub_v : (letI := v; valuation K (x.1 - y.1) < 1) := by
    let := v; rw [← map_one (valuation K)]
    exact valuation_lt_of_coarsening_lt h (by let := w; rwa [map_one])
  let := v; exact (show y.1 + (x.1 - y.1) = x.1 by ring) ▸
    𝒪[K].add_mem hy (mem_integer_iff_valuation_le_one.mpr hsub_v.le)
private lemma core_residueValuativeRelOfCoarsening_eq {L : Type u} [Field L]
    {v : ValuativeRel L} {H : Subgroup (letI := v; (ValueGroupWithZero L)ˣ)}
    (hH : letI := v; IsConvexSubgroup H) :
    letI := @coarseningByConvexSubgroup L _ v H
    @residueValuativeRelOfCoarsening L _ v H hH =
      residueValuativeRelOfIsCoarsening v (@coarseningByConvexSubgroup L _ v H)
        (@isCoarsening_coarseningByConvexSubgroup L _ v H) := by
  let w := @coarseningByConvexSubgroup L _ v H; let := w
  have hvw : v.IsCoarsening w := @isCoarsening_coarseningByConvexSubgroup L _ v H
  let r₁ := @residueValuativeRelOfCoarsening L _ v H hH
  let r₂ := residueValuativeRelOfIsCoarsening v w hvw
  have hmem (a : 𝓀[L]) : (letI := r₁; a ∈ 𝒪[𝓀[L]]) ↔ (letI := r₂; a ∈ 𝒪[𝓀[L]]) := by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    rw [mem_integer_iff_vle_one r₁, ← map_one (IsLocalRing.residue 𝒪[L]),
      @residueValuativeRelOfCoarsening_vle_iff L _ v H hH x 1 (by rw [map_one]; exact one_ne_zero),
      OneMemClass.coe_one, ← mem_integer_iff_vle_one v x.1,
      ← core_mem_residueValuationSubring_iff hvw x]
    exact (mem_integer_ofValuationSubring_iff (residueValuationSubringOfIsCoarsening v w) _).symm
  exact isCoarsening_antisymm ((isCoarsening_iff_integer_le r₁ r₂).mpr fun a ha ↦ (hmem a).mp ha)
    ((isCoarsening_iff_integer_le r₂ r₁).mpr fun a ha ↦ (hmem a).mpr ha)
private lemma core_isHenselian_of_isCoarsening_and_residue {L : Type u} [Field L]
    {v w : ValuativeRel L} (h : v.IsCoarsening w) (hw : @IsHenselian L _ w)
    (hr : letI := w; @IsHenselian 𝓀[L] _ (residueValuativeRelOfIsCoarsening v w h)) :
    @IsHenselian L _ v := by
  have hH : letI := v; IsConvexSubgroup (@coarseningKernel L _ v w h) :=
    @isConvexSubgroup_coarseningKernel L _ v w h
  have hw_eq : w = @coarseningByConvexSubgroup L _ v (@coarseningKernel L _ v w h) :=
    @eq_coarseningByConvexSubgroup_of_isCoarsening L _ v w h
  generalize @coarseningKernel L _ v w h = H at hH hw_eq; subst hw_eq
  exact @isHenselian_of_coarsening_and_residue L _ v H hH hw
    (by rwa [core_residueValuativeRelOfCoarsening_eq hH])

private lemma core_not_isTrivial_residue {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) (hne : v ≠ w) :
    letI := w; ¬ IsTrivial (residueValuativeRelOfIsCoarsening v w h) := fun htriv ↦ hne <| by
  refine isCoarsening_antisymm h ((isCoarsening_iff_integer_le w v).mpr fun x hx ↦ ?_)
  let := w
  have htop : (letI := residueValuativeRelOfIsCoarsening v w h; 𝒪[𝓀[K]]) = ⊤ :=
    (isTrivial_iff_integer_eq_top (residueValuativeRelOfIsCoarsening v w h)).mp htriv
  exact (core_mem_residueValuationSubring_iff h ⟨x, hx⟩).mp
    ((mem_integer_ofValuationSubring_iff (residueValuationSubringOfIsCoarsening v w) _).mp
      (htop ▸ Subring.mem_top _))

private lemma core_isHenselian_residue {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) (hv : @IsHenselian K _ v) :
    letI := w; @IsHenselian 𝓀[K] _ (residueValuativeRelOfIsCoarsening v w h) := by
  have hH : letI := v; IsConvexSubgroup (@coarseningKernel K _ v w h) :=
    @isConvexSubgroup_coarseningKernel K _ v w h
  have hw_eq : w = @coarseningByConvexSubgroup K _ v (@coarseningKernel K _ v w h) :=
    @eq_coarseningByConvexSubgroup_of_isCoarsening K _ v w h
  generalize @coarseningKernel K _ v w h = H at hH hw_eq; subst hw_eq
  rw [← core_residueValuativeRelOfCoarsening_eq hH]
  let w := @coarseningByConvexSubgroup K _ v H; let := v
  let Ow := (letI := w; 𝒪[K]); let Kw := (letI := w; 𝓀[K])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[K])
  let v2 : ValuativeRel Kw := @residueValuativeRelOfCoarsening K _ v H hH
  let ψ : 𝒪[K] →+* (letI := v2; 𝒪[Kw]) :=
    { toFun := fun x ↦ ⟨res ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩,
        (mem_integer_iff_vle_one v2 _).mpr (by
          rw [← map_one res]; exact (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH ⟨x.1, _⟩
            1 (by rw [map_one]; exact one_ne_zero)).mpr ((mem_integer_iff_vle_one v x.1).mp x.2))⟩
      map_one' := Subtype.ext (by change res 1 = 1; rw [map_one])
      map_mul' := fun x y ↦ Subtype.ext
        (map_mul res ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩
          ⟨y.1, (isCoarsening_iff_integer_le v w).mp h y.2⟩)
      map_zero' := Subtype.ext (by change res 0 = 0; rw [map_zero])
      map_add' := fun x y ↦ Subtype.ext
        (map_add res ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩
          ⟨y.1, (isCoarsening_iff_integer_le v w).mp h y.2⟩) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := @IsLocalRing.residue_surjective Ow _ _ y.1
    have hv1 : v.vle x.1 1 := (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH x 1
      (by rw [map_one]; exact one_ne_zero)).mp
      (by rw [hx, map_one]; exact (mem_integer_iff_vle_one v2 y.1).mp y.2)
    exact ⟨⟨x.1, (mem_integer_iff_vle_one v x.1).mpr hv1⟩, Subtype.ext hx⟩
  have hψ_max (x : 𝒪[K]) :
      (letI := v2; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw]) ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    have hvle : v2.vle 1 (res ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩) ↔
        v.vle 1 x.1 := by
      by_cases h0 : res ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩ = 0
      · refine ⟨fun h1 ↦ (v2.not_vle_one_zero (h0 ▸ h1)).elim, fun h1 ↦ ?_⟩
        have hw_lt : letI := w; valuation K x.1 < 1 := by
          let := w; exact (mem_maximalIdeal_iff_valuation_lt_one _).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
        have hv_lt : valuation K x.1 < 1 := by
          rw [← map_one (valuation K)]; exact valuation_lt_of_coarsening_lt h (by rwa [map_one])
        exact (not_le_of_gt hv_lt (by simpa using ((valuation K).vle_iff_le).mp h1)).elim
      · rw [← map_one res]; exact @residueValuativeRelOfCoarsening_vle_iff K _ v H hH 1 _ h0
    let := v2; rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one,
      ← not_le, ← not_le, ← map_one (valuation Kw), ← (valuation Kw).vle_iff_le,
      ← map_one (valuation K), ← (valuation K).vle_iff_le]
    exact not_congr hvle
  exact (@isHenselian_and_residueEquiv_of_surj K Kw _ _ v v2 hv ψ hψ_surj hψ_max).1

private lemma core_isHenselian_comap_ringEquiv {R S : Type u} [Field R] [Field S]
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

private lemma core_isAlgClosed_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [IsAlgClosed R] : IsAlgClosed S := by
  refine IsAlgClosed.of_exists_root S fun p _ hp_irr ↦ ?_
  have hq_deg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hq_deg
  refine ⟨e r, e.symm.injective ?_⟩
  change e.symm.toRingHom (p.eval (e r)) = e.symm.toRingHom 0
  rw [map_zero, ← Polynomial.eval_map_apply]; simpa using hr

private lemma core_mem_integer_of_sq_eq_neg_one {F : Type u} [Field F] [ValuativeRel F]
    {a : F} (ha : a ^ 2 = -1) : a ∈ 𝒪[F] := by
  refine mem_integer_iff_valuation_le_one.mpr (le_of_not_gt fun hgt ↦ ?_)
  have hsq : (1 : ValueGroupWithZero F) < valuation F (a ^ 2) := by
    rw [map_pow, sq]; exact lt_trans hgt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt))
  rw [ha, Valuation.map_neg, map_one] at hsq; exact lt_irrefl 1 hsq

private lemma core_comap_algClosure_mem_extensions {K : Type u} [Field K] [v : ValuativeRel K]
    (w : extensions K (AlgebraicClosure K)) (E : IntermediateField K (AlgebraicClosure K)) :
    @ValuativeRel.comap E (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K)) ∈
      @extensions K E _ _ _ v := by
  let := @ValuativeRel.comap E (AlgebraicClosure K) _ _ w.1 (algebraMap E (AlgebraicClosure K))
  refine ⟨fun x y ↦ ?_⟩
  rw [@comap_vle_iff E (AlgebraicClosure K) _ _ w.1,
    ← IsScalarTower.algebraMap_apply K E (AlgebraicClosure K),
    ← IsScalarTower.algebraMap_apply K E (AlgebraicClosure K)]
  let := w.1; exact w.2.vle_iff_vle x y

/-! ### Main theorems (Kuhlmann, §14.13, Theorem 14.47 — Core) -/

/-- For a henselian-by-finite valued field `(K, v)` with henselian part `vh = henselianPart v`,
the residue field `K_vh` is real closed of characteristic zero, and the unique extension `vhKh` of
`vh` to `Henselization K` coarsens the valuation on `Henselization K`, has algebraically closed
residue field of characteristic zero, and satisfies `f(Kh / K, vh) = 2`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem isRealClosed_and_isAlgClosed_henselianPart {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) :
    IsRealClosed (letI := henselianPart v; 𝓀[K]) ∧
    CharZero (letI := henselianPart v; 𝓀[K]) ∧
    ∃ vhKh : @extensions K (Henselization K) _ _ _ (henselianPart v),
      (inferInstance : ValuativeRel (Henselization K)).IsCoarsening vhKh.1 ∧
      IsAlgClosed (letI := vhKh.1; 𝓀[Henselization K]) ∧
      CharZero (letI := vhKh.1; 𝓀[Henselization K]) ∧
      @ValuativeExtension.inertiaDeg K (Henselization K) _ _ (henselianPart v) vhKh.1 _
        vhKh.2 = 2 := by
  let Kh := Henselization K; let vKh : ValuativeRel Kh := inferInstance
  have hvKh_ext : vKh ∈ @extensions K Kh _ _ _ v :=
    (@mem_extensions K Kh _ _ _ v vKh).mpr inferInstance
  have hvKh_hens : @IsHenselian Kh _ vKh := inferInstance
  have : FiniteDimensional K Kh := finiteDimensional_henselization_of_isHenselianByFinite h
  let w₀ := defaultExtension K; let H₀ := henselization w₀
  have : FiniteDimensional K H₀ := (Henselization.equivDefault K).toLinearEquiv.finiteDimensional
  let L := IntermediateField.normalClosure K H₀ (AlgebraicClosure K)
  let ιKhL : Kh →ₐ[K] L :=
    (IntermediateField.inclusion (IntermediateField.le_normalClosure H₀)).comp
      (Henselization.equivDefault K).toAlgHom
  let : Algebra Kh L := ιKhL.toRingHom.toAlgebra
  have : IsScalarTower K Kh L := .of_algebraMap_eq fun k ↦ (ιKhL.commutes k).symm
  have : FiniteDimensional K L := normalClosure.is_finiteDimensional K H₀ (AlgebraicClosure K)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have : Normal K L := normalClosure.normal K H₀ (AlgebraicClosure K)
  have : FiniteDimensional Kh L := FiniteDimensional.right K Kh L
  have : Algebra.IsAlgebraic Kh L := Algebra.IsAlgebraic.of_finite Kh L
  let vL : ValuativeRel L :=
    @ValuativeRel.comap L (AlgebraicClosure K) _ _ w₀.1 (algebraMap L (AlgebraicClosure K))
  have hvL_ext : vL ∈ @extensions K L _ _ _ v := core_comap_algClosure_mem_extensions w₀ L
  have hvL_extKh : letI := vKh; letI := vL; ValuativeExtension Kh L := by
    let := vKh; let := vL; refine ⟨fun x y ↦ ?_⟩
    rw [@comap_vle_iff L (AlgebraicClosure K) _ _ w₀.1]
    exact (@comap_vle_iff H₀ (AlgebraicClosure K) _ _ w₀.1 (algebraMap H₀ _) x y).symm
  have hvL_hens : @IsHenselian L _ vL :=
    @IsHenselian.of_algebraic Kh L _ _ _ _ vKh vL hvL_extKh hvKh_hens
  have huniq_eq : uniqExtSup K L v = henselianPart v := isCoarsening_antisymm
    (coarseningSup_isCoarsening v (uniqExtFamily K L v) (fun _ hw ↦ hw.1)
      ⟨_, trivialValuativeRel_mem_uniqExtFamily K L v⟩ (henselianPart v)
      ⟨isCoarsening_henselianPart v, @IsHenselian.subsingleton_extensions K L _ _ _ _
        (henselianPart v) (isHenselian_henselianPart v)⟩)
    (coarseningSup_isCoarsening v (uniqExtFamily K Kh v) (fun _ hw ↦ hw.1)
      ⟨_, trivialValuativeRel_mem_uniqExtFamily K Kh v⟩ (uniqExtSup K L v)
      ⟨isCoarsening_uniqExtSup K L v, by
        let := uniqExtSup K L v; have : Subsingleton (extensions K L) := lemma9_49_unique K L v
        have : Subsingleton ((valuation K).valuationSubring.lyingOver L) :=
          (extensionsEquivLyingOver K L).subsingleton_congr.mp inferInstance
        have : Subsingleton ((valuation K).valuationSubring.lyingOver Kh) :=
          ValuationSubring.subsingleton_lyingOver_of_algHom ιKhL
        exact (extensionsEquivLyingOver K Kh).subsingleton_congr.mpr inferInstance⟩)
  obtain ⟨vhKh_val, hvKh_vhKh, hvhKh_ext⟩ :=
    exists_isCoarsening_mem_extensions (isCoarsening_henselianPart v) hvKh_ext
  let vhKh : @extensions K Kh _ _ _ (henselianPart v) := ⟨vhKh_val, hvhKh_ext⟩
  obtain ⟨vhL, -, hvhL_ext⟩ :=
    exists_isCoarsening_mem_extensions (isCoarsening_henselianPart v) hvL_ext
  have hvhL_extKh : letI := vhKh.1; letI := vhL; ValuativeExtension Kh L := by
    let r : ValuativeRel Kh := @ValuativeRel.comap Kh L _ _ vhL (algebraMap Kh L)
    have hr_ext : r ∈ @extensions K Kh _ _ _ (henselianPart v) := by
      let := henselianPart v; let := r; refine ⟨fun x y ↦ ?_⟩
      rw [@comap_vle_iff Kh L _ _ vhL, ← IsScalarTower.algebraMap_apply K Kh L,
        ← IsScalarTower.algebraMap_apply K Kh L]
      let := vhL; exact (hvhL_ext : ValuativeExtension K L).vle_iff_vle x y
    have hsub := @IsHenselian.subsingleton_extensions K Kh _ _ _ _ (henselianPart v)
      (isHenselian_henselianPart v)
    rw [← (congrArg Subtype.val (@Subsingleton.elim _ hsub ⟨r, hr_ext⟩ vhKh) : r = vhKh.1)]
    let := vhL; exact ValuativeExtension.of_comap Kh L
  have hresK_nh : letI := henselianPart v;
      ¬ @IsHenselian 𝓀[K] _ (residueValuativeRelOfIsCoarsening v (henselianPart v)
        (isCoarsening_henselianPart v)) := fun hh ↦
    h.1 (core_isHenselian_of_isCoarsening_and_residue
      (isCoarsening_henselianPart v) (isHenselian_henselianPart v) hh)
  have hvL_comap : @ValuativeRel.comap K L _ _ vL (algebraMap K L) = v := by
    ext x y; rw [@comap_vle_iff K L _ _ vL]
    let := v; let := vL; exact (hvL_ext : ValuativeExtension K L).vle_iff_vle x y
  obtain ⟨v', hv'_ext', -, hvL_coars, hv'_coars, hind⟩ := lemma9_49_independent (K := K) (L := L)
    vL vhL (by rw [hvL_comap, huniq_eq]; exact hvhL_ext)
  have hv'_ext : v' ∈ @extensions K L _ _ _ v := by rwa [hvL_comap] at hv'_ext'
  have hne_vhL {u : ValuativeRel L} (hu : u ∈ @extensions K L _ _ _ v) : u ≠ vhL := fun heq ↦
    h.1 ((by
      ext x y; let := henselianPart v; let := vhL
      have h1 := (hvhL_ext : ValuativeExtension K L).vle_iff_vle x y
      let := v; let := u; have h2 := (hu : ValuativeExtension K L).vle_iff_vle x y
      rw [← h1, ← h2, heq] : henselianPart v = v) ▸ isHenselian_henselianPart v)
  obtain ⟨σ, hσ⟩ := exists_comap_eq_of_mem_extensions hvL_ext hv'_ext
  have hsepL : letI := vhL; IsSepClosed 𝓀[L] := by
    let := vhL
    exact theorem9_44 (core_not_isTrivial_residue hvL_coars (hne_vhL hvL_ext))
      (core_not_isTrivial_residue hv'_coars (hne_vhL hv'_ext)) hind
      (core_isHenselian_residue hvL_coars hvL_hens)
      (core_isHenselian_residue hv'_coars
        (hσ ▸ core_isHenselian_comap_ringEquiv hvL_hens σ.toRingEquiv))
  let := henselianPart v; let := vhL; have : ValuativeExtension K L := hvhL_ext
  have : FiniteDimensional 𝓀[K] 𝓀[L] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := L))
  obtain ⟨hczK, hrcK, halgL, hfinL2, -⟩ := ArtinSchreierRealClosed.artinSchreier_of_isSepClosed
    (K := 𝓀[K]) (L := 𝓀[L]) fun hsepK ↦ hresK_nh (@IsHenselian.of_isSepClosed 𝓀[K] _
      (residueValuativeRelOfIsCoarsening v (henselianPart v) (isCoarsening_henselianPart v)) hsepK)
  have hmul_f : @ValuativeExtension.inertiaDeg K Kh _ _ (henselianPart v) vhKh.1 _ vhKh.2 *
      @ValuativeExtension.inertiaDeg Kh L _ _ vhKh.1 vhL _ hvhL_extKh = 2 := by
    let : ValuativeRel Kh := vhKh.1; have : ValuativeExtension K Kh := vhKh.2
    have : ValuativeExtension Kh L := hvhL_extKh
    exact (ValuativeExtension.inertiaDeg_mul_inertiaDeg (K := K) (F := Kh) (L := L)).trans hfinL2
  have hfKh_ne1 :
      @ValuativeExtension.inertiaDeg K Kh _ _ (henselianPart v) vhKh.1 _ vhKh.2 ≠ 1 := fun hf1 ↦ by
    let : ValuativeRel Kh := vhKh.1; have : ValuativeExtension K Kh := vhKh.2
    let e : 𝓀[K] ≃+* 𝓀[Kh] := RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[Kh])
      ⟨(algebraMap 𝓀[K] 𝓀[Kh]).injective, ValuativeExtension.inertiaDeg_eq_one_iff.mp hf1⟩
    let rK := residueValuativeRelOfIsCoarsening v (henselianPart v) (isCoarsening_henselianPart v)
    let rKh := residueValuativeRelOfIsCoarsening vKh vhKh.1 hvKh_vhKh
    have hmem (a : 𝓀[K]) :
        (letI := @ValuativeRel.comap 𝓀[K] 𝓀[Kh] _ _ rKh e.toRingHom; a ∈ 𝒪[𝓀[K]]) ↔
          (letI := rK; a ∈ 𝒪[𝓀[K]]) := by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
      rw [mem_integer_iff_vle_one (@ValuativeRel.comap 𝓀[K] 𝓀[Kh] _ _ rKh e.toRingHom),
        @comap_vle_iff 𝓀[K] 𝓀[Kh] _ _ rKh e.toRingHom, map_one, ← mem_integer_iff_vle_one rKh,
        show e.toRingHom (IsLocalRing.residue 𝒪[K] x) =
            IsLocalRing.residue 𝒪[Kh] (algebraMap 𝒪[K] 𝒪[Kh] x)
          from IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[K]) (S := 𝒪[Kh]) x,
        mem_integer_ofValuationSubring_iff, mem_integer_ofValuationSubring_iff,
        core_mem_residueValuationSubring_iff hvKh_vhKh,
        core_mem_residueValuationSubring_iff (isCoarsening_henselianPart v)]
      change (letI := vKh; algebraMap K Kh x.1 ∈ 𝒪[Kh]) ↔ (letI := v; x.1 ∈ 𝒪[K])
      rw [mem_integer_iff_vle_one vKh, mem_integer_iff_vle_one v, ← map_one (algebraMap K Kh)]
      let := v; let := vKh; have : ValuativeExtension K Kh := hvKh_ext
      exact ValuativeExtension.vle_iff_vle x.1 1
    have hcomap : @ValuativeRel.comap 𝓀[K] 𝓀[Kh] _ _ rKh e.toRingHom = rK :=
      isCoarsening_antisymm ((isCoarsening_iff_integer_le _ rK).mpr fun a ha ↦ (hmem a).mp ha)
        ((isCoarsening_iff_integer_le rK _).mpr fun a ha ↦ (hmem a).mpr ha)
    exact hresK_nh (by
      change @IsHenselian 𝓀[K] _ rK; rw [← hcomap]
      exact core_isHenselian_comap_ringEquiv (core_isHenselian_residue hvKh_vhKh hvKh_hens) e)
  have hfKh2 : @ValuativeExtension.inertiaDeg K Kh _ _ (henselianPart v) vhKh.1 _ vhKh.2 = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, hmul_f.symm⟩).resolve_left hfKh_ne1
  have hfL1 : @ValuativeExtension.inertiaDeg Kh L _ _ vhKh.1 vhL _ hvhL_extKh = 1 := by
    rw [hfKh2] at hmul_f; omega
  refine ⟨hrcK, hczK, vhKh, hvKh_vhKh, ?_, ?_, hfKh2⟩
  · let := vhKh.1; have : ValuativeExtension Kh L := hvhL_extKh
    exact core_isAlgClosed_of_ringEquiv (RingEquiv.ofBijective (algebraMap 𝓀[Kh] 𝓀[L])
      ⟨(algebraMap 𝓀[Kh] 𝓀[L]).injective, ValuativeExtension.inertiaDeg_eq_one_iff.mp hfL1⟩).symm
  · let := vhKh.1; have : ValuativeExtension K Kh := vhKh.2; have : CharZero 𝓀[K] := hczK
    exact charZero_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[Kh]).injective

/-- For a henselian-by-finite valued field `(K, v)`, its henselization has degree `2` over `K` and
is generated by a square root of `-1`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem henselization_eq_adjoin_sqrt_neg_one {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) :
    Module.finrank K (Henselization K) = 2 ∧
      ∃ i : Henselization K, i ^ 2 = -1 ∧
        IntermediateField.adjoin K ({i} : Set (Henselization K)) = ⊤ := by
  let Kh := Henselization K
  obtain ⟨hrcK, -, vhKh, -, halgKh, -, hfKh2⟩ := isRealClosed_and_isAlgClosed_henselianPart h
  have hnot_sq_res : ¬ IsSquare (-1 : (letI := henselianPart v; 𝓀[K])) := fun hsq ↦ by
    have : IsSemireal (letI := henselianPart v; 𝓀[K]) := hrcK.toIsSemireal
    exact IsSemireal.not_isSumSq_neg_one _ hsq.isSumSq
  have hnot_sq_K : ¬ IsSquare (-1 : K) := fun ⟨a, ha⟩ ↦ by
    let := henselianPart v
    have ha_mem : a ∈ 𝒪[K] := core_mem_integer_of_sq_eq_neg_one (by rw [sq, ← ha])
    refine hnot_sq_res ⟨IsLocalRing.residue 𝒪[K] ⟨a, ha_mem⟩, ?_⟩
    rw [← map_mul, show (⟨a, ha_mem⟩ : 𝒪[K]) * ⟨a, ha_mem⟩ = -1 from Subtype.ext ha.symm,
      map_neg, map_one]
  let w₀ := defaultExtension K
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : AlgebraicClosure K)
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  let E : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K ({i} : Set _)
  have hi_int : IsIntegral K i := (Algebra.IsAlgebraic.isAlgebraic (R := K) i).isIntegral
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hi_int
  have hE_deg : Module.finrank K E = 2 := by
    have hE_finrank : Module.finrank K E = (minpoly K i).natDegree :=
      IntermediateField.adjoin.finrank hi_int
    have hp_ne : (Polynomial.X ^ 2 + 1 : K[X]) ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval 0) h0; simp at hv
    have hle : (minpoly K i).natDegree ≤ 2 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd K i (by simp [hi2])) hp_ne).trans
        ((Polynomial.natDegree_add_le _ _).trans (by
          simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one]; omega))
    have hne1 : Module.finrank K E ≠ 1 := fun h1' ↦ by
      have hEbot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1'
      have hi_bot : i ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) :=
        hEbot ▸ (IntermediateField.mem_adjoin_simple_self K i : i ∈ E)
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hi_bot
      exact hnot_sq_K ⟨c, (algebraMap K (AlgebraicClosure K)).injective
        (by rw [map_neg, map_one, map_mul, hc, ← hi])⟩
    have hpos : 0 < Module.finrank K E := Module.finrank_pos
    have hE_le : Module.finrank K E ≤ 2 := hE_finrank.le.trans hle
    omega
  let vE : ValuativeRel E :=
    @ValuativeRel.comap E (AlgebraicClosure K) _ _ w₀.1 (algebraMap E (AlgebraicClosure K))
  obtain ⟨vhE, hvE_vhE, hvhE_ext⟩ := exists_isCoarsening_mem_extensions
    (isCoarsening_henselianPart v) (core_comap_algClosure_mem_extensions w₀ E)
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have hvhE_hens : @IsHenselian E _ vhE :=
    @IsHenselian.of_algebraic K E _ _ _ _ (henselianPart v) vhE hvhE_ext
      (isHenselian_henselianPart v)
  have halgE : IsAlgClosed (letI := vhE; 𝓀[E]) := by
    let := henselianPart v; let := vhE; have : ValuativeExtension K E := hvhE_ext
    let iE : E := ⟨i, IntermediateField.mem_adjoin_simple_self K i⟩
    have hiE2 : iE ^ 2 = -1 := Subtype.ext hi2
    have hiE_mem : iE ∈ 𝒪[E] := core_mem_integer_of_sq_eq_neg_one hiE2
    have hfE_ne1 : ValuativeExtension.inertiaDeg K E ≠ 1 := fun hf1 ↦ by
      obtain ⟨c, hc⟩ := ValuativeExtension.inertiaDeg_eq_one_iff.mp hf1
        (IsLocalRing.residue 𝒪[E] ⟨iE, hiE_mem⟩)
      refine hnot_sq_res ⟨c, (algebraMap 𝓀[K] 𝓀[E]).injective ?_⟩
      rw [map_neg, map_one, map_mul, hc, ← map_mul,
        show (⟨iE, hiE_mem⟩ : 𝒪[E]) * ⟨iE, hiE_mem⟩ = -1 from
          Subtype.ext (by rw [← sq]; exact hiE2), map_neg, map_one]
    have hfE_le : ValuativeExtension.inertiaDeg K E ≤ 2 := by
      have hfund := ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := E)
      have he_pos :=
        Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := E))
      rw [hE_deg] at hfund; exact (Nat.le_mul_of_pos_left _ he_pos).trans hfund
    have hfE_pos := ValuativeExtension.inertiaDeg_pos (K := K) (L := E)
    have hfE2 : Module.finrank 𝓀[K] 𝓀[E] = 2 := by
      change ValuativeExtension.inertiaDeg K E = 2; omega
    have : FiniteDimensional 𝓀[K] 𝓀[E] := Module.finite_of_finrank_pos (by omega)
    have : Algebra.IsAlgebraic 𝓀[K] 𝓀[E] := Algebra.IsAlgebraic.of_finite 𝓀[K] 𝓀[E]
    let : ValuativeRel Kh := vhKh.1; have : ValuativeExtension K Kh := vhKh.2
    have hfin_Kh : Module.finrank 𝓀[K] 𝓀[Kh] = 2 := hfKh2
    have : FiniteDimensional 𝓀[K] 𝓀[Kh] := Module.finite_of_finrank_pos (by omega)
    have : IsAlgClosed 𝓀[Kh] := halgKh; let φ : 𝓀[E] →ₐ[𝓀[K]] 𝓀[Kh] := IsAlgClosed.lift
    have hsurj : Function.Surjective φ := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq
        ((LinearMap.finrank_range_of_inj (f := φ.toLinearMap) φ.toRingHom.injective).trans
          (hfE2.trans hfin_Kh.symm)))
    exact core_isAlgClosed_of_ringEquiv
      (RingEquiv.ofBijective φ.toRingHom ⟨φ.toRingHom.injective, hsurj⟩).symm
  have hle : henselization w₀ ≤ E := henselization_le_of_isHenselian w₀ E
    (core_isHenselian_of_isCoarsening_and_residue hvE_vhE hvhE_hens
      (by
        let := vhE; let := residueValuativeRelOfIsCoarsening vE vhE hvE_vhE
        have : IsAlgClosed 𝓀[E] := halgE
        exact @IsHenselian.of_isSepClosed 𝓀[E] _ _ inferInstance))
  have : FiniteDimensional K Kh := finiteDimensional_henselization_of_isHenselianByFinite h
  have : FiniteDimensional K (henselization w₀) :=
    (Henselization.equivDefault K).toLinearEquiv.finiteDimensional
  have hH₀_fin : Module.finrank K (henselization w₀) = 2 := by
    have h1 : Module.finrank K (henselization w₀) ≤ 2 := hE_deg ▸
      LinearMap.finrank_le_finrank_of_injective
        (f := (IntermediateField.inclusion hle).toLinearMap)
        (IntermediateField.inclusion hle).injective
    have h2 : Module.finrank K (henselization w₀) ≠ 1 := fun h1' ↦
      h.1 ((isHenselian_iff_henselization_eq_bot w₀).mpr
        (IntermediateField.finrank_eq_one_iff.mp h1'))
    have hpos : 0 < Module.finrank K (henselization w₀) := Module.finrank_pos; omega
  have hH₀_eq : henselization w₀ = E := le_antisymm hle fun x hx ↦ by
    obtain ⟨y, hy⟩ := (LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq
      ((LinearMap.finrank_range_of_inj (f := (IntermediateField.inclusion hle).toLinearMap)
        (IntermediateField.inclusion hle).injective).trans (hH₀_fin.trans hE_deg.symm)))) ⟨x, hx⟩
    have hval : (y : AlgebraicClosure K) = x := congrArg Subtype.val hy; exact hval ▸ y.2
  have hKh_deg : Module.finrank K Kh = 2 :=
    ((Henselization.equivDefault K).toLinearEquiv.finrank_eq).trans hH₀_fin
  let iKh : Kh := (Henselization.equivDefault K).symm
    ⟨i, hH₀_eq.symm ▸ IntermediateField.mem_adjoin_simple_self K i⟩
  have hiKh2 : iKh ^ 2 = -1 := (Henselization.equivDefault K).injective <| by
    rw [map_pow, AlgEquiv.apply_symm_apply, map_neg, map_one]; exact Subtype.ext hi2
  let M : IntermediateField K Kh := IntermediateField.adjoin K ({iKh} : Set Kh)
  have hM_ne1 : Module.finrank K M ≠ 1 := fun h1 ↦ by
    have hMbot : M = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    have hi_mem : iKh ∈ (⊥ : IntermediateField K Kh) :=
      hMbot ▸ (IntermediateField.mem_adjoin_simple_self K iKh : iKh ∈ M)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hi_mem
    exact hnot_sq_K ⟨c, (algebraMap K Kh).injective
      (by rw [map_neg, map_one, map_mul, hc, ← sq, hiKh2])⟩
  have hM_mul : Module.finrank K M * Module.finrank M Kh = 2 := by
    rw [Module.finrank_mul_finrank K M Kh, hKh_deg]
  have hM2 : Module.finrank K M = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ ⟨_, hM_mul.symm⟩).resolve_left hM_ne1
  have hMKh1 : Module.finrank M Kh = 1 := by rw [hM2] at hM_mul; omega
  exact ⟨hKh_deg, iKh, hiKh2, IntermediateField.finrank_eq_one_iff_eq_top.mp hMKh1⟩

/-- A henselian-by-finite valued field `(K, v)` has exactly `2` extensions of `v` to its
henselization `Henselization K`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.13, Theorem 14.47). -/
theorem natCard_extensions_henselization_eq_two {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsHenselianByFinite K) :
    Nat.card (extensions K (Henselization K)) = 2 := by
  have : FiniteDimensional K (Henselization K) :=
    finiteDimensional_henselization_of_isHenselianByFinite h
  have hle : Nat.card (extensions K (Henselization K)) ≤ 2 :=
    (henselization_eq_adjoin_sqrt_neg_one h).1 ▸ natCard_extensions_le_finrank K (Henselization K)
  have hnot_sub : ¬ Subsingleton (extensions K (Henselization K)) := fun hsub ↦ by
    have heq : henselianPart v = v := isCoarsening_antisymm
      (coarseningSup_isCoarsening v (uniqExtFamily K (Henselization K) v) (fun _ hw ↦ hw.1)
        ⟨_, trivialValuativeRel_mem_uniqExtFamily K (Henselization K) v⟩ v
        ⟨isCoarsening_refl v, hsub⟩)
      (isCoarsening_henselianPart v)
    exact h.1 (heq ▸ isHenselian_henselianPart v)
  have hgt : 1 < Nat.card (extensions K (Henselization K)) :=
    Finite.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hnot_sub)
  omega

end ValuativeRel

end
