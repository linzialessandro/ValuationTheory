/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Theorem9_44
public import ValuationTheory.Henselian.UniqueExtension
public import ValuationTheory.Conjugacy

/-!
# Core valuation and Kuhlmann Lemmas 9.46–9.48

Formalizes the core valuation (**Kuhlmann, §9.14**) and **Lemmas 9.46, 9.47, 9.48**:
`coreFamily`, `coreValuativeRel`, `lemma9_46`, `lemma9_47`, and `lemma9_48`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemmas 9.46–9.48.
-/

@[expose] public section

noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Core valuation (Kuhlmann, §9.14) -/

/-- The family of coarsenings of `v` equal to `v` or having separably closed residue field
(**Kuhlmann, §9.14**). -/
def coreFamily {K : Type u} [Field K] (v : ValuativeRel K) : Set (ValuativeRel K) :=
  { w | IsCoarsening v w ∧ (w = v ∨ (letI := w; IsSepClosed 𝓀[K])) }

/-- The core valuation of `v` (**Kuhlmann, §9.14**), the chain infimum of `coreFamily v`. -/
@[instance_reducible]
def coreValuativeRel {K : Type u} [Field K] (v : ValuativeRel K) : ValuativeRel K :=
  coarseningInf v (coreFamily v) (fun _ hw ↦ hw.1) ⟨v, isCoarsening_refl v, Or.inl rfl⟩

/-- The core valuation of `v` is a coarsening of `v` (**Kuhlmann, §9.14**). -/
lemma isCoarsening_coreValuativeRel {K : Type u} [Field K] (v : ValuativeRel K) :
    IsCoarsening v (coreValuativeRel v) :=
  isCoarsening_coarseningInf v (coreFamily v) (fun _ hw ↦ hw.1)
    ⟨v, isCoarsening_refl v, Or.inl rfl⟩ v ⟨isCoarsening_refl v, Or.inl rfl⟩

/-- Any coarsening of `v` with separably closed residue field refines `coreValuativeRel v`
(**Kuhlmann, §9.14**). -/
lemma coreValuativeRel_isCoarsening_of_isSepClosed {K : Type u} [Field K] {v w : ValuativeRel K}
    (h : IsCoarsening v w) (hsep : letI := w; IsSepClosed 𝓀[K]) :
    IsCoarsening w (coreValuativeRel v) :=
  isCoarsening_coarseningInf v (coreFamily v) (fun _ hw ↦ hw.1)
    ⟨v, isCoarsening_refl v, Or.inl rfl⟩ w ⟨h, Or.inr hsep⟩

/-! ### Helper lemmas for Lemma 9.46 -/

private lemma isSepClosed_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [IsSepClosed R] : IsSepClosed S := by
  refine IsSepClosed.of_exists_root S fun p _ hp_irr hp_sep ↦ ?_
  have hq_deg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne'
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root _ hq_deg (Polynomial.Separable.map hp_sep)
  refine ⟨e r, e.symm.injective ?_⟩
  change e.symm.toRingHom (p.eval (e r)) = e.symm.toRingHom 0
  rw [map_zero, ← Polynomial.eval_map_apply]; simpa using hr

private lemma isSepClosed_residueField_of_isSepClosed {F : Type u} [Field F] [IsSepClosed F]
    [ValuativeRel F] : IsSepClosed 𝓀[F] := by
  refine IsSepClosed.of_exists_root 𝓀[F] fun fbar hfbar_monic hfbar_irr hfbar_sep ↦ ?_
  obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue 𝒪[F]) IsLocalRing.residue_surjective fbar)
    hfbar_monic
  let Fbar := AlgebraicClosure F; let f : F[X] := fO.map (algebraMap 𝒪[F] F)
  have hf_monic : f.Monic := hfO_monic.map _
  have hdeg : (f.map (algebraMap F Fbar)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap F Fbar).injective,
      Polynomial.degree_eq_natDegree hf_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[F] F),
      ← hfO_monic.natDegree_map (IsLocalRing.residue 𝒪[F]), hfO_map]
    exact (Polynomial.degree_pos_of_irreducible hfbar_irr).ne'
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (f.map (algebraMap F Fbar)) hdeg
  have hα : Polynomial.aeval α f = 0 := by rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  obtain ⟨⟨wbar, hwbar⟩⟩ := (inferInstance : Nonempty (extensions F Fbar))
  let := wbar; have : ValuativeExtension F Fbar := hwbar
  have : IsScalarTower 𝒪[F] 𝒪[Fbar] Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hα_int : IsIntegral 𝒪[F] α := ⟨fO, hfO_monic, by
    rw [Polynomial.eval₂_eq_eval_map]
    have hc : algebraMap 𝒪[F] Fbar = (algebraMap F Fbar).comp (algebraMap 𝒪[F] F) := by ext; rfl
    rw [hc, ← Polynomial.map_map]; exact hα_root⟩
  obtain ⟨αO, hαO⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hα_int.tower_top (A := 𝒪[Fbar]))
  have hcomp_res : (IsLocalRing.residue 𝒪[Fbar]).comp (algebraMap 𝒪[F] 𝒪[Fbar]) =
      (algebraMap 𝓀[F] 𝓀[Fbar]).comp (IsLocalRing.residue 𝒪[F]) := by
    ext x; exact (IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[F]) (S := 𝒪[Fbar]) x).symm
  have hres_eval (g : 𝒪[F][X]) :
      IsLocalRing.residue 𝒪[Fbar] (g.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO) =
        ((g.map (IsLocalRing.residue 𝒪[F])).map (algebraMap 𝓀[F] 𝓀[Fbar])).eval
          (IsLocalRing.residue 𝒪[Fbar] αO) := by
    rw [Polynomial.hom_eval₂, hcomp_res, ← Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]
  have hcoe_eval (g : 𝒪[F][X]) :
      algebraMap 𝒪[Fbar] Fbar (g.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO) =
        Polynomial.aeval α (g.map (algebraMap 𝒪[F] F)) := by
    have hc : (algebraMap 𝒪[Fbar] Fbar).comp (algebraMap 𝒪[F] 𝒪[Fbar]) =
        (algebraMap F Fbar).comp (algebraMap 𝒪[F] F) := by ext; rfl
    rw [Polynomial.hom_eval₂, hαO, hc, Polynomial.aeval_def, Polynomial.eval₂_map]
  have hα_deriv : Polynomial.aeval α f.derivative ≠ 0 := fun h0 ↦ by
    have hO0 : fO.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO = 0 :=
      IsFractionRing.injective 𝒪[Fbar] Fbar (by rw [hcoe_eval, map_zero]; exact hα)
    have hO'0 : fO.derivative.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO = 0 :=
      IsFractionRing.injective 𝒪[Fbar] Fbar (by
        rw [hcoe_eval, Polynomial.derivative_map, map_zero]; exact h0)
    have h1 := congrArg (IsLocalRing.residue 𝒪[Fbar]) hO0
    have h2 := congrArg (IsLocalRing.residue 𝒪[Fbar]) hO'0
    rw [hres_eval, hfO_map, map_zero] at h1
    rw [hres_eval, Polynomial.derivative_map, hfO_map, map_zero] at h2
    obtain ⟨u, q, huq⟩ := hfbar_sep
    have hbez := congrArg (fun p : 𝓀[F][X] ↦ (p.map (algebraMap 𝓀[F] 𝓀[Fbar])).eval
      (IsLocalRing.residue 𝒪[Fbar] αO)) huq
    simp [Polynomial.derivative_map, h1, h2] at hbez
  have hα_sep : IsSeparable F α := by
    have hint : IsIntegral F α := isAlgebraic_iff_isIntegral.mp ⟨f, hf_monic.ne_zero, hα⟩
    obtain ⟨q, hq⟩ := minpoly.dvd F α hα
    have hd : (minpoly F α).derivative ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.aeval α ∘ Polynomial.derivative) hq
      simp only [Function.comp_apply, Polynomial.derivative_mul, h0, zero_mul, zero_add,
        map_mul, minpoly.aeval, zero_mul] at this
      exact hα_deriv this
    exact (minpoly.irreducible hint).coprime_iff_not_dvd.mpr fun hdvd ↦
      not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hd)
        (Polynomial.natDegree_derivative_lt (minpoly.natDegree_pos hint).ne')
  have hbot : separableClosure F Fbar = ⊥ :=
    (IsSepClosed.separableClosure_eq_bot_iff F Fbar).mpr inferInstance
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
    (hbot ▸ IntermediateField.mem_separableClosure_iff.mpr hα_sep)
  have ha_mem : a ∈ 𝒪[F] := (mem_integer_iff_vle_one _ a).mpr <| by
    rw [← ValuativeExtension.vle_iff_vle (A := F) (B := Fbar), map_one, ha, ← hαO]
    exact (mem_integer_iff_vle_one wbar αO.1).mp αO.2
  let aO : 𝒪[F] := ⟨a, ha_mem⟩
  have haO_root : fO.eval aO = 0 := IsFractionRing.injective 𝒪[F] F <| by
    rw [map_zero, ← Polynomial.eval_map_apply]
    exact (algebraMap F Fbar).injective (by
      rw [map_zero, ← Polynomial.eval_map_apply, ha]; exact hα_root)
  exact ⟨IsLocalRing.residue 𝒪[F] aO, by rw [← hfO_map, Polynomial.eval_map_apply, haO_root,
    map_zero]⟩

private lemma isSepClosed_residue_of_coarseningByConvexSubgroup {K : Type u} [Field K]
    [v : ValuativeRel K] [hv : IsHenselian K] {H : Subgroup (ValueGroupWithZero K)ˣ}
    (hH : IsConvexSubgroup H)
    (hw_sep : letI := coarseningByConvexSubgroup H; IsSepClosed 𝓀[K]) : IsSepClosed 𝓀[K] := by
  let w := coarseningByConvexSubgroup (K := K) H
  have hvw : IsCoarsening v w := @isCoarsening_coarseningByConvexSubgroup K _ v H
  let Ow := (letI := w; 𝒪[K]); let Kw := (letI := w; 𝓀[K])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[K])
  let v2 : ValuativeRel Kw := @residueValuativeRelOfCoarsening K _ v H hH
  let φ : 𝒪[K] →+* Ow :=
    { toFun := fun x ↦ ⟨x.1, (isCoarsening_iff_integer_le v w).mp hvw x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ψ : 𝒪[K] →+* (letI := v2; 𝒪[Kw]) :=
    { toFun := fun x ↦ ⟨res (φ x), (mem_integer_iff_vle_one v2 _).mpr (by
        rw [← map_one res]; exact (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH (φ x) 1
          (by rw [map_one]; exact one_ne_zero)).mpr ((mem_integer_iff_vle_one v x.1).mp x.2))⟩
      map_one' := Subtype.ext (by change res (φ 1) = 1; rw [map_one, map_one])
      map_mul' := fun x y ↦ Subtype.ext (by
        change res (φ (x * y)) = res (φ x) * res (φ y); rw [map_mul, map_mul])
      map_zero' := Subtype.ext (by change res (φ 0) = 0; rw [map_zero, map_zero])
      map_add' := fun x y ↦ Subtype.ext (by
        change res (φ (x + y)) = res (φ x) + res (φ y); rw [map_add, map_add]) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := @IsLocalRing.residue_surjective Ow _ _ y.1
    have hv1 : v.vle x.1 1 := (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH x 1
      (by rw [map_one]; exact one_ne_zero)).mp
      (by rw [hx, map_one]; exact (mem_integer_iff_vle_one v2 y.1).mp y.2)
    exact ⟨⟨x.1, (mem_integer_iff_vle_one v x.1).mpr hv1⟩, Subtype.ext hx⟩
  have hψ_max (x : 𝒪[K]) :
      (letI := v2; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw]) ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    have hvle : v2.vle 1 (res (φ x)) ↔ v.vle 1 x.1 := by
      by_cases h0 : res (φ x) = 0
      · refine ⟨fun h ↦ (v2.not_vle_one_zero (h0 ▸ h)).elim, fun h ↦ ?_⟩
        have hw_lt : letI := w; valuation K x.1 < 1 := by
          let := w; exact (mem_maximalIdeal_iff_valuation_lt_one (φ x)).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0)
        have hv_lt : valuation K x.1 < 1 := by
          rw [← map_one (valuation K)]; exact valuation_lt_of_coarsening_lt hvw (by rwa [map_one])
        exact (not_le_of_gt hv_lt (by simpa using ((valuation K).vle_iff_le).mp h)).elim
      · rw [← map_one res]; exact @residueValuativeRelOfCoarsening_vle_iff K _ v H hH 1 (φ x) h0
    let := v2
    rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one, ← not_le,
      ← not_le, ← map_one (valuation Kw), ← (valuation Kw).vle_iff_le, ← map_one (valuation K),
      ← (valuation K).vle_iff_le]
    exact not_congr hvle
  obtain ⟨-, ⟨eRes⟩⟩ := @isHenselian_and_residueEquiv_of_surj K Kw _ _ v v2 hv ψ hψ_surj hψ_max
  have : letI := v2; IsSepClosed 𝓀[Kw] :=
    @isSepClosed_residueField_of_isSepClosed Kw _ hw_sep v2
  exact isSepClosed_of_ringEquiv eRes.symm

private def inclusionRingHom {K : Type u} [Field K] {w vc : ValuativeRel K}
    (hwc : IsCoarsening w vc) : (letI := w; 𝒪[K]) →+* (letI := vc; 𝒪[K]) where
  toFun x := ⟨x.1, (isCoarsening_iff_integer_le w vc).mp hwc x.2⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private lemma exists_coarsening_mem_finset {K : Type u} [Field K] {v : ValuativeRel K}
    {V : Set (ValuativeRel K)} (hV : ∀ w ∈ V, IsCoarsening v w) (hne : V.Nonempty)
    (w₀ : ValuativeRel K) (hw₀ : w₀ ∈ V) (s : Finset K)
    (hs : ∀ x ∈ s, (letI := coarseningInf v V hV hne; x ∈ 𝒪[K])) :
    ∃ w ∈ V, IsCoarsening w₀ w ∧ ∀ x ∈ s, (letI := w; x ∈ 𝒪[K]) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w₀, hw₀, isCoarsening_refl w₀, by simp⟩
  | @insert a t _ ih =>
    obtain ⟨w₁, hw₁, hw₀w₁, ht⟩ := ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)
    obtain ⟨w₂, hw₂, ha₂⟩ := (mem_integer_coarseningInf_iff v V hV hne a).mp
      (hs a (Finset.mem_insert_self a t))
    rcases isCoarsening_total (hV w₁ hw₁) (hV w₂ hw₂) with hle | hle
    · refine ⟨w₂, hw₂, isCoarsening_trans hw₀w₁ hle, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      exacts [ha₂, (isCoarsening_iff_integer_le w₁ w₂).mp hle (ht x hxt)]
    · refine ⟨w₁, hw₁, hw₀w₁, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      exacts [(isCoarsening_iff_integer_le w₂ w₁).mp hle ha₂, ht x hxt]

private lemma exists_poly_lift_of_coeff_mem {K : Type u} [Field K] {w vc : ValuativeRel K}
    (hwc : IsCoarsening w vc) (pO : (letI := vc; 𝒪[K])[X])
    (hp : ∀ i ≤ pO.natDegree, (letI := w; (pO.coeff i : K) ∈ 𝒪[K])) :
    ∃ pW : (letI := w; 𝒪[K])[X], pW.map (inclusionRingHom hwc) = pO := by
  let c : ℕ → (letI := w; 𝒪[K]) := fun i ↦
    ⟨(pO.coeff i : K), if hi : i ≤ pO.natDegree then hp i hi else by
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]⟩
  let pW : (letI := w; 𝒪[K])[X] :=
    ∑ i ∈ Finset.range (pO.natDegree + 1), Polynomial.monomial i (c i)
  have hsum (s : Finset ℕ) (k : ℕ) : (∑ i ∈ s, Polynomial.monomial i (c i)).coeff k =
      ∑ i ∈ s, (Polynomial.monomial i (c i)).coeff k := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  refine ⟨pW, ?_⟩; ext k
  rw [Polynomial.coeff_map, show pW.coeff k = _ from hsum _ k]; simp only [Polynomial.coeff_monomial]
  by_cases hk : k ≤ pO.natDegree
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; exact Subtype.ext rfl
    · intro b _ hbk; simp [hbk]
    · intro h; exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · have hz : ∑ i ∈ Finset.range (pO.natDegree + 1), (if i = k then c i else 0) = 0 :=
      Finset.sum_eq_zero fun b hb ↦ by have := Finset.mem_range.mp hb; simp [show b ≠ k by omega]
    rw [hz, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]

/-! ### Kuhlmann, §9.14, Lemma 9.46 -/

/-- **Kuhlmann, §9.14, Lemma 9.46**: let `(K, v)` be henselian. If `v` differs from its core
valuation `coreValuativeRel v`, then the residue fields of both `coreValuativeRel v` and `v` are
separably closed. In any case, `coreValuativeRel v ∈ coreFamily v`. -/
theorem lemma9_46 {K : Type u} [Field K] {v : ValuativeRel K} (hv : @IsHenselian K _ v) :
    (v ≠ coreValuativeRel v →
      (letI := coreValuativeRel v; IsSepClosed 𝓀[K]) ∧ (letI := v; IsSepClosed 𝓀[K])) ∧
    coreValuativeRel v ∈ coreFamily v := by
  have hmain : v ≠ coreValuativeRel v →
      (letI := coreValuativeRel v; IsSepClosed 𝓀[K]) ∧ (letI := v; IsSepClosed 𝓀[K]) := by
    intro hne
    have hex : ∃ w₀ ∈ coreFamily v, w₀ ≠ v := by
      by_contra hall; push Not at hall
      exact hne (isCoarsening_antisymm (isCoarsening_coreValuativeRel v)
        (coarseningInf_isCoarsening v (coreFamily v) (fun _ hw ↦ hw.1)
          ⟨v, isCoarsening_refl v, Or.inl rfl⟩ fun w hw ↦ hall w hw ▸ isCoarsening_refl v))
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := hex
    have hw₀_sep : letI := w₀; IsSepClosed 𝓀[K] := hw₀.2.resolve_left hw₀_ne
    refine ⟨?_, @isSepClosed_residue_of_coarseningByConvexSubgroup K _ v hv
      (coarseningKernel v w₀ hw₀.1) (isConvexSubgroup_coarseningKernel hw₀.1)
      (eq_coarseningByConvexSubgroup_of_isCoarsening hw₀.1 ▸ hw₀_sep)⟩
    let vc := coreValuativeRel v; let := vc
    refine IsSepClosed.of_exists_root 𝓀[K] fun fbar hfbar_monic hfbar_irr hfbar_sep ↦ ?_
    obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective (IsLocalRing.residue 𝒪[K]) IsLocalRing.residue_surjective fbar)
      hfbar_monic
    obtain ⟨ubar, qbar, huq⟩ := hfbar_sep
    obtain ⟨uO, huO_map⟩ :=
      Polynomial.map_surjective (IsLocalRing.residue 𝒪[K]) IsLocalRing.residue_surjective ubar
    obtain ⟨qO, hqO_map⟩ :=
      Polynomial.map_surjective (IsLocalRing.residue 𝒪[K]) IsLocalRing.residue_surjective qbar
    classical
    let s : Finset K :=
      (Finset.range (fO.natDegree + 1)).image (fun i ↦ (fO.coeff i : K)) ∪
      (Finset.range (uO.natDegree + 1)).image (fun i ↦ (uO.coeff i : K)) ∪
      (Finset.range (qO.natDegree + 1)).image (fun i ↦ (qO.coeff i : K))
    have hs : ∀ x ∈ s, x ∈ 𝒪[K] := fun x hx ↦ by
      simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
      exacts [(fO.coeff i).2, (uO.coeff i).2, (qO.coeff i).2]
    obtain ⟨w, hw, hw₀w, hsw⟩ := exists_coarsening_mem_finset (fun _ h ↦ h.1)
      ⟨v, isCoarsening_refl v, Or.inl rfl⟩ w₀ hw₀ s hs
    have hw_sep : letI := w; IsSepClosed 𝓀[K] :=
      hw.2.resolve_left fun heq ↦ hw₀_ne (isCoarsening_antisymm hw₀.1 (heq ▸ hw₀w))
    have hwc : IsCoarsening w vc := isCoarsening_coarseningInf v (coreFamily v) (fun _ h ↦ h.1)
      ⟨v, isCoarsening_refl v, Or.inl rfl⟩ w hw
    let ι := inclusionRingHom hwc
    have hι_inj : Function.Injective ι := fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)
    obtain ⟨fW, hfW_map⟩ := exists_poly_lift_of_coeff_mem hwc fO fun i hi ↦ hsw _
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)))
    obtain ⟨uW, huW_map⟩ := exists_poly_lift_of_coeff_mem hwc uO fun i hi ↦ hsw _
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)))
    obtain ⟨qW, hqW_map⟩ := exists_poly_lift_of_coeff_mem hwc qO fun i hi ↦ hsw _
      (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))
    have hfW_monic : fW.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]; apply hι_inj
      rw [← Polynomial.coeff_map, hfW_map, map_one,
        ← Polynomial.natDegree_map_eq_of_injective hι_inj, hfW_map]
      exact hfO_monic.leadingCoeff
    let resW : (letI := w; 𝒪[K]) →+* (letI := w; 𝓀[K]) := (letI := w; IsLocalRing.residue 𝒪[K])
    let fwbar := fW.map resW; let uwbar := uW.map resW; let qwbar := qW.map resW
    let rW := uW * fW + qW * fW.derivative - 1
    have hrW_map : rW.map ι = uO * fO + qO * fO.derivative - 1 := by
      simp only [rW, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.derivative_map, Polynomial.map_one, hfW_map, huW_map, hqW_map]
    have hrW_res : rW.map resW = 0 := by
      ext i; rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      have hcoeff_eq : (rW.coeff i).1 = ((rW.map ι).coeff i).1 := by rw [Polynomial.coeff_map]; rfl
      have hrO_max : (rW.map ι).coeff i ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
        refine (IsLocalRing.residue_eq_zero_iff _).mp ?_
        rw [← Polynomial.coeff_map, hrW_map]
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.derivative_map, Polynomial.map_one, hfO_map, huO_map, hqO_map,
          huq, sub_self, Polynomial.coeff_zero]
      have hlt := (mem_maximalIdeal_coarseningInf_iff v (coreFamily v) (fun _ h ↦ h.1)
        ⟨v, isCoarsening_refl v, Or.inl rfl⟩ ((rW.map ι).coeff i)).mp hrO_max w hw
      let := w; change IsLocalRing.residue 𝒪[K] (rW.coeff i) = 0
      refine (IsLocalRing.residue_eq_zero_iff (rW.coeff i)).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one (rW.coeff i)).mpr ?_)
      rwa [hcoeff_eq]
    have hfwbar_bez : uwbar * fwbar + qwbar * fwbar.derivative = 1 := sub_eq_zero.mp (by
      simpa only [rW, fwbar, uwbar, qwbar, Polynomial.map_sub, Polynomial.map_add,
        Polynomial.map_mul, Polynomial.derivative_map, Polynomial.map_one] using hrW_res)
    have hfwbar_deg : fwbar.degree ≠ 0 := by
      have hfbar_deg_ne : fbar.natDegree ≠ 0 := fun h0 ↦ hfbar_irr.not_isUnit <| by
        have hlc := hfbar_monic.leadingCoeff; rw [Polynomial.leadingCoeff, h0] at hlc
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hlc, map_one]; exact isUnit_one
      have hdeg_eq : fwbar.natDegree = fbar.natDegree := by
        rw [hfW_monic.natDegree_map resW, ← Polynomial.natDegree_map_eq_of_injective hι_inj,
          hfW_map, ← hfO_monic.natDegree_map (IsLocalRing.residue 𝒪[K]), hfO_map]
      rw [Polynomial.degree_eq_natDegree (hfW_monic.map resW).ne_zero, hdeg_eq]
      exact_mod_cast hfbar_deg_ne
    obtain ⟨abar, habar⟩ := @IsSepClosed.exists_root (letI := w; 𝓀[K]) _ hw_sep fwbar
      hfwbar_deg ⟨uwbar, qwbar, hfwbar_bez⟩
    have habar_deriv : fwbar.derivative.eval abar ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval abar) hfwbar_bez
      simp [Polynomial.IsRoot.def.mp habar, h0] at h1
    obtain ⟨a₀, ha₀⟩ := @IsLocalRing.residue_surjective (letI := w; 𝒪[K]) _ _ abar
    have ha₀_eval : (letI := w; fW.eval a₀ ∈ IsLocalRing.maximalIdeal 𝒪[K]) := by
      let := w; refine (IsLocalRing.residue_eq_zero_iff (fW.eval a₀)).mp ?_
      change resW (fW.eval a₀) = 0; rw [← Polynomial.eval_map_apply, ha₀]
      exact Polynomial.IsRoot.def.mp habar
    have ha₀_deriv : IsUnit (fW.derivative.eval a₀) := by
      let := w; refine (IsLocalRing.residue_ne_zero_iff_isUnit (fW.derivative.eval a₀)).mp ?_
      change resW (fW.derivative.eval a₀) ≠ 0
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, ha₀]; exact habar_deriv
    have hw_hens : @IsHenselian K _ w := @isHenselian_of_isCoarsening K _ v hv w hw.1
    obtain ⟨a, ha_root, -⟩ := (@IsHenselian.henselianLocalRing K _ w hw_hens).is_henselian
      fW hfW_monic a₀ ha₀_eval ha₀_deriv
    exact ⟨IsLocalRing.residue 𝒪[K] (ι a), by
      rw [← hfO_map, Polynomial.eval_map_apply, ← hfW_map, Polynomial.eval_map_apply,
        Polynomial.IsRoot.def.mp ha_root, map_zero, map_zero]⟩
  refine ⟨hmain, isCoarsening_coreValuativeRel v, ?_⟩
  by_cases heq : v = coreValuativeRel v
  · exact Or.inl heq.symm
  · exact Or.inr (hmain heq).1

/-! ### Kuhlmann, §9.14, Lemma 9.47 -/

/-- **Kuhlmann, §9.14, Lemma 9.47**: the core valuations of any two henselian valuations on a
field `K` are comparable. -/
theorem lemma9_47 {K : Type u} [Field K] {v₁ v₂ : ValuativeRel K}
    (h₁ : @IsHenselian K _ v₁) (h₂ : @IsHenselian K _ v₂) :
    IsComparable (coreValuativeRel v₁) (coreValuativeRel v₂) := by
  by_contra hinc
  let w₁ := coreValuativeRel v₁; let w₂ := coreValuativeRel v₂
  have hsep : letI := finestCommonCoarsening w₁ w₂; IsSepClosed 𝓀[K] :=
    corollary9_45 hinc (@isHenselian_of_isCoarsening K _ v₁ h₁ w₁ (isCoarsening_coreValuativeRel v₁))
      (@isHenselian_of_isCoarsening K _ v₂ h₂ w₂ (isCoarsening_coreValuativeRel v₂))
  have heq : finestCommonCoarsening w₁ w₂ = w₁ := isCoarsening_antisymm
    (coreValuativeRel_isCoarsening_of_isSepClosed (isCoarsening_trans
      (isCoarsening_coreValuativeRel v₁) (isCoarsening_finestCommonCoarsening_left w₁ w₂)) hsep)
    (isCoarsening_finestCommonCoarsening_left w₁ w₂)
  exact hinc (Or.inr (heq ▸ isCoarsening_finestCommonCoarsening_right w₁ w₂))

/-! ### Helper lemmas for Lemma 9.48 -/

private def integerEquivOfComap {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; 𝒪[L]) ≃+* (letI := w; 𝒪[L]) where
  toFun x := ⟨e x.1, (mem_integer_iff_vle_one w (e x.1)).mpr <| by
    have h := (@comap_vle_iff L L _ _ w e.toRingHom x.1 1).mp
      ((mem_integer_iff_vle_one (@ValuativeRel.comap L L _ _ w e.toRingHom) x.1).mp x.2)
    rwa [map_one] at h⟩
  invFun y := ⟨e.symm y.1,
    (mem_integer_iff_vle_one (@ValuativeRel.comap L L _ _ w e.toRingHom) (e.symm y.1)).mpr <|
      (@comap_vle_iff L L _ _ w e.toRingHom (e.symm y.1) 1).mpr
        (by rw [e.apply_symm_apply, map_one]; exact (mem_integer_iff_vle_one w y.1).mp y.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' x y := Subtype.ext (map_mul e x.1 y.1)
  map_add' x y := Subtype.ext (map_add e x.1 y.1)

private lemma ringEquiv_mem_maximalIdeal_iff {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (x : R) :
    e x ∈ IsLocalRing.maximalIdeal S ↔ x ∈ IsLocalRing.maximalIdeal R := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
    _root_.mem_nonunits_iff, _root_.mem_nonunits_iff]
  exact not_congr ⟨fun hu ↦ e.symm_apply_apply x ▸ hu.map e.symm.toRingHom,
    fun hu ↦ hu.map e.toRingHom⟩

private def residueEquivOfComap {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; 𝓀[L]) ≃+* (letI := w; 𝓀[L]) :=
  let φ := integerEquivOfComap w e
  let π : (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; 𝒪[L]) →+* (letI := w; 𝓀[L]) :=
    (letI := w; IsLocalRing.residue 𝒪[L]).comp φ.toRingHom
  have hker : RingHom.ker π =
      (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; IsLocalRing.maximalIdeal 𝒪[L]) := by
    ext x; change (letI := w; IsLocalRing.residue 𝒪[L] (φ x) = 0) ↔ _
    rw [(letI := w; IsLocalRing.residue_eq_zero_iff (φ x))]
    exact @ringEquiv_mem_maximalIdeal_iff _ _ _ _
      (letI := @ValuativeRel.comap L L _ _ w e.toRingHom; inferInstance)
      (letI := w; inferInstance) φ x
  (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((letI := w; IsLocalRing.residue_surjective).comp φ.surjective))

private lemma isCoarsening_comap_iff {L : Type u} [Field L] (v w : ValuativeRel L) (e : L ≃+* L) :
    IsCoarsening (@ValuativeRel.comap L L _ _ v e.toRingHom)
      (@ValuativeRel.comap L L _ _ w e.toRingHom) ↔ IsCoarsening v w := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ (@comap_vle_iff L L _ _ w e.toRingHom _ _).mpr
    (h _ _ ((@comap_vle_iff L L _ _ v e.toRingHom _ _).mp hxy))⟩
  have h1 : (@ValuativeRel.comap L L _ _ v e.toRingHom).vle (e.symm x) (e.symm y) :=
    (@comap_vle_iff L L _ _ v e.toRingHom _ _).mpr (by simpa using hxy)
  simpa using (@comap_vle_iff L L _ _ w e.toRingHom _ _).mp (h _ _ h1)

private lemma comap_ringEquiv_symm {L : Type u} [Field L] (w : ValuativeRel L) (e : L ≃+* L) :
    @ValuativeRel.comap L L _ _ (@ValuativeRel.comap L L _ _ w e.symm.toRingHom) e.toRingHom = w := by
  rw [@comap_comap L L L _ _ _ w e.symm.toRingHom e.toRingHom,
    show e.symm.toRingHom.comp e.toRingHom = RingHom.id L from RingHom.ext e.symm_apply_apply,
    @comap_id L _ w]

private lemma coreValuativeRel_comap {L : Type u} [Field L] (v : ValuativeRel L) (e : L ≃+* L) :
    coreValuativeRel (@ValuativeRel.comap L L _ _ v e.toRingHom) =
      @ValuativeRel.comap L L _ _ (coreValuativeRel v) e.toRingHom := by
  let ve := @ValuativeRel.comap L L _ _ v e.toRingHom
  refine isCoarsening_antisymm ?_ ?_
  · refine coarseningInf_isCoarsening ve (coreFamily ve) (fun _ hw ↦ hw.1)
      ⟨ve, isCoarsening_refl ve, Or.inl rfl⟩ fun w hw ↦ ?_
    let w' := @ValuativeRel.comap L L _ _ w e.symm.toRingHom
    have hw'_eq : @ValuativeRel.comap L L _ _ w' e.toRingHom = w := comap_ringEquiv_symm w e
    have hw'_mem : w' ∈ coreFamily v := by
      refine ⟨(isCoarsening_comap_iff v w' e).mp (hw'_eq.symm ▸ hw.1), ?_⟩
      rcases hw.2 with rfl | hsep
      · exact Or.inl (by simpa [w', ve] using comap_ringEquiv_symm v e.symm)
      · exact Or.inr (@isSepClosed_of_ringEquiv _ _ _ _ (residueEquivOfComap w e.symm).symm hsep)
    rw [← hw'_eq, isCoarsening_comap_iff]
    exact isCoarsening_coarseningInf v (coreFamily v) (fun _ h ↦ h.1)
      ⟨v, isCoarsening_refl v, Or.inl rfl⟩ w' hw'_mem
  · have hstep : IsCoarsening (coreValuativeRel v)
        (@ValuativeRel.comap L L _ _ (coreValuativeRel ve) e.symm.toRingHom) := by
      refine coarseningInf_isCoarsening v (coreFamily v) (fun _ hw ↦ hw.1)
        ⟨v, isCoarsening_refl v, Or.inl rfl⟩ fun w hw ↦ ?_
      rw [← isCoarsening_comap_iff w _ e, comap_ringEquiv_symm]
      refine isCoarsening_coarseningInf ve (coreFamily ve) (fun _ h ↦ h.1)
        ⟨ve, isCoarsening_refl ve, Or.inl rfl⟩ _ ⟨(isCoarsening_comap_iff v w e).mpr hw.1, ?_⟩
      rcases hw.2 with rfl | hsep
      · exact Or.inl rfl
      · exact Or.inr (@isSepClosed_of_ringEquiv _ _ _ _ (residueEquivOfComap w e).symm hsep)
    simpa [comap_ringEquiv_symm] using (isCoarsening_comap_iff _ _ e).mpr hstep

/-! ### Kuhlmann, §9.14, Lemma 9.48 -/

/-- **Kuhlmann, §9.14, Lemma 9.48**: if `(L|K, v)` is a normal algebraic extension with `(L, v)`
henselian, then the restriction of the core valuation `coreValuativeRel v` to `K` is henselian. -/
theorem lemma9_48 {K L : Type u} [Field K] [Field L] [Algebra K L] [Normal K L]
    {v : ValuativeRel L} (hv : @IsHenselian L _ v) :
    @IsHenselian K _ (@ValuativeRel.comap K L _ _ (coreValuativeRel v) (algebraMap K L)) := by
  let vc := coreValuativeRel v; let wK := @ValuativeRel.comap K L _ _ vc (algebraMap K L)
  have hvc_mem : vc ∈ @extensions K L _ _ _ wK := by
    let := vc; exact ValuativeExtension.of_comap K L
  have hvc_fixed (σ : L ≃ₐ[K] L) : @ValuativeRel.comap L L _ _ vc (σ : L →+* L) = vc := by
    have hσ_eq : (σ : L →+* L) = σ.toRingEquiv.toRingHom := by ext x; rfl
    rw [hσ_eq]
    have hvσ : @IsHenselian L _ (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) :=
      (@isHenselian_and_residueEquiv_of_surj L L _ _ v
        (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) hv
        (integerEquivOfComap v σ.toRingEquiv).symm.toRingHom
        (integerEquivOfComap v σ.toRingEquiv).symm.surjective
        (fun x ↦ @ringEquiv_mem_maximalIdeal_iff _ _ _ _ (letI := v; inferInstance)
          (letI := @ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom; inferInstance)
          (integerEquivOfComap v σ.toRingEquiv).symm x)).1
    let vcσ := @ValuativeRel.comap L L _ _ vc σ.toRingEquiv.toRingHom
    have hcomp : IsComparable vc vcσ := by
      rw [show vcσ = coreValuativeRel (@ValuativeRel.comap L L _ _ v σ.toRingEquiv.toRingHom) from
        (coreValuativeRel_comap v σ.toRingEquiv).symm]
      exact lemma9_47 hv hvσ
    have hvcσ_mem : vcσ ∈ @extensions K L _ _ _ wK := by
      rw [mem_extensions]; let := wK; let := vcσ; refine ⟨fun x y ↦ ?_⟩
      change vc.vle (σ (algebraMap K L x)) (σ (algebraMap K L y)) ↔
        vc.vle (algebraMap K L x) (algebraMap K L y)
      rw [σ.commutes x, σ.commutes y]
    have hB₁ := (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK vc).mp hvc_mem
    have hB₂ := (@mem_extensions_iff_mem_lyingOver K L _ _ _ wK vcσ).mp hvcσ_mem
    have hle {u₁ u₂ : ValuativeRel L} (h : IsCoarsening u₁ u₂) :
        valuationSubringEquiv L u₁ ≤ valuationSubringEquiv L u₂ := fun x hx ↦
      (mem_valuationSubringEquiv_iff u₂).mpr (h x 1 ((mem_valuationSubringEquiv_iff u₁).mp hx))
    refine (valuationSubringEquiv L).injective ?_
    rcases hcomp with h12 | h21
    · exact (ValuationSubring.eq_of_le_of_mem_lyingOver hB₁ hB₂ (hle h12)).symm
    · exact ValuationSubring.eq_of_le_of_mem_lyingOver hB₂ hB₁ (hle h21)
  have hsub_L : Subsingleton (@extensions K L _ _ _ wK) := by
    let := wK; refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
    obtain ⟨σ₁, hσ₁⟩ := exists_comap_eq_of_mem_extensions hvc_mem w₁.2
    obtain ⟨σ₂, hσ₂⟩ := exists_comap_eq_of_mem_extensions hvc_mem w₂.2
    rw [← hσ₁, ← hσ₂, hvc_fixed σ₁, hvc_fixed σ₂]
  let := wK; rw [isHenselian_iff_subsingleton_extensions_algebraicClosure K]
  refine ⟨fun w₁ w₂ ↦ Subtype.ext ?_⟩
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (φ.commutes x).symm
  have : Algebra.IsAlgebraic L (AlgebraicClosure K) :=
    ⟨fun x ↦ isAlgebraic_iff_isIntegral.mpr
      ((isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic (R := K) x)).tower_top
        (A := L))⟩
  have hmem_L (w : extensions K (AlgebraicClosure K)) :
      w.1 ∈ @extensions L (AlgebraicClosure K) _ _ _ vc := by
    have hmem_ext :
        @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K) ∈
          extensions K L := by
      rw [mem_extensions]
      let := @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K)
      refine ⟨fun x y ↦ ?_⟩
      change w.1.vle (φ (algebraMap K L x)) (φ (algebraMap K L y)) ↔ wK.vle x y
      rw [φ.commutes x, φ.commutes y]
      let := w.1; have : ValuativeExtension K (AlgebraicClosure K) := w.2
      exact ValuativeExtension.vle_iff_vle
    have hu_eq : @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
        (φ : L →+* AlgebraicClosure K) = vc :=
      congrArg Subtype.val (Subsingleton.elim (⟨_, hmem_ext⟩ : extensions K L) ⟨vc, hvc_mem⟩)
    rw [mem_extensions]; let := vc; let := w.1; refine ⟨fun x y ↦ ?_⟩
    change w.1.vle (φ x) (φ y) ↔ vc.vle x y; rw [← hu_eq]
    exact (@comap_vle_iff L (AlgebraicClosure K) _ _ w.1 (φ : L →+* AlgebraicClosure K) x y).symm
  have hvc_hens : @IsHenselian L _ vc :=
    @isHenselian_of_isCoarsening L _ v hv vc (isCoarsening_coreValuativeRel v)
  have : Subsingleton (@extensions L (AlgebraicClosure K) _ _ _ vc) :=
    @IsHenselian.subsingleton_extensions L (AlgebraicClosure K) _ _ _ _ vc hvc_hens
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨w₁.1, hmem_L w₁⟩ : @extensions L (AlgebraicClosure K) _ _ _ vc)
      ⟨w₂.1, hmem_L w₂⟩)

end ValuativeRel

end
