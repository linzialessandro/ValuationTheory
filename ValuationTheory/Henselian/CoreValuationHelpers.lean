/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Theorem9_44
public import ValuationTheory.Henselian.UniqueExtension

/-!
# Core valuation and Kuhlmann Lemma 9.46

Defines `coreFamily`, `coreValuativeRel`, and proves **Kuhlmann, §9.14, Lemma 9.46** together with
the separably closed residue field helpers needed by `CoreValuation.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.14, Lemma 9.46.
-/

@[expose] public section

noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Core valuation (Kuhlmann, §9.14) -/

/-- The family `V` of coarsenings of `v` equal to `v` or having separably closed residue field
(**Kuhlmann, §9.14**). This matches Kuhlmann's `V` on a henselian field `K` (where `K^h = K`); for
a general valued field `K`, the core valuation is obtained by restricting from `K^h`. -/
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

/-- Transfer `IsSepClosed` along a ring isomorphism of fields. (Kuhlmann, Lemma 9.46) -/
lemma isSepClosed_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [IsSepClosed R] : IsSepClosed S := by
  refine IsSepClosed.of_exists_root S fun p _ hp_irr hp_sep ↦ ?_
  have hq_deg : (p.map e.symm.toRingHom).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
    exact (Polynomial.degree_pos_of_irreducible hp_irr).ne'
  obtain ⟨r, hr⟩ := IsSepClosed.exists_root _ hq_deg (Polynomial.Separable.map hp_sep)
  refine ⟨e r, e.symm.injective ?_⟩
  change e.symm.toRingHom (p.eval (e r)) = e.symm.toRingHom 0
  rw [map_zero, ← Polynomial.eval_map_apply]; simpa using hr

/-- The residue field of a separably closed valued field is separably closed.
(Kuhlmann, Lemma 9.46) -/
lemma isSepClosed_residueField_of_isSepClosed {F : Type u} [Field F] [IsSepClosed F]
    [ValuativeRel F] : IsSepClosed 𝓀[F] := by
  classical
  refine IsSepClosed.of_exists_root 𝓀[F] fun fbar hfbar_monic hfbar_irr hfbar_sep ↦ ?_
  obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue 𝒪[F]) IsLocalRing.residue_surjective fbar)
    hfbar_monic
  let Fbar := AlgebraicClosure F
  let f : F[X] := fO.map (algebraMap 𝒪[F] F)
  have hf_monic : f.Monic := hfO_monic.map _
  have hf_deg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hf_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[F] F),
      ← hfO_monic.natDegree_map (IsLocalRing.residue 𝒪[F]), hfO_map,
      ← Polynomial.degree_eq_natDegree hfbar_monic.ne_zero]
    exact (Polynomial.degree_pos_of_irreducible hfbar_irr).ne'
  have hf_sep : f.Separable := by
    by_contra hnot
    set g := EuclideanDomain.gcd f f.derivative
    have hg_not_unit : ¬ IsUnit g := fun hu ↦ hnot <| by
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      refine ⟨v * EuclideanDomain.gcdA f f.derivative,
        v * EuclideanDomain.gcdB f f.derivative, ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab f f.derivative
      calc v * EuclideanDomain.gcdA f f.derivative * f +
            v * EuclideanDomain.gcdB f f.derivative * f.derivative
          = v * (f * EuclideanDomain.gcdA f f.derivative +
              f.derivative * EuclideanDomain.gcdB f f.derivative) := by ring
        _ = v * g := by rw [← hbez]
        _ = 1 := hv
    have hg_deg : (g.map (algebraMap F Fbar)).degree ≠ 0 := by
      rw [Polynomial.degree_map_eq_of_injective (algebraMap F Fbar).injective]
      exact fun h0 ↦ hg_not_unit (Polynomial.isUnit_iff_degree_eq_zero.mpr h0)
    obtain ⟨α, hα_g⟩ := IsAlgClosed.exists_root (g.map (algebraMap F Fbar)) hg_deg
    have hα_g' : Polynomial.aeval α g = 0 := by
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hα : Polynomial.aeval α f = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left f f.derivative
      rw [hq, map_mul, hα_g', zero_mul]
    have hα' : Polynomial.aeval α f.derivative = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right f f.derivative
      rw [hq, map_mul, hα_g', zero_mul]
    obtain ⟨⟨wbar, hwbar⟩⟩ := (inferInstance : Nonempty (extensions F Fbar))
    let := wbar; have : ValuativeExtension F Fbar := hwbar
    have : IsScalarTower 𝒪[F] 𝒪[Fbar] Fbar := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have hα_int : IsIntegral 𝒪[F] α := ⟨fO, hfO_monic, by
      have hc : algebraMap 𝒪[F] Fbar = (algebraMap F Fbar).comp (algebraMap 𝒪[F] F) := by ext; rfl
      rw [hc, ← Polynomial.eval₂_map, ← Polynomial.aeval_def]
      exact hα⟩
    obtain ⟨αO, hαO⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (hα_int.tower_top (A := 𝒪[Fbar]))
    have hcomp_res : (IsLocalRing.residue 𝒪[Fbar]).comp (algebraMap 𝒪[F] 𝒪[Fbar]) =
        (algebraMap 𝓀[F] 𝓀[Fbar]).comp (IsLocalRing.residue 𝒪[F]) := by
      ext x
      exact (IsLocalRing.ResidueField.algebraMap_residue (R := 𝒪[F]) (S := 𝒪[Fbar]) x).symm
    have hres_eval (p : 𝒪[F][X]) :
        IsLocalRing.residue 𝒪[Fbar] (p.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO) =
          ((p.map (IsLocalRing.residue 𝒪[F])).map (algebraMap 𝓀[F] 𝓀[Fbar])).eval
            (IsLocalRing.residue 𝒪[Fbar] αO) := by
      rw [Polynomial.hom_eval₂, hcomp_res, ← Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]
    have hcoe_eval (p : 𝒪[F][X]) :
        algebraMap 𝒪[Fbar] Fbar (p.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO) =
          Polynomial.aeval α (p.map (algebraMap 𝒪[F] F)) := by
      have hc : (algebraMap 𝒪[Fbar] Fbar).comp (algebraMap 𝒪[F] 𝒪[Fbar]) =
          (algebraMap F Fbar).comp (algebraMap 𝒪[F] F) := by ext; rfl
      rw [Polynomial.hom_eval₂, hαO, hc, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hO0 : fO.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO = 0 :=
      IsFractionRing.injective 𝒪[Fbar] Fbar (by rw [hcoe_eval, map_zero]; exact hα)
    have hO'0 : fO.derivative.eval₂ (algebraMap 𝒪[F] 𝒪[Fbar]) αO = 0 :=
      IsFractionRing.injective 𝒪[Fbar] Fbar (by
        rw [hcoe_eval, ← Polynomial.derivative_map, map_zero]; exact hα')
    have h1 := congrArg (IsLocalRing.residue 𝒪[Fbar]) hO0
    have h2 := congrArg (IsLocalRing.residue 𝒪[Fbar]) hO'0
    rw [hres_eval, hfO_map, map_zero] at h1
    rw [hres_eval, ← Polynomial.derivative_map, hfO_map, map_zero] at h2
    obtain ⟨u, q, huq⟩ := hfbar_sep
    have hbez := congrArg (fun p : 𝓀[F][X] ↦ (p.map (algebraMap 𝓀[F] 𝓀[Fbar])).eval
      (IsLocalRing.residue 𝒪[Fbar] αO)) huq
    simp [h1, h2] at hbez
  obtain ⟨a, ha⟩ := IsSepClosed.exists_root f hf_deg hf_sep
  have ha_int : IsIntegral 𝒪[F] a := ⟨fO, hfO_monic, by
    rw [← Polynomial.eval_map]; exact ha⟩
  obtain ⟨aO, haO⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ha_int
  have haO_root : fO.eval aO = 0 := IsFractionRing.injective 𝒪[F] F <| by
    rw [map_zero, ← Polynomial.eval_map_apply, haO]
    exact ha
  exact ⟨IsLocalRing.residue 𝒪[F] aO, by
    rw [← hfO_map, Polynomial.eval_map_apply, haO_root, map_zero]⟩

private lemma isSepClosed_residue_of_coarseningByConvexSubgroup {K : Type u} [Field K]
    [v : ValuativeRel K] [hv : IsHenselian K] {H : Subgroup (ValueGroupWithZero K)ˣ}
    (hH : IsConvexSubgroup H)
    (hw_sep : letI := coarseningByConvexSubgroup H; IsSepClosed 𝓀[K]) : IsSepClosed 𝓀[K] := by
  let w := coarseningByConvexSubgroup (K := K) H
  have hvw : IsCoarsening v w := @isCoarsening_coarseningByConvexSubgroup K _ v H
  let Ow := (letI := w; 𝒪[K]); let Kw := (letI := w; 𝓀[K])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[K])
  let v2 : ValuativeRel Kw := @residueValuativeRelOfCoarsening K _ v H hH
  let := v; have := hv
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
        exact (not_le_of_gt hv_lt
          (by have h' := ((valuation K).vle_iff_le).mp h; rwa [map_one] at h')).elim
      · rw [← map_one res]; exact @residueValuativeRelOfCoarsening_vle_iff K _ v H hH 1 (φ x) h0
    let := v2
    rw [mem_maximalIdeal_iff_valuation_lt_one, mem_maximalIdeal_iff_valuation_lt_one, ← not_le,
      ← not_le, ← map_one (valuation Kw), ← (valuation Kw).vle_iff_le, ← map_one (valuation K),
      ← (valuation K).vle_iff_le]
    exact not_congr hvle
  obtain ⟨-, ⟨eRes⟩⟩ := @isHenselian_and_residueEquiv_of_surj K Kw _ _ v v2 hv ψ hψ_surj hψ_max
  have hsep2 : letI := v2; IsSepClosed 𝓀[Kw] :=
    @isSepClosed_residueField_of_isSepClosed Kw _ hw_sep v2
  exact @isSepClosed_of_ringEquiv (letI := v2; 𝓀[Kw]) 𝓀[K] _ _ eRes.symm hsep2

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
  rw [Polynomial.coeff_map, show pW.coeff k = _ from hsum _ k]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ≤ pO.natDegree
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; rfl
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
    have hcore_ne : (coreFamily v).Nonempty := ⟨v, isCoarsening_refl v, Or.inl rfl⟩
    have hex : ∃ w₀ ∈ coreFamily v, w₀ ≠ v := by
      by_contra hall; push Not at hall
      exact hne (isCoarsening_antisymm (isCoarsening_coreValuativeRel v)
        (coarseningInf_isCoarsening v (coreFamily v) (fun _ hw ↦ hw.1)
          hcore_ne fun w hw ↦ hall w hw ▸ isCoarsening_refl v))
    obtain ⟨w₀, hw₀, hw₀_ne⟩ := hex
    have hw₀_sep : letI := w₀; IsSepClosed 𝓀[K] := hw₀.2.resolve_left hw₀_ne
    refine ⟨?_, @isSepClosed_residue_of_coarseningByConvexSubgroup K _ v hv
      (coarseningKernel v w₀ hw₀.1) (isConvexSubgroup_coarseningKernel hw₀.1)
      (eq_coarseningByConvexSubgroup_of_isCoarsening hw₀.1 ▸ hw₀_sep)⟩
    let vc := coreValuativeRel v; let := vc
    let Ovc := 𝒪[K]; let resVc : Ovc →+* 𝓀[K] := IsLocalRing.residue 𝒪[K]
    refine IsSepClosed.of_exists_root 𝓀[K] fun fbar hfbar_monic hfbar_irr hfbar_sep ↦ ?_
    obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective resVc IsLocalRing.residue_surjective fbar)
      hfbar_monic
    obtain ⟨ubar, qbar, huq⟩ := hfbar_sep
    obtain ⟨uO, huO_map⟩ :=
      Polynomial.map_surjective resVc IsLocalRing.residue_surjective ubar
    obtain ⟨qO, hqO_map⟩ :=
      Polynomial.map_surjective resVc IsLocalRing.residue_surjective qbar
    classical
    let s : Finset K :=
      (Finset.range (fO.natDegree + 1)).image (fun i ↦ (fO.coeff i : K)) ∪
      (Finset.range (uO.natDegree + 1)).image (fun i ↦ (uO.coeff i : K)) ∪
      (Finset.range (qO.natDegree + 1)).image (fun i ↦ (qO.coeff i : K))
    have hs : ∀ x ∈ s, x ∈ Ovc := fun x hx ↦ by
      simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hx
      rcases hx with (⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
      exacts [(fO.coeff i).2, (uO.coeff i).2, (qO.coeff i).2]
    obtain ⟨w, hw, hw₀w, hsw⟩ := exists_coarsening_mem_finset (v := v) (V := coreFamily v)
      (fun _ h ↦ h.1) hcore_ne w₀ hw₀ s hs
    have hw_sep : letI := w; IsSepClosed 𝓀[K] :=
      hw.2.resolve_left fun heq ↦ hw₀_ne (isCoarsening_antisymm (heq ▸ hw₀w) hw₀.1)
    have hwc : IsCoarsening w vc := isCoarsening_coarseningInf v (coreFamily v) (fun _ h ↦ h.1)
      hcore_ne w hw
    let ι := inclusionRingHom hwc
    have hι_inj : Function.Injective ι := fun _ _ h ↦
      Subtype.ext (congrArg (Subtype.val : Ovc → K) h)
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
    let Ow := (letI := w; 𝒪[K])
    let resW : Ow →+* (letI := w; 𝓀[K]) := (letI := w; IsLocalRing.residue 𝒪[K])
    let fwbar := fW.map resW; let uwbar := uW.map resW; let qwbar := qW.map resW
    let rW := uW * fW + qW * fW.derivative - 1
    have hrW_map : rW.map ι = uO * fO + qO * fO.derivative - 1 := by
      dsimp only [rW]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_one, ← Polynomial.derivative_map, hfW_map, huW_map, hqW_map]
    have hrW_res : rW.map resW = 0 := by
      ext i; rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      have hcoeff_eq : (rW.coeff i).1 = ((rW.map ι).coeff i).1 := by
        rw [Polynomial.coeff_map]; rfl
      have hrO_max : (rW.map ι).coeff i ∈ IsLocalRing.maximalIdeal Ovc := by
        refine (IsLocalRing.residue_eq_zero_iff _).mp ?_
        change resVc ((rW.map ι).coeff i) = 0
        rw [← Polynomial.coeff_map, hrW_map, Polynomial.map_sub, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one, ← Polynomial.derivative_map,
          hfO_map, huO_map, hqO_map, huq, sub_self, Polynomial.coeff_zero]
      have hlt := (mem_maximalIdeal_coarseningInf_iff v (coreFamily v) (fun _ h ↦ h.1)
        hcore_ne ((rW.map ι).coeff i)).mp hrO_max w hw
      let := w; change IsLocalRing.residue 𝒪[K] (rW.coeff i) = 0
      refine (IsLocalRing.residue_eq_zero_iff (rW.coeff i)).mpr
        ((mem_maximalIdeal_iff_valuation_lt_one (rW.coeff i)).mpr ?_)
      rwa [hcoeff_eq]
    have hfwbar_bez : uwbar * fwbar + qwbar * fwbar.derivative = 1 := by
      apply sub_eq_zero.mp
      rw [← hrW_res]
      dsimp only [rW, fwbar, uwbar, qwbar]
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_one, Polynomial.derivative_map]
    have hfwbar_deg : fwbar.degree ≠ 0 := by
      have hdeg_eq : fwbar.natDegree = fbar.natDegree := by
        rw [hfW_monic.natDegree_map resW, ← Polynomial.natDegree_map_eq_of_injective hι_inj,
          hfW_map, ← hfO_monic.natDegree_map resVc, hfO_map]
      rw [Polynomial.degree_eq_natDegree (hfW_monic.map resW).ne_zero, hdeg_eq,
        ← Polynomial.degree_eq_natDegree hfbar_monic.ne_zero]
      exact (Polynomial.degree_pos_of_irreducible hfbar_irr).ne'
    obtain ⟨abar, habar⟩ := @IsSepClosed.exists_root (letI := w; 𝓀[K]) _ hw_sep fwbar
      hfwbar_deg ⟨uwbar, qwbar, hfwbar_bez⟩
    have habar_deriv : fwbar.derivative.eval abar ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (Polynomial.eval abar) hfwbar_bez
      simp [Polynomial.IsRoot.def.mp habar, h0] at h1
    obtain ⟨a₀, ha₀⟩ := @IsLocalRing.residue_surjective Ow _ _ abar
    have ha₀_eval : fW.eval a₀ ∈ IsLocalRing.maximalIdeal Ow := by
      refine (IsLocalRing.residue_eq_zero_iff (fW.eval a₀)).mp ?_
      change resW (fW.eval a₀) = 0; rw [← Polynomial.eval_map_apply, ha₀]
      exact Polynomial.IsRoot.def.mp habar
    have ha₀_deriv : IsUnit (fW.derivative.eval a₀) := by
      refine (IsLocalRing.residue_ne_zero_iff_isUnit (fW.derivative.eval a₀)).mp ?_
      change resW (fW.derivative.eval a₀) ≠ 0
      rw [← Polynomial.eval_map_apply, ← Polynomial.derivative_map, ha₀]; exact habar_deriv
    have hw_hens : @IsHenselian K _ w := @isHenselian_of_isCoarsening K _ v hv w hw.1
    obtain ⟨a, ha_root, -⟩ := (@IsHenselian.henselianLocalRing K _ w hw_hens).is_henselian
      fW hfW_monic a₀ ha₀_eval ha₀_deriv
    exact ⟨resVc (ι a), by
      rw [← hfO_map, Polynomial.eval_map_apply, ← hfW_map, Polynomial.eval_map_apply,
        Polynomial.IsRoot.def.mp ha_root, map_zero, map_zero]⟩
  refine ⟨hmain, isCoarsening_coreValuativeRel v, ?_⟩
  by_cases heq : v = coreValuativeRel v
  · exact Or.inl heq.symm
  · exact Or.inr (hmain heq).1

end ValuativeRel

end
