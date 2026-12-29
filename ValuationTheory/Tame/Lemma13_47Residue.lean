/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma13_47Coarsening

/-!
# Kuhlmann Lemma 13.47: place decompositions of separably tame fields

Formalizes `isTameField_residueValuativeRelOfCoarsening`
(**Kuhlmann, §13.10, Lemma 13.47**).
-/

@[expose] public section

open scoped Polynomial ValuativeRel
open Polynomial IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

local notation "K̃" => AlgebraicClosure

private lemma perfectField_of_ringEquiv {R S : Type*} [Field R] [Field S]
    (e : R ≃+* S) [PerfectField R] : PerfectField S := by
  have hp_exp : ExpChar R (ringExpChar R) := inferInstance
  generalize ringExpChar R = p at hp_exp
  cases hp_exp with
  | zero =>
    have : CharZero S := ⟨fun _ _ h ↦ Nat.cast_injective (e.injective (by simpa using h))⟩
    exact inferInstance
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩; have : PerfectRing R p := PerfectField.toPerfectRing p
    have : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr
      (by rw [← map_natCast e, CharP.cast_eq_zero, map_zero])
    have : ExpChar S p := .prime hp
    have : PerfectRing S p := PerfectRing.ofSurjective S p fun s ↦ by
      obtain ⟨r, hr⟩ := surjective_frobenius R p (e.symm s)
      exact ⟨e r, by rw [frobenius_def, ← map_pow, ← frobenius_def, hr, e.apply_symm_apply]⟩
    exact PerfectRing.toPerfectField S p

private lemma not_isOExtremalPoly_of_immediate {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {E : IntermediateField K (K̃ K)} (hE : IsImmediateIntermediate (K := K) E)
    {α : E} (hα_bot : (α : K̃ K) ∉ (⊥ : IntermediateField K (K̃ K)))
    (hα_le : letI := absoluteValuativeRel K; valuation (K̃ K) (α : K̃ K) ≤ 1) :
    ¬ IsOExtremalPoly (minpoly K (α : K̃ K)) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E (K̃ K))
  have := valuativeExtension_of_intermediateField E
  let ιK := algebraMap K (K̃ K); let f := minpoly K (α : K̃ K)
  have hf_monic : f.Monic := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (α : K̃ K)).isIntegral
  rintro ⟨c₀, hc₀⟩
  obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp hE (α - algebraMap K E c₀.1)
    fun h0 ↦ hα_bot (mem_bot.mpr ⟨c₀.1, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩)
  let c : K := c₀.1 + d
  have hlt_sub :
      valuation (K̃ K) ((α : K̃ K) - ιK c) < valuation (K̃ K) ((α : K̃ K) - ιK c₀.1) := by
    have hd' : valuation (K̃ K) (((α - algebraMap K E c₀.1) - algebraMap K E d : E) : K̃ K) <
        valuation (K̃ K) ((α - algebraMap K E c₀.1 : E) : K̃ K) := by
      rwa [← not_le, ← (valuation E).vle_iff_le, ValuativeRel.comap_vle_iff,
        (valuation (K̃ K)).vle_iff_le, not_le] at hd
    rwa [show (((α - algebraMap K E c₀.1) - algebraMap K E d : E) : K̃ K) = (α : K̃ K) - ιK c by
      simp only [c, map_add]; change (α : K̃ K) - ιK c₀.1 - ιK d = _; ring] at hd'
  have hc_int : c ∈ 𝒪[K] := by
    have hc₀_le : valuation (K̃ K) (ιK c₀.1) ≤ 1 := by
      rw [← mapValueGroupWithZero_valuation (A := K) (B := K̃ K),
        ← map_one (mapValueGroupWithZero K (K̃ K))]
      exact (mapValueGroupWithZero_strictMono (A := K) (B := K̃ K)).monotone
        (mem_integer_iff_valuation_le_one.mp c₀.2)
    have hdiff_le : valuation (K̃ K) ((α : K̃ K) - ιK c) ≤ 1 := hlt_sub.le.trans <| by
      rw [sub_eq_add_neg]
      exact ((valuation (K̃ K)).map_add _ _).trans (max_le hα_le (by rwa [Valuation.map_neg]))
    have hc_le : valuation (K̃ K) (ιK c) ≤ 1 := by
      rw [show ιK c = (α : K̃ K) + -((α : K̃ K) - ιK c) by ring]
      exact ((valuation (K̃ K)).map_add _ _).trans (max_le hα_le (by rwa [Valuation.map_neg]))
    refine mem_integer_iff_valuation_le_one.mpr ?_
    rwa [← mapValueGroupWithZero_valuation (A := K) (B := K̃ K),
      ← map_one (mapValueGroupWithZero K (K̃ K)),
      (mapValueGroupWithZero_strictMono (A := K) (B := K̃ K)).le_iff_le] at hc_le
  let fbar := f.map ιK; have hfbar_monic : fbar.Monic := hf_monic.map _
  have hcard_pos : 0 < fbar.roots.card := Multiset.card_pos_iff_exists_mem.mpr
    ⟨(α : K̃ K), by rw [mem_roots hfbar_monic.ne_zero, IsRoot.def, ← eval₂_eq_eval_map,
      ← aeval_def]; exact minpoly.aeval K (α : K̃ K)⟩
  have hprod_eq (x : K) : valuation (K̃ K) (ιK (f.eval x)) =
      (valuation (K̃ K) (ιK x - (α : K̃ K))) ^ fbar.roots.card := by
    rw [show ιK (f.eval x) = (fbar.roots.map fun r ↦ ιK x - r).prod by
      rw [← eval_map_apply (f := ιK) (p := f) (x := x)]
      exact (IsAlgClosed.splits fbar).eval_eq_prod_roots_of_monic hfbar_monic _,
      map_multiset_prod, Multiset.map_map]
    have hconst : ∀ r ∈ fbar.roots,
        valuation (K̃ K) (ιK x - r) = valuation (K̃ K) (ιK x - (α : K̃ K)) := fun r hr ↦ by
      have : Normal K (K̃ K) := IsAlgClosure.normal K (K̃ K)
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := K) (L := K̃ K)
        (Algebra.IsAlgebraic.isAlgebraic (α : K̃ K)) (by
          rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hfbar_monic.ne_zero).mp hr)
      rw [show ιK x - r = σ (ιK x - (α : K̃ K)) by rw [map_sub, σ.commutes, hσ]]
      exact valuation_algEquiv_apply (⊤ : IntermediateField K (K̃ K))
        ((topEquiv.trans σ).trans topEquiv.symm) ⟨ιK x - (α : K̃ K), trivial⟩
    generalize fbar.roots = s at hconst ⊢
    induction s using Multiset.induction_on with | empty => simp | cons r t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ',
        Function.comp_apply, hconst r (Multiset.mem_cons_self r t),
        ih fun u hu ↦ hconst u (Multiset.mem_cons_of_mem hu)]
  have hlt_neg :
      valuation (K̃ K) (ιK c - (α : K̃ K)) < valuation (K̃ K) (ιK c₀.1 - (α : K̃ K)) := by
    rwa [← neg_sub (α : K̃ K) (ιK c), Valuation.map_neg,
      ← neg_sub (α : K̃ K) (ιK c₀.1), Valuation.map_neg]
  refine not_lt_of_ge (hc₀ ⟨c, hc_int⟩)
    ((mapValueGroupWithZero_strictMono (A := K) (B := K̃ K)).lt_iff_lt.mp ?_)
  rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, hprod_eq c, hprod_eq c₀.1]
  exact pow_lt_pow_left₀ hlt_neg zero_le hcard_pos.ne'

private lemma irreducible_of_monic_lift {K L : Type u} [Field K] [ValuativeRel K] [Field L]
    {φ : 𝒪[K] →+* L} {fO : Polynomial 𝒪[K]}
    (hfO_monic : fO.Monic) (hfbar_irr : Irreducible (fO.map φ)) :
    Irreducible (fO.map (algebraMap 𝒪[K] K)) := by
  let f := fO.map (algebraMap 𝒪[K] K); have hf_monic : f.Monic := hfO_monic.map _
  have hnot_unit : ¬ IsUnit f := fun hu ↦ by
    have h0 : fO.natDegree = 0 := by
      have := natDegree_eq_zero_of_isUnit_poly hu
      rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K)] at this
    exact hfbar_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (by
      rw [Polynomial.degree_eq_natDegree (hfO_monic.map φ).ne_zero, hfO_monic.natDegree_map φ, h0]
      rfl))
  refine ⟨hnot_unit, fun g₁ g₂ hfac ↦ ?_⟩
  have hg₁_ne : g₁ ≠ 0 := left_ne_zero_of_mul (by rw [← hfac]; exact hf_monic.ne_zero)
  have hg₂_ne : g₂ ≠ 0 := right_ne_zero_of_mul (by rw [← hfac]; exact hf_monic.ne_zero)
  obtain ⟨G₁, hG₁⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hfO_monic ⟨g₂, hfac⟩
  obtain ⟨G₂, hG₂⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hfO_monic
    ⟨g₁, mul_comm g₁ g₂ ▸ hfac⟩
  have hprod : fO = G₁ * G₂ := by
    apply Polynomial.map_injective (algebraMap 𝒪[K] K) (IsFractionRing.injective 𝒪[K] K)
    rw [Polynomial.map_mul]
    have hlc : g₁.leadingCoeff * g₂.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hfac, hf_monic.leadingCoeff]
    rw [hfac, ← hG₁, ← hG₂, mul_assoc, mul_left_comm (Polynomial.C g₁.leadingCoeff), ← mul_assoc,
      ← Polynomial.C_mul, hlc, Polynomial.C_1, mul_one]
  have hstep {G : Polynomial 𝒪[K]} {g : Polynomial K} (hg : g ≠ 0)
      (hG : G.map (algebraMap 𝒪[K] K) * Polynomial.C g.leadingCoeff = g)
      (hu : IsUnit (G.map φ)) : IsUnit g := by
    have h1 : (G.map (algebraMap 𝒪[K] K)).leadingCoeff * g.leadingCoeff = g.leadingCoeff := by
      conv_lhs => rw [← Polynomial.leadingCoeff_C g.leadingCoeff, ← Polynomial.leadingCoeff_mul, hG]
    have h2 := mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg)
      (h1.trans (one_mul _).symm)
    rw [Polynomial.leadingCoeff_map_of_injective (IsFractionRing.injective 𝒪[K] K)] at h2
    have hGm : G.Monic := IsFractionRing.injective 𝒪[K] K (h2.trans (map_one _).symm)
    have hGd : G.natDegree = g.natDegree := by
      rw [← hG, Polynomial.natDegree_mul (left_ne_zero_of_mul (hG ▸ hg))
        (Polynomial.C_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hg)), Polynomial.natDegree_C,
        add_zero, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective 𝒪[K] K)]
    have hC := Polynomial.eq_C_of_natDegree_eq_zero (by
      rw [← hGd, ← hGm.natDegree_map φ]; exact natDegree_eq_zero_of_isUnit_poly hu)
    rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
      hg (by rw [hC, h0]; simp))
  exact (hfbar_irr.isUnit_or_isUnit (by rw [hprod, Polynomial.map_mul])).elim
    (fun h ↦ Or.inl (hstep hg₁_ne hG₁ h)) fun h ↦ Or.inr (hstep hg₂_ne hG₂ h)

/-- **Kuhlmann, §13.10, Lemma 13.47** (case `P₁` non-trivial): for a separably tame field `(K, v)`
and a proper non-trivial convex subgroup `H` of `(ValueGroupWithZero K)ˣ`, the residue field of
the coarsening by `H` equipped with the induced valuation is henselian and a tame field. -/
theorem isTameField_residueValuativeRelOfCoarsening {K : Type u} [Field K] [v : ValuativeRel K]
    [IsHenselian K] (hK : IsSeparablyTameField K)
    {H : Subgroup (ValueGroupWithZero K)ˣ} (hH : IsConvexSubgroup H)
    (hH_ne_bot : H ≠ ⊥) (hH_ne_top : H ≠ ⊤) :
    letI := coarseningByConvexSubgroup H
    letI : ValuativeRel 𝓀[K] := @residueValuativeRelOfCoarsening K _ v H hH
    IsHenselian 𝓀[K] ∧ (∀ [IsHenselian 𝓀[K]], IsTameField 𝓀[K]) := by
  have hv : @IsHenselian K _ v := inferInstance
  let w := coarseningByConvexSubgroup (K := K) H
  have hvw : IsCoarsening v w := @isCoarsening_coarseningByConvexSubgroup K _ v H
  let Ow := (letI := w; 𝒪[K]); let Kw := (letI := w; 𝓀[K])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[K])
  let v2 : ValuativeRel Kw := @residueValuativeRelOfCoarsening K _ v H hH
  let := v; have := hv
  have hv_nt : Nontrivial (ValueGroupWithZero K)ˣ := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    exact hH_ne_bot (eq_bot_iff.mpr fun g _ ↦ Subgroup.mem_bot.mpr (Subsingleton.elim g 1))
  have hφ_mem (x : 𝒪[K]) : letI := w; x.1 ∈ 𝒪[K] := by
    have hv1 : v.vle x.1 1 := ((valuation K).vle_iff_le).mpr <| by
      rw [map_one]; exact mem_integer_iff_valuation_le_one.mp x.2
    let := w; exact mem_integer_iff_valuation_le_one.mpr
      (by have h := ((valuation K).vle_iff_le).mp (hvw x.1 1 hv1); rwa [map_one] at h)
  let φ : 𝒪[K] →+* Ow :=
    { toFun := fun x ↦ ⟨x.1, hφ_mem x⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ψ : 𝒪[K] →+* (letI := v2; 𝒪[Kw]) :=
    { toFun := fun x ↦ ⟨res (φ x), by
        have hv1 : v.vle x.1 1 := ((valuation K).vle_iff_le).mpr
          (by rw [map_one]; exact mem_integer_iff_valuation_le_one.mp x.2)
        have hvbar : v2.vle (res (φ x)) 1 := by
          rw [← map_one res]; exact (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH (φ x) 1
            (by rw [map_one]; exact one_ne_zero)).mpr hv1
        let := v2; exact mem_integer_iff_valuation_le_one.mpr
          (by have h := ((valuation Kw).vle_iff_le).mp hvbar; rwa [map_one] at h)⟩
      map_one' := Subtype.ext (by change res (φ 1) = 1; rw [map_one, map_one])
      map_mul' := fun x y ↦ Subtype.ext (by
        change res (φ (x * y)) = res (φ x) * res (φ y); rw [map_mul, map_mul])
      map_zero' := Subtype.ext (by change res (φ 0) = 0; rw [map_zero, map_zero])
      map_add' := fun x y ↦ Subtype.ext (by
        change res (φ (x + y)) = res (φ x) + res (φ y); rw [map_add, map_add]) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx⟩ := @IsLocalRing.residue_surjective Ow _ _ y.1
    have hvbar : v2.vle (res x) (res 1) := by
      rw [hx, map_one]; let := v2
      exact ((valuation Kw).vle_iff_le).mpr
        (by rw [map_one]; exact mem_integer_iff_valuation_le_one.mp y.2)
    have hv1 : v.vle x.1 1 := (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH x 1
      (by rw [map_one]; exact one_ne_zero)).mp hvbar
    exact ⟨⟨x.1, mem_integer_iff_valuation_le_one.mpr
      (by have h := ((valuation K).vle_iff_le).mp hv1; rwa [map_one] at h)⟩, Subtype.ext hx⟩
  have hψ_max_iff (x : 𝒪[K]) :
      (letI := v2; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw]) ↔
        x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    have hvle_iff : v2.vle 1 (res (φ x)) ↔ v.vle 1 x.1 := by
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
    exact not_congr hvle_iff
  obtain ⟨hv2_hens, ⟨eRes⟩⟩ :=
    @isHenselian_and_residueEquiv_of_surj K Kw _ _ v v2 hv ψ hψ_surj hψ_max_iff
  refine ⟨hv2_hens, fun _ ↦ ?_⟩
  have htfae := ((isSeparablyTameField_tfae (K := K)).out 1 3).mp hK
  have hv2_perf : PerfectField (letI := v2; 𝓀[Kw]) :=
    @perfectField_of_ringEquiv 𝓀[K] (letI := v2; 𝓀[Kw]) _ _ eRes htfae.2.2
  have hv2_div : ∀ γ : (letI := v2; (ValueGroupWithZero Kw)ˣ),
      ∃ δ : (letI := v2; (ValueGroupWithZero Kw)ˣ), δ ^ ringExpChar (letI := v2; 𝓀[Kw]) = γ := by
    rw [ringExpChar_eq_of_ringEquiv eRes]
    have hExp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
    generalize hpdef : ringExpChar 𝓀[K] = p at hExp
    cases hExp with
    | zero => exact fun γ ↦ ⟨γ, by rw [pow_one]⟩
    | prime hp =>
      intro γ; obtain ⟨xb, hxb⟩ := @valuation_surjective Kw _ v2 γ.1
      have hxb0 : xb ≠ 0 := fun h0 ↦ γ.ne_zero (by rw [← hxb, h0, map_zero])
      obtain ⟨x, rfl⟩ := @IsLocalRing.residue_surjective Ow _ _ xb
      have hx1 : letI := w; valuation K x.1 = 1 := @val_eq_one_of_res_ne_zero K _ w x hxb0
      have hx0 : x.1 ≠ 0 := fun h0 ↦ one_ne_zero (by let := w; rw [← hx1, h0, map_zero])
      obtain ⟨δv, hδv⟩ := htfae.2.1
        (Units.mk0 (valuation K x.1) ((Valuation.ne_zero_iff _).mpr hx0))
      rw [hpdef] at hδv
      obtain ⟨y, hy⟩ := valuation_surjective (K := K) δv.1
      have hv_eq : valuation K (y ^ p) = valuation K x.1 := by
        rw [map_pow, hy, ← Units.val_pow_eq_pow_val, hδv, Units.val_mk0]
      have hwy1 : letI := w; valuation K y = 1 := by
        have h1 := hvw _ _ (((valuation K).vle_iff_le).mpr hv_eq.le)
        have h2 := hvw _ _ (((valuation K).vle_iff_le).mpr hv_eq.ge)
        let := w
        have hpow1 : valuation K y ^ p = 1 := by
          rw [← map_pow, ← hx1]
          exact le_antisymm (((valuation K).vle_iff_le).mp h1) (((valuation K).vle_iff_le).mp h2)
        rcases lt_trichotomy (valuation K y) 1 with hlt | heq | hgt
        · exact (by simpa [hpow1] using pow_lt_pow_left₀ hlt zero_le hp.ne_zero : False).elim
        · exact heq
        · exact (by simpa [hpow1] using pow_lt_pow_left₀ hgt zero_le_one hp.ne_zero : False).elim
      let yO : Ow := ⟨y, by let := w; exact mem_integer_iff_valuation_le_one.mpr hwy1.le⟩
      have hresy0 : res yO ≠ 0 := fun h0 ↦ not_lt_of_ge hwy1.ge <| by
        let := w; exact (mem_maximalIdeal_iff_valuation_lt_one yO).mp
          ((IsLocalRing.residue_eq_zero_iff yO).mp h0)
      have hv2_eq : letI := v2; valuation Kw (res (yO ^ p)) = valuation Kw (res x) := by
        have hyO_pow : (yO ^ p : Ow).1 = y ^ p := by simp [yO]
        have h1 := (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH (yO ^ p) x hxb0).mpr
          (by rw [hyO_pow]; exact ((valuation K).vle_iff_le).mpr hv_eq.le)
        have h2 := (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH x (yO ^ p)
          (by rw [map_pow]; exact pow_ne_zero p hresy0)).mpr
          (by rw [hyO_pow]; exact ((valuation K).vle_iff_le).mpr hv_eq.ge)
        let := v2; exact le_antisymm (((valuation Kw).vle_iff_le).mp h1)
          (((valuation Kw).vle_iff_le).mp h2)
      let := v2
      refine ⟨Units.mk0 (valuation Kw (res yO)) ((Valuation.ne_zero_iff _).mpr hresy0),
        Units.ext ?_⟩
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, ← map_pow, hv2_eq, hxb]
  have hv2_max : @IsAlgebraicallyMaximal Kw _ v2 hv2_hens := by
    let := v2; have := hv2_hens
    intro E hE_imm; by_contra hE_ne
    let := absoluteValuativeRel Kw; have := absoluteValuativeExtension Kw
    let := ValuativeRel.comap (algebraMap E (K̃ Kw))
    have := valuativeExtension_of_intermediateField E
    obtain ⟨α₀, hα₀⟩ : ∃ a : E, (a : K̃ Kw) ∉ (⊥ : IntermediateField Kw (K̃ Kw)) := by
      by_contra h; apply hE_ne; refine le_antisymm (fun x hx ↦ ?_) bot_le
      by_contra hx'; exact h ⟨⟨x, hx⟩, hx'⟩
    obtain ⟨α, hα_bot, hα_le⟩ : ∃ a : E, (a : K̃ Kw) ∉ (⊥ : IntermediateField Kw (K̃ Kw)) ∧
        valuation (K̃ Kw) (a : K̃ Kw) ≤ 1 := by
      rcases le_or_gt (valuation (K̃ Kw) (α₀ : K̃ Kw)) 1 with hle | hgt
      · exact ⟨α₀, hα₀, hle⟩
      · refine ⟨α₀⁻¹, fun hmem ↦ hα₀ (by simpa using inv_mem hmem), ?_⟩
        change valuation (K̃ Kw) (α₀ : K̃ Kw)⁻¹ ≤ 1; rw [map_inv₀]
        have hpos : 0 < valuation (K̃ Kw) (α₀ : K̃ Kw) := zero_lt_one.trans hgt
        have hlt := inv_lt_one_of_one_lt (g := Units.mk0 _ hpos.ne') hgt
        rw [Units.val_inv_eq_inv_val, Units.val_mk0] at hlt; exact hlt.le
    let fbar : Polynomial Kw := minpoly Kw (α : K̃ Kw)
    have hfbar_monic : fbar.Monic :=
      minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (α : K̃ Kw)).isIntegral
    have hfbar_irr : Irreducible fbar :=
      minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (α : K̃ Kw)).isIntegral
    have hfbar_deg2 : 2 ≤ fbar.natDegree := by
      by_contra hlt; have hpos : 0 < fbar.natDegree :=
        minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (α : K̃ Kw)).isIntegral
      have hd1 : fbar.natDegree = 1 := by omega
      have hX : fbar = Polynomial.X - Polynomial.C (-fbar.coeff 0) := by
        ext n; rcases n with _ | _ | n
        · simp
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, sub_zero,
            ↓reduceIte, Nat.one_ne_zero]
          have := hfbar_monic.leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at this
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : fbar.natDegree < n + 2)]
          simp [Polynomial.coeff_X, show n + 2 ≠ 1 by omega]
      have h0 := minpoly.aeval Kw (α : K̃ Kw)
      rw [show minpoly Kw (α : K̃ Kw) = fbar from rfl, hX, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C] at h0
      exact hα_bot (mem_bot.mpr ⟨-fbar.coeff 0, (sub_eq_zero.mp h0).symm⟩)
    have hfbar_ne (xb : Kw) : fbar.eval xb ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      rcases hfbar_irr.isUnit_or_isUnit hq with hu | hu
      · have := natDegree_eq_zero_of_isUnit_poly hu; rw [Polynomial.natDegree_X_sub_C] at this
        omega
      · have hq0 := natDegree_eq_zero_of_isUnit_poly hu
        have hdeg := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero xb)
          (right_ne_zero_of_mul (hq ▸ hfbar_monic.ne_zero)),
          Polynomial.natDegree_X_sub_C, hq0] at hdeg; omega
    obtain ⟨pO, hpO_monic, hpO_root⟩ := isIntegral_of_valuation_le_one (K := Kw) hα_le
    obtain ⟨fbarO, hfbarO⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd Kw hpO_monic
      (minpoly.dvd Kw (α : K̃ Kw) (by rw [Polynomial.aeval_map_algebraMap]; exact hpO_root))
    change fbarO.map (algebraMap 𝒪[Kw] Kw) * Polynomial.C fbar.leadingCoeff = fbar at hfbarO
    rw [hfbar_monic.leadingCoeff, map_one, mul_one] at hfbarO
    have hfbarO_monic : fbarO.Monic := by
      have h1 := hfbar_monic.leadingCoeff
      rw [← hfbarO, Polynomial.leadingCoeff_map_of_injective
        (IsFractionRing.injective 𝒪[Kw] Kw)] at h1
      exact IsFractionRing.injective 𝒪[Kw] Kw (h1.trans (map_one _).symm)
    let SepLift : Prop := ∃ (fO : Polynomial (letI := v; 𝒪[K])) (f_c : Polynomial K),
      fO.map ψ = fbarO ∧ f_c.Separable ∧
      ∀ x : (letI := v; 𝒪[K]), @valuation K _ v (f_c.eval x.1) = @valuation K _ v (fO.eval x).1
    have hex_sep : SepLift := by
      let ι2 : 𝒪[Kw] →+* Kw := algebraMap 𝒪[Kw] Kw
      have hf_sep_of_lift (hcase : fbar.Separable ∨ CharZero K) : SepLift := by
        obtain ⟨fO, hfO_map, -, hfO_monic⟩ := Polynomial.lifts_and_degree_eq_and_monic
          (Polynomial.map_surjective ψ hψ_surj fbarO) hfbarO_monic
        let f := fO.map (@algebraMap (letI := v; 𝒪[K]) K _ _ _)
        have hf_monic : f.Monic := hfO_monic.map _
        have hmap_bar : fO.map (ι2.comp ψ) = fbar := by rw [← Polynomial.map_map, hfO_map, hfbarO]
        have hf_irr : Irreducible f := @irreducible_of_monic_lift K Kw _ v _ (ι2.comp ψ) fO
          hfO_monic (hmap_bar.symm ▸ hfbar_irr)
        have hdeg_f : f.natDegree = fbar.natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective (letI := v; IsFractionRing.injective _ _),
            ← hfO_monic.natDegree_map (ι2.comp ψ), hmap_bar]
        have hf'_ne : f.derivative ≠ 0 := fun h0 ↦ by
          rcases hcase with hsep | _
          · have h0O : fO.derivative = 0 := Polynomial.map_injective _
              (letI := v; IsFractionRing.injective 𝒪[K] K)
              (by rw [← Polynomial.derivative_map, h0, Polynomial.map_zero])
            have h0b : fbar.derivative = 0 := by
              rw [← hmap_bar, Polynomial.derivative_map, h0O, Polynomial.map_zero]
            obtain ⟨u, q, huq⟩ := hsep; rw [h0b, mul_zero, add_zero] at huq
            exact hfbar_irr.not_isUnit ⟨⟨fbar, u, mul_comm u fbar ▸ huq, huq⟩, rfl⟩
          · have hc := congrArg (fun q : Polynomial K ↦ q.coeff (f.natDegree - 1)) h0
            rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
              show f.natDegree - 1 + 1 = f.natDegree by omega, ← Polynomial.leadingCoeff,
              hf_monic.leadingCoeff, one_mul] at hc
            have hc' : ((f.natDegree - 1 + 1 : ℕ) : K) = 0 := by simpa using hc
            rw [Nat.sub_add_cancel (by omega : 1 ≤ f.natDegree)] at hc'
            exact Nat.cast_ne_zero.mpr (by omega : f.natDegree ≠ 0) hc'
        have hf_sep : f.Separable := hf_irr.coprime_iff_not_dvd.mpr fun hdvd ↦
          not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hf'_ne)
            (Polynomial.natDegree_derivative_lt (by omega))
        exact ⟨fO, f, hfO_map, hf_sep, fun x ↦ by
          rw [show f.eval x.1 = (fO.eval x).1 from
            Polynomial.eval_map_apply (f := @algebraMap (letI := v; 𝒪[K]) K _ _ _)
              (p := fO) (x := x)]⟩
      by_cases hsep : fbar.Separable
      · exact hf_sep_of_lift (Or.inl hsep)
      · have hExpK : ExpChar K (ringExpChar K) := inferInstance
        generalize ringExpChar K = p at hExpK
        cases hExpK with
        | zero => exact hf_sep_of_lift (Or.inr inferInstance)
        | prime hp =>
          have : CharP Kw p := (CharP.charP_iff_prime_eq_zero hp).mpr <| by
            let := w; rw [← map_natCast (IsLocalRing.residue 𝒪[K]),
              show (p : 𝒪[K]) = 0 from Subtype.ext (by simp), map_zero]
          have hfbar'_zero : fbar.derivative = 0 := by
            by_contra hne; exact hsep (hfbar_irr.coprime_iff_not_dvd.mpr fun hdvd ↦
              not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd hne)
                (Polynomial.natDegree_derivative_lt (by omega)))
          have hfbarO_coeff0 (i : ℕ) (hndvd : ¬ p ∣ i) : fbarO.coeff i = 0 := by
            have hi0 : i ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
            have hc := congrArg (fun q : Polynomial Kw ↦ q.coeff (i - 1)) hfbar'_zero
            rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
            have hc' : (algebraMap 𝒪[Kw] Kw) (fbarO.coeff i) * (i : Kw) = 0 := by
              rw [← show i - 1 + 1 = i by omega]
              simpa [← hfbarO, Polynomial.coeff_map] using hc
            exact IsFractionRing.injective 𝒪[Kw] Kw ((mul_eq_zero.mp hc').resolve_right
              ((CharP.cast_eq_zero_iff Kw p i).not.mpr hndvd) |>.trans (map_zero _).symm)
          let liftC (i : ℕ) : (letI := v; 𝒪[K]) :=
            if p ∣ i then Classical.choose (hψ_surj (fbarO.coeff i)) else 0
          let fO : Polynomial (letI := v; 𝒪[K]) :=
            ∑ i ∈ Finset.range (fbarO.natDegree + 1), Polynomial.monomial i (liftC i)
          have hfO_coeff (i : ℕ) : fO.coeff i = if i ≤ fbarO.natDegree then liftC i else 0 := by
            have hsum (s : Finset ℕ) : (∑ j ∈ s, Polynomial.monomial j (liftC j)).coeff i =
                ∑ j ∈ s, (Polynomial.monomial j (liftC j)).coeff i := by
              induction s using Finset.cons_induction with | empty => simp | cons _ _ _ ih =>
                rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
            simp [fO, hsum, Polynomial.coeff_monomial]
          have hfO_map : fO.map ψ = fbarO := by
            ext i; rw [Polynomial.coeff_map, hfO_coeff]; split_ifs with hle
            · simp only [liftC]; split_ifs with hdvd
              · rw [Classical.choose_spec (hψ_surj (fbarO.coeff i))]
              · rw [map_zero, hfbarO_coeff0 i hdvd]
            · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hle)]
          have hfO_deriv : fO.derivative = 0 := by
            ext i; rw [Polynomial.coeff_derivative, Polynomial.coeff_zero, hfO_coeff]
            by_cases hdvd : p ∣ i + 1
            · have h0 : ((i + 1 : ℕ) : (letI := v; 𝒪[K])) = 0 :=
                Subtype.ext (by simpa using (CharP.cast_eq_zero_iff K p (i + 1)).mpr hdvd)
              simp only [Nat.cast_add_one] at h0; simp [h0]
            · simp [liftC, hdvd]
          obtain ⟨g, hg⟩ : ∃ g : (ValueGroupWithZero K)ˣ, g ∉ H := by
            by_contra h; push Not at h; exact hH_ne_top (eq_top_iff.mpr fun g _ ↦ h g)
          obtain ⟨g₀, hg₀_lt, hg₀_mem⟩ : ∃ g₀ : (ValueGroupWithZero K)ˣ,
              (g₀ : ValueGroupWithZero K) < 1 ∧ g₀ ∉ H :=
            (lt_or_gt_of_ne (show g.1 ≠ 1 from fun h1 ↦
              hg (Units.ext (h1.trans Units.val_one.symm) ▸ H.one_mem))).elim
              (fun h ↦ ⟨g, h, hg⟩) fun h ↦
                ⟨g⁻¹, inv_lt_one_of_one_lt h, fun hm ↦ hg (H.inv_mem_iff.mp hm)⟩
          obtain ⟨c, hc_val⟩ := @valuation_surjective K _ v g₀.1
          have hc0 : c ≠ 0 := fun h0 ↦ g₀.ne_zero (by rw [← hc_val, h0, map_zero])
          have hcw_lt : letI := w; valuation K c < 1 := by
            have hnw : ¬ w.vle 1 c := by
              rintro (h1 | ⟨_, h, hh, hle⟩); · exact one_ne_zero h1
              rw [map_one, hc_val] at hle
              have hle' : (1 : (ValueGroupWithZero K)ˣ) ≤ g₀ * h := hle
              have hinv_le : g₀⁻¹ ≤ h := by
                simpa [← mul_assoc] using mul_le_mul' (le_refl g₀⁻¹) hle'
              have h1_le : (1 : (ValueGroupWithZero K)ˣ) ≤ g₀⁻¹ :=
                Left.one_le_inv_iff.mpr hg₀_lt.le
              exact hg₀_mem (H.inv_mem_iff.mp (hH h hh g₀⁻¹ h1_le hinv_le))
            let := w
            exact lt_of_not_ge fun hle ↦
              hnw (((valuation K).vle_iff_le).mpr (by rw [map_one]; exact hle))
          let f : Polynomial K := fO.map (@algebraMap (letI := v; 𝒪[K]) K _ _ _)
          let f_c : Polynomial K := f + Polynomial.C c * Polynomial.X
          have hf_c_sep : f_c.Separable := ⟨0, Polynomial.C c⁻¹, by
            have hfd : f.derivative = 0 := (Polynomial.derivative_map fO _).trans
              (by rw [hfO_deriv, Polynomial.map_zero])
            rw [zero_mul, zero_add, show f_c.derivative = Polynomial.C c by simp [f_c, hfd],
              ← Polynomial.C_mul, inv_mul_cancel₀ hc0, map_one]⟩
          refine ⟨fO, f_c, hfO_map, hf_c_sep, fun x ↦ ?_⟩
          have hfeval_eq : f.eval x.1 = (fO.eval x).1 :=
            Polynomial.eval_map_apply (f := @algebraMap (letI := v; 𝒪[K]) K _ _ _)
              (p := fO) (x := x)
          have hres_ne : res (φ (fO.eval x)) ≠ 0 := by
            change ι2 (ψ (fO.eval x)) ≠ 0
            rw [← Polynomial.eval_map_apply, hfO_map, ← Polynomial.eval_map_apply, hfbarO]
            exact hfbar_ne (ψ x).1
          have hw_f1 : letI := w; valuation K (fO.eval x).1 = 1 :=
            @val_eq_one_of_res_ne_zero K _ w (φ (fO.eval x)) hres_ne
          have hw_cx : letI := w; valuation K (c * x.1) < valuation K (fO.eval x).1 := by
            let := w; rw [hw_f1, map_mul]
            exact (mul_le_of_le_one_right zero_le
              (mem_integer_iff_valuation_le_one.mp (hφ_mem x))).trans_lt hcw_lt
          have hv_lt : valuation K (c * x.1) < valuation K (fO.eval x).1 :=
            valuation_lt_of_coarsening_lt hvw hw_cx
          simp only [f_c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, hfeval_eq]
          refine le_antisymm (((valuation K).map_add _ _).trans
            (max_le le_rfl hv_lt.le)) (le_of_not_gt fun hlt ↦ (max_lt hlt hv_lt).not_ge ?_)
          have h := (valuation K).map_add ((fO.eval x).1 + c * x.1) (-(c * x.1))
          rwa [add_neg_cancel_right, Valuation.map_neg] at h
    obtain ⟨fO, f_c, hfO_map, hf_c_sep, hval_eq⟩ := hex_sep
    obtain ⟨a, ha⟩ := (@isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly
      K _ v hv).mp hK.isSeparableAlgebraicallyMaximal f_c hf_c_sep
    refine not_isOExtremalPoly_of_immediate hE_imm hα_bot hα_le ⟨ψ a, fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := hψ_surj y
    have hv_le : v.vle (fO.eval a).1 (fO.eval b).1 := by
      let := v; exact ((valuation K).vle_iff_le).mpr (by rw [← hval_eq a, ← hval_eq b]; exact ha b)
    have hres_eq (z : (letI := v; 𝒪[K])) : res (φ (fO.eval z)) = fbar.eval (ψ z).1 := by
      change (algebraMap 𝒪[Kw] Kw) (ψ (fO.eval z)) = _
      rw [← Polynomial.eval_map_apply, hfO_map, ← Polynomial.eval_map_apply, hfbarO]; rfl
    have hv2_le : v2.vle (fbar.eval (ψ a).1) (fbar.eval (ψ b).1) := by
      rw [← hres_eq a, ← hres_eq b]
      exact (@residueValuativeRelOfCoarsening_vle_iff K _ v H hH (φ (fO.eval a)) (φ (fO.eval b))
        (by rw [hres_eq b]; exact hfbar_ne (ψ b).1)).mpr hv_le
    exact ((valuation Kw).vle_iff_le).mp hv2_le
  exact (@isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField
    Kw _ v2 hv2_hens hv2_max hv2_div hv2_perf).isTame _

end ValuativeRel
