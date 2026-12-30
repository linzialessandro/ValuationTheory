/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FiniteRankConvex

/-!
# Henselianity of composed valuations via coarsenings

Supporting infrastructure for the `K`-extremal half of Kuhlmann, *Valuation Theory*, §14.11,
Proposition 14.41:
- induced `ValuativeRel` on the residue field of a coarsening `coarseningByConvexSubgroup H`;
- henselianity of a valuation from henselianity of a coarsening and of its induced residue
  valuation (Warner, Theorem 32.15, composition direction);
- existence of a consecutive pair of convex subgroups `H₀ < H₁` giving a non-henselian
  archimedean residue valuation for any non-henselian finite-rank valued field.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

private lemma ch_val_eq_one_of_residue_ne_zero {L : Type u} [Field L] [ValuativeRel L]
    {y : 𝒪[L]} (hy : IsLocalRing.residue 𝒪[L] y ≠ 0) : valuation L y.1 = 1 :=
  le_antisymm (mem_integer_iff_valuation_le_one.mp y.2) (le_of_not_gt fun hlt ↦
    hy ((IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_iff_valuation_lt_one y).mpr hlt)))

private lemma ch_valuation_eq_of_residue_eq {L : Type u} [Field L]
    {v w : ValuativeRel L} (h : IsCoarsening v w) {x x' : letI := w; 𝒪[L]}
    (hres : letI := w; IsLocalRing.residue 𝒪[L] x = IsLocalRing.residue 𝒪[L] x')
    (hne : letI := w; IsLocalRing.residue 𝒪[L] x ≠ 0) :
    letI := v; valuation L x.1 = valuation L x'.1 := by
  have hw_lt : letI := w; valuation L (x.1 - x'.1) < valuation L x.1 := by
    let := w
    have hsub : valuation L (x.1 - x'.1) < 1 :=
      (mem_maximalIdeal_iff_valuation_lt_one (x - x')).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hres, sub_self]))
    rwa [ch_val_eq_one_of_residue_ne_zero hne]
  have hv_lt : letI := v; valuation L (x.1 - x'.1) < valuation L x.1 :=
    valuation_lt_of_coarsening_lt h hw_lt
  let := v
  simpa using (Valuation.map_sub_eq_of_lt_left (valuation L) hv_lt).symm

private lemma ch_vle_of_residue_zero {L : Type u} [Field L]
    {v w : ValuativeRel L} (h : IsCoarsening v w) {x y : letI := w; 𝒪[L]}
    (hx0 : letI := w; IsLocalRing.residue 𝒪[L] x = 0)
    (hy0 : letI := w; IsLocalRing.residue 𝒪[L] y ≠ 0) : v.vle x.1 y.1 := by
  have hlt : letI := v; valuation L x.1 < valuation L y.1 :=
    valuation_lt_of_coarsening_lt h (by
      let := w
      have hxlt := (mem_maximalIdeal_iff_valuation_lt_one x).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp hx0)
      rwa [ch_val_eq_one_of_residue_ne_zero hy0])
  let := v; exact ((valuation L).vle_iff_le).mpr hlt.le

private lemma ch_vle_of_residue_eq {L : Type u} [Field L]
    {v w : ValuativeRel L} (h : IsCoarsening v w) {x x' y y' : letI := w; 𝒪[L]}
    (hx : letI := w; IsLocalRing.residue 𝒪[L] x = IsLocalRing.residue 𝒪[L] x')
    (hy : letI := w; IsLocalRing.residue 𝒪[L] y = IsLocalRing.residue 𝒪[L] y')
    (hy0 : letI := w; IsLocalRing.residue 𝒪[L] y ≠ 0) :
    v.vle x.1 y.1 ↔ v.vle x'.1 y'.1 := by
  by_cases hx0 : (letI := w; IsLocalRing.residue 𝒪[L] x = 0)
  · exact ⟨fun _ ↦ ch_vle_of_residue_zero h (hx.symm.trans hx0) (hy.symm ▸ hy0),
      fun _ ↦ ch_vle_of_residue_zero h hx0 hy0⟩
  · have hx_eq := ch_valuation_eq_of_residue_eq h hx hx0
    have hy_eq := ch_valuation_eq_of_residue_eq h hy hy0
    let := v; rw [(valuation L).vle_iff_le, (valuation L).vle_iff_le, hx_eq, hy_eq]

/-- The valuative relation induced by `v` on the residue field of the coarsening
`coarseningByConvexSubgroup H`. (Kuhlmann, Proposition 14.41) -/
@[instance_reducible]
noncomputable def residueValuativeRelOfCoarsening
    {L : Type u} [Field L] [v : ValuativeRel L]
    {H : Subgroup (ValueGroupWithZero L)ˣ} (hH : IsConvexSubgroup H) :
    letI := coarseningByConvexSubgroup H
    ValuativeRel 𝓀[L] :=
  letI := coarseningByConvexSubgroup H
  have hw := @isCoarsening_coarseningByConvexSubgroup L _ v H
  { vle := fun xb yb ↦ xb = 0 ∨ (yb ≠ 0 ∧ ∃ x y : 𝒪[L],
      IsLocalRing.residue 𝒪[L] x = xb ∧ IsLocalRing.residue 𝒪[L] y = yb ∧ v.vle x.1 y.1)
    vle_total := fun xb yb ↦ by
      let _ := hH
      by_cases hx : xb = 0; · exact Or.inl (Or.inl hx)
      by_cases hy : yb = 0; · exact Or.inr (Or.inl hy)
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective xb
      obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective yb
      exact (v.vle_total x.1 y.1).elim (fun h ↦ Or.inl (Or.inr ⟨hy, x, y, rfl, rfl, h⟩))
        (fun h ↦ Or.inr (Or.inr ⟨hx, y, x, rfl, rfl, h⟩))
    vle_trans := by
      rintro zb yb xb (rfl | ⟨hy0, x, y, hx, hy, hxy⟩) (rfl | ⟨hz0, y', z, hy', hz, hyz⟩)
      exacts [Or.inl rfl, Or.inl rfl, (hy0 rfl).elim, Or.inr ⟨hz0, x, z, hx, hz,
        v.vle_trans hxy ((ch_vle_of_residue_eq hw (hy.trans hy'.symm) rfl
          (hz.symm ▸ hz0)).mpr hyz)⟩]
    vle_add := by
      rintro xb yb zb (rfl | ⟨hz0, x, z, hx, hz, hxz⟩) (rfl | ⟨hz0', y, z', hy, hz', hyz⟩)
      exacts [Or.inl (add_zero 0),
        by rw [zero_add]; exact Or.inr ⟨hz0', y, z', hy, hz', hyz⟩,
        by rw [add_zero]; exact Or.inr ⟨hz0, x, z, hx, hz, hxz⟩,
        Or.inr ⟨hz0, x + y, z, by rw [map_add, hx, hy], hz, v.vle_add hxz
          ((ch_vle_of_residue_eq hw rfl (hz.trans hz'.symm) (hz.symm ▸ hz0)).mpr hyz)⟩]
    mul_vle_mul_left := fun h zb ↦ by
      rcases eq_or_ne zb 0 with rfl | hz0; · exact Or.inl (mul_zero _)
      rcases h with rfl | ⟨hy0, x, y, hx, hy, hxy⟩; · exact Or.inl (zero_mul _)
      obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective zb
      exact Or.inr ⟨mul_ne_zero hy0 hz0, x * z, y * z, by rw [map_mul, hx], by rw [map_mul, hy],
        v.mul_vle_mul_left hxy z.1⟩
    vle_mul_cancel := fun {xb yb zb} hz h ↦ by
      have hz0 : zb ≠ 0 := fun h0 ↦ hz (Or.inl h0)
      rcases h with hxz0 | ⟨hyz0, xz, yz, hxz, hyz, hle⟩
      · exact Or.inl ((mul_eq_zero.mp hxz0).resolve_right hz0)
      · have hy0 := left_ne_zero_of_mul hyz0
        obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective xb
        obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective yb
        obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective zb
        have hmul : v.vle (x.1 * z.1) (y.1 * z.1) :=
          (ch_vle_of_residue_eq hw (by rw [map_mul, ← hxz]) (by rw [map_mul, ← hyz])
            (by rw [map_mul]; exact hyz0)).mpr hle
        have hnz : ¬ v.vle z.1 0 := fun h0 ↦
          hz0 (by rw [show z = 0 from Subtype.ext ((@vle_zero_iff L _ v z.1).mp h0), map_zero])
        exact Or.inr ⟨hy0, x, y, rfl, rfl, v.vle_mul_cancel hnz hmul⟩
    not_vle_one_zero := by rintro (h1 | ⟨h0, -⟩); exacts [one_ne_zero h1, h0 rfl]
    vle_mul_comm := fun {xb yb} ↦ by
      rw [mul_comm]
      by_cases h : yb * xb = 0; · exact Or.inl h
      obtain ⟨z, hz⟩ := IsLocalRing.residue_surjective (yb * xb)
      exact Or.inr ⟨h, z, z, hz, hz, v.vle_refl _⟩ }

/-- Characterization of `residueValuativeRelOfCoarsening` on lifts in the coarsened valuation
ring. (Kuhlmann, Proposition 14.41) -/
lemma residueValuativeRelOfCoarsening_vle_iff
    {L : Type u} [Field L] [v : ValuativeRel L]
    {H : Subgroup (ValueGroupWithZero L)ˣ} (hH : IsConvexSubgroup H)
    (x y : letI := coarseningByConvexSubgroup H; 𝒪[L])
    (hy : letI := coarseningByConvexSubgroup H; IsLocalRing.residue 𝒪[L] y ≠ 0) :
    letI := coarseningByConvexSubgroup H
    (@residueValuativeRelOfCoarsening L _ v H hH).vle
      (IsLocalRing.residue 𝒪[L] x) (IsLocalRing.residue 𝒪[L] y) ↔
      v.vle x.1 y.1 := by
  let _ := hH
  have hw := @isCoarsening_coarseningByConvexSubgroup L _ v H
  let := coarseningByConvexSubgroup (K := L) H
  refine ⟨?_, fun h ↦ Or.inr ⟨hy, x, y, rfl, rfl, h⟩⟩
  rintro (hx0 | ⟨_, x', y', hx', hy', hle⟩)
  · exact ch_vle_of_residue_zero hw hx0 hy
  · exact (ch_vle_of_residue_eq hw hx' hy' (hy'.symm ▸ hy)).mp hle

/-- **Warner, Theorem 32.15** (composition direction): if a coarsening
`coarseningByConvexSubgroup H` and its induced residue valuation are both henselian, then the
original valuation is henselian. -/
theorem isHenselian_of_coarsening_and_residue
    {L : Type u} [Field L] [v : ValuativeRel L]
    {H : Subgroup (ValueGroupWithZero L)ˣ} (hH : IsConvexSubgroup H)
    (hw : @IsHenselian L _ (coarseningByConvexSubgroup H))
    (hr : letI := coarseningByConvexSubgroup H
          @IsHenselian 𝓀[L] _ (@residueValuativeRelOfCoarsening L _ v H hH)) :
    IsHenselian L := by
  let Ov := 𝒪[L]
  let Mv := IsLocalRing.maximalIdeal 𝒪[L]
  let w := coarseningByConvexSubgroup (K := L) H
  have hvw := @isCoarsening_coarseningByConvexSubgroup L _ v H
  let Ow := (letI := w; 𝒪[L]); let Kw := (letI := w; 𝓀[L])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[L])
  let vb : ValuativeRel Kw := @residueValuativeRelOfCoarsening L _ v H hH
  let := v
  let φ : Ov →+* Ow :=
    { toFun := fun x ↦ ⟨x.1, by
        have hv1 : v.vle x.1 1 := by
          let := v
          exact ((valuation L).vle_iff_le).mpr
            (by rw [map_one]; exact mem_integer_iff_valuation_le_one.mp x.2)
        let := w; exact mem_integer_iff_valuation_le_one.mpr
          (by simpa using ((valuation L).vle_iff_le).mp (hvw x.1 1 hv1))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ψ : Ov →+* (letI := vb; 𝒪[Kw]) :=
    { toFun := fun x ↦ ⟨res (φ x), by
        have hv1 : v.vle x.1 1 := by
          let := v
          exact ((valuation L).vle_iff_le).mpr
            (by rw [map_one]; exact mem_integer_iff_valuation_le_one.mp x.2)
        have hvbar : vb.vle (res (φ x)) 1 := by
          rw [← map_one res]
          exact (@residueValuativeRelOfCoarsening_vle_iff L _ v H hH (φ x) 1
            (by rw [map_one]; exact one_ne_zero)).mpr hv1
        let := vb; exact mem_integer_iff_valuation_le_one.mpr
          (by simpa using ((valuation Kw).vle_iff_le).mp hvbar)⟩
      map_one' := Subtype.ext (by change res (φ 1) = 1; rw [map_one, map_one])
      map_mul' := fun x y ↦ Subtype.ext (by
        change res (φ (x * y)) = res (φ x) * res (φ y); rw [map_mul, map_mul])
      map_zero' := Subtype.ext (by change res (φ 0) = 0; rw [map_zero, map_zero])
      map_add' := fun x y ↦ Subtype.ext (by
        change res (φ (x + y)) = res (φ x) + res (φ y); rw [map_add, map_add]) }
  let ι : (letI := vb; 𝒪[Kw]) →+* Kw :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hψ_max : ∀ x ∈ Mv,
      letI := vb; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw] := fun x hx ↦ by
    have hxlt : (@valuation L _ v) x.1 < 1 := by
      let := v; exact (mem_maximalIdeal_iff_valuation_lt_one x).mp hx
    let := vb
    refine (mem_maximalIdeal_iff_valuation_lt_one (ψ x)).mpr (lt_of_not_ge fun hle ↦ ?_)
    have hv1 : vb.vle 1 (res (φ x)) :=
      ((valuation Kw).vle_iff_le).mpr (by rw [map_one]; exact hle)
    by_cases h0 : res (φ x) = 0
    · exact vb.not_vle_one_zero (h0 ▸ hv1)
    · have hvle : v.vle 1 x.1 :=
        (@residueValuativeRelOfCoarsening_vle_iff L _ v H hH 1 (φ x) h0).mp (by rwa [map_one])
      exact not_le_of_gt hxlt (by
        let := v; have h := ((valuation L).vle_iff_le).mp hvle; rwa [map_one] at h)
  refine ⟨{ is_henselian := fun f hf a₀ ha₀ hu ↦ ?_ }⟩
  have ha₀_bar : letI := vb; (f.map ψ).eval (ψ a₀) ∈ IsLocalRing.maximalIdeal 𝒪[Kw] := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact hψ_max _ ha₀
  have hu_bar : IsUnit ((f.map ψ).derivative.eval (ψ a₀)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact hu.map ψ
  obtain ⟨ab, hab_root, hab_sub⟩ := (@IsHenselian.henselianLocalRing Kw _ vb hr).is_henselian
    (f.map ψ) (hf.map ψ) (ψ a₀) ha₀_bar hu_bar
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Ow, res a₁ = ab.1 := (letI := w; IsLocalRing.residue_surjective ab.1)
  have hcomm : ∀ g : Polynomial Ov, res ((g.map φ).eval a₁) = ((g.map ψ).eval ab).1 := fun g ↦ by
    have hcomp : res.comp φ = ι.comp ψ := by ext x; rfl
    change res ((g.map φ).eval a₁) = ι ((g.map ψ).eval ab)
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map, hcomp,
      ← Polynomial.map_map, Polynomial.eval_map, ha₁]
    exact Polynomial.eval₂_at_apply ι ab
  have ha₁_eval : letI := w; (f.map φ).eval a₁ ∈ IsLocalRing.maximalIdeal 𝒪[L] := by
    let := w; refine (IsLocalRing.residue_eq_zero_iff _).mp ?_
    change res ((f.map φ).eval a₁) = 0; rw [hcomm f, hab_root]; rfl
  have hab_deriv_unit : IsUnit ((f.map ψ).derivative.eval ab) := by
    let := vb; refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    let q := IsLocalRing.residue 𝒪[Kw]
    have hq_eq : q ab = q (ψ a₀) := sub_eq_zero.mp <| by
      rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hab_sub
    have hq_eval : q ((f.map ψ).derivative.eval ab) = q ((f.map ψ).derivative.eval (ψ a₀)) := by
      rw [← Polynomial.eval₂_at_apply, hq_eq, Polynomial.eval₂_at_apply]
    rw [hq_eval]; exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu_bar
  have ha₁_deriv : IsUnit ((f.map φ).derivative.eval a₁) := by
    let := w; refine (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_
    change res ((f.map φ).derivative.eval a₁) ≠ 0
    rw [Polynomial.derivative_map, hcomm f.derivative, ← Polynomial.derivative_map]
    exact (hab_deriv_unit.map ι).ne_zero
  obtain ⟨a_w, haw_root, haw_sub⟩ := (@IsHenselian.henselianLocalRing L _ w hw).is_henselian
    (f.map φ) (hf.map φ) a₁ ha₁_eval ha₁_deriv
  have hres_aw : res a_w = ab.1 := by
    let := w; rw [← ha₁]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr haw_sub)
  have haw_v : v.vle a_w.1 1 := by
    have hvbar : vb.vle (res a_w) 1 := by
      let := vb; rw [hres_aw]
      exact ((valuation Kw).vle_iff_le).mpr
        (by simpa using mem_integer_iff_valuation_le_one.mp ab.2)
    exact (residueValuativeRelOfCoarsening_vle_iff hH a_w 1
      (by rw [map_one]; exact one_ne_zero)).mp (by rwa [map_one])
  let a : 𝒪[L] := ⟨a_w.1, mem_integer_iff_valuation_le_one.mpr
    (by simpa using ((valuation L).vle_iff_le).mp haw_v)⟩
  have hφa : φ a = a_w := Subtype.ext rfl
  have hψa : ψ a = ab := Subtype.ext (by change res (φ a) = ab.1; rw [hφa, hres_aw])
  refine ⟨a, ?_, ?_⟩
  · apply Subtype.ext
    have h0 : φ (f.eval a) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, hφa]; exact haw_root
    exact congrArg (fun x : Ow ↦ (x : L)) h0
  · refine (mem_maximalIdeal_iff_valuation_lt_one (a - a₀)).mpr (lt_of_not_ge fun hle ↦ ?_)
    have hv1 : v.vle 1 (a - a₀).1 := ((valuation L).vle_iff_le).mpr (by simpa using hle)
    have hres_ne : res (φ (a - a₀)) ≠ 0 := fun h0 ↦ by
      have hlt : letI := w; valuation L (a - a₀).1 < 1 := by
        let := w; exact (mem_maximalIdeal_iff_valuation_lt_one (φ (a - a₀))).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp h0)
      let := w; exact not_le_of_gt hlt (by simpa using ((valuation L).vle_iff_le).mp (hvw _ _ hv1))
    have hvbar1 : vb.vle 1 (res (φ (a - a₀))) := by
      rw [← map_one res]
      exact (residueValuativeRelOfCoarsening_vle_iff hH 1 (φ (a - a₀)) hres_ne).mpr hv1
    have hlt_bar : letI := vb; valuation Kw (res (φ (a - a₀))) < 1 := by
      let := vb
      have hsub : ψ (a - a₀) ∈ IsLocalRing.maximalIdeal 𝒪[Kw] := by
        rw [map_sub, hψa]; exact hab_sub
      exact (mem_maximalIdeal_iff_valuation_lt_one (ψ (a - a₀))).mp hsub
    let := vb; exact not_le_of_gt hlt_bar (by simpa using ((valuation Kw).vle_iff_le).mp hvbar1)

private lemma ch_isConvexSubgroup_total {L : Type u} [Field L] [ValuativeRel L]
    {H₁ H₂ : Subgroup (ValueGroupWithZero L)ˣ}
    (h₁ : IsConvexSubgroup H₁) (h₂ : IsConvexSubgroup H₂) : H₁ ≤ H₂ ∨ H₂ ≤ H₁ := by
  by_cases hle : H₁ ≤ H₂; · exact Or.inl hle
  right; obtain ⟨g, hg1, hg2⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  have haux : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → ∀ x ∈ H₂, 1 ≤ x → x ∈ H₁ := fun a ha1 ha2 ha x hx2 hx ↦
    (le_total x a).elim (h₁ a ha1 x hx) fun hax ↦ (ha2 (h₂ x hx2 a ha hax)).elim
  have hmem : ∀ a ∈ H₁, a ∉ H₂ → 1 ≤ a → H₂ ≤ H₁ := fun a ha1 ha2 ha x hx2 ↦
    (le_total 1 x).elim (haux a ha1 ha2 ha x hx2) fun hx ↦
      H₁.inv_mem_iff.mp (haux a ha1 ha2 ha x⁻¹ (H₂.inv_mem hx2) (Left.one_le_inv_iff.mpr hx))
  exact (le_total 1 g).elim (hmem g hg1 hg2) fun hg ↦
    hmem g⁻¹ (H₁.inv_mem hg1) (fun h ↦ hg2 (H₂.inv_mem_iff.mp h)) (Left.one_le_inv_iff.mpr hg)

private lemma ch_exists_max_min_convex {L : Type u} [Field L] [ValuativeRel L]
    (G : Finset (Subgroup (ValueGroupWithZero L)ˣ)) (hGne : G.Nonempty)
    (hG : ∀ H ∈ G, IsConvexSubgroup H) :
    (∃ M ∈ G, ∀ H ∈ G, H ≤ M) ∧ (∃ m ∈ G, ∀ H ∈ G, m ≤ H) := by
  classical
  refine Finset.induction_on G (fun h ↦ (Finset.not_nonempty_empty h).elim)
    (fun A G _ ih _ hG ↦ ?_) hGne hG
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨A, Finset.mem_singleton_self A, fun H hH ↦ le_of_eq (Finset.mem_singleton.mp hH)⟩,
      ⟨A, Finset.mem_singleton_self A, fun H hH ↦ le_of_eq (Finset.mem_singleton.mp hH).symm⟩⟩
  · obtain ⟨⟨M, hMG, hM⟩, ⟨m, hmG, hm⟩⟩ := ih hne fun H hH ↦ hG H (Finset.mem_insert_of_mem hH)
    refine ⟨(ch_isConvexSubgroup_total (hG A (Finset.mem_insert_self A G))
      (hG M (Finset.mem_insert_of_mem hMG))).elim
      (fun hAM ↦ ⟨M, Finset.mem_insert_of_mem hMG, fun H hH ↦
        (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hAM) (hM H)⟩)
      (fun hMA ↦ ⟨A, Finset.mem_insert_self A G, fun H hH ↦
        (Finset.mem_insert.mp hH).elim (fun h ↦ le_of_eq h) fun h ↦ (hM H h).trans hMA⟩),
      (ch_isConvexSubgroup_total (hG A (Finset.mem_insert_self A G))
        (hG m (Finset.mem_insert_of_mem hmG))).elim
      (fun hAm ↦ ⟨A, Finset.mem_insert_self A G, fun H hH ↦
        (Finset.mem_insert.mp hH).elim (fun h ↦ le_of_eq h.symm) fun h ↦ hAm.trans (hm H h)⟩)
      (fun hmA ↦ ⟨m, Finset.mem_insert_of_mem hmG, fun H hH ↦
        (Finset.mem_insert.mp hH).elim (fun h ↦ h ▸ hmA) (hm H)⟩)⟩

/-- Any non-henselian valued field with finitely many convex subgroups admits a consecutive pair
`H₀ < H₁` of convex subgroups with `coarseningByConvexSubgroup H₁` henselian and
`coarseningByConvexSubgroup H₀` non-henselian. (Kuhlmann, Proposition 14.41) -/
theorem exists_nonHenselian_archimedean_coarsening
    {L : Type u} [Field L] [v : ValuativeRel L]
    (hfin : { H : Subgroup (ValueGroupWithZero L)ˣ | IsConvexSubgroup H }.Finite)
    (hnh : ¬ IsHenselian L) :
    ∃ (H₀ H₁ : Subgroup (ValueGroupWithZero L)ˣ)
      (_ : IsConvexSubgroup H₀) (_ : IsConvexSubgroup H₁),
      H₀ < H₁ ∧
      (∀ H : Subgroup (ValueGroupWithZero L)ˣ, IsConvexSubgroup H → H₀ ≤ H → H ≤ H₁ →
        H = H₀ ∨ H = H₁) ∧
      @IsHenselian L _ (coarseningByConvexSubgroup H₁) ∧
      ¬ @IsHenselian L _ (coarseningByConvexSubgroup H₀) := by
  have hbot_conv : IsConvexSubgroup (⊥ : Subgroup (ValueGroupWithZero L)ˣ) := fun g hg x hx1 hxg ↦
    Subgroup.mem_bot.mpr (le_antisymm (Subgroup.mem_bot.mp hg ▸ hxg) hx1)
  have htop_conv : IsConvexSubgroup (⊤ : Subgroup (ValueGroupWithZero L)ˣ) :=
    fun _ _ _ _ _ ↦ Subgroup.mem_top _
  have hbot_eq : coarseningByConvexSubgroup (⊥ : Subgroup (ValueGroupWithZero L)ˣ) = v := by
    ext x y
    change (x = 0 ∨ (y ≠ 0 ∧ ∃ h ∈ (⊥ : Subgroup (ValueGroupWithZero L)ˣ),
      valuation L x ≤ valuation L y * (h : ValueGroupWithZero L))) ↔ v.vle x y
    refine ⟨?_, fun hxy ↦ ?_⟩
    · rintro (rfl | ⟨_, h, hh, hle⟩); · exact zero_vle y
      rw [Subgroup.mem_bot] at hh; exact ((valuation L).vle_iff_le).mpr (by simpa [hh] using hle)
    · by_cases hy : y = 0; · subst hy; exact Or.inl ((@vle_zero_iff L _ v x).mp hxy)
      exact Or.inr ⟨hy, 1, Subgroup.one_mem _, by simpa using ((valuation L).vle_iff_le).mp hxy⟩
  have hbot_nh : ¬ @IsHenselian L _ (coarseningByConvexSubgroup ⊥) := hbot_eq.symm ▸ hnh
  have htop_hens : @IsHenselian L _ (coarseningByConvexSubgroup ⊤) := by
    let w := coarseningByConvexSubgroup (K := L) ⊤
    have hw1 : ∀ y : L, y ≠ 0 → w.vle 1 y := fun y hy ↦ by
      let := v
      have hy0 : valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
      refine Or.inr ⟨hy, (Units.mk0 (valuation L y) hy0)⁻¹, Subgroup.mem_top _, ?_⟩
      rw [map_one, Units.val_inv_eq_inv_val, Units.val_mk0, mul_inv_cancel₀ hy0]
    let := w
    refine ⟨{ is_henselian := fun f _ a₀ ha₀ _ ↦ ⟨a₀, ?_, by simp⟩ }⟩
    have hlt : valuation L (f.eval a₀).1 < 1 := (mem_maximalIdeal_iff_valuation_lt_one _).mp ha₀
    apply Subtype.ext; by_contra hne
    exact not_le_of_gt hlt (by simpa using ((valuation L).vle_iff_le).mp (hw1 _ hne))
  have hS₀_fin : { H : Subgroup (ValueGroupWithZero L)ˣ |
      IsConvexSubgroup H ∧ ¬ @IsHenselian L _ (coarseningByConvexSubgroup H) }.Finite :=
    hfin.subset fun _ h ↦ h.1
  obtain ⟨H₀, hH₀_mem, hH₀_max⟩ := (ch_exists_max_min_convex hS₀_fin.toFinset
    ⟨⊥, hS₀_fin.mem_toFinset.mpr ⟨hbot_conv, hbot_nh⟩⟩
    (fun _ hH ↦ (hS₀_fin.mem_toFinset.mp hH).1)).1
  obtain ⟨hH₀_conv, hH₀_nh⟩ := hS₀_fin.mem_toFinset.mp hH₀_mem
  have hS₁_fin : { H : Subgroup (ValueGroupWithZero L)ˣ |
      IsConvexSubgroup H ∧ H₀ < H }.Finite := hfin.subset fun _ h ↦ h.1
  have hH₀_lt_top : H₀ < ⊤ := lt_of_le_of_ne le_top fun h ↦ hH₀_nh (h ▸ htop_hens)
  obtain ⟨H₁, hH₁_mem, hH₁_min⟩ := (ch_exists_max_min_convex hS₁_fin.toFinset
    ⟨⊤, hS₁_fin.mem_toFinset.mpr ⟨htop_conv, hH₀_lt_top⟩⟩
    (fun _ hH ↦ (hS₁_fin.mem_toFinset.mp hH).1)).2
  obtain ⟨hH₁_conv, hH₀_lt_H₁⟩ := hS₁_fin.mem_toFinset.mp hH₁_mem
  refine ⟨H₀, H₁, hH₀_conv, hH₁_conv, hH₀_lt_H₁, fun H hH hle₀ hle₁ ↦ ?_, ?_, hH₀_nh⟩
  · by_cases heq : H = H₀; · exact Or.inl heq
    exact Or.inr (le_antisymm hle₁ (hH₁_min H (hS₁_fin.mem_toFinset.mpr
      ⟨hH, lt_of_le_of_ne hle₀ (Ne.symm heq)⟩)))
  · by_contra hH₁_nh
    exact not_le_of_gt hH₀_lt_H₁ (hH₀_max H₁ (hS₀_fin.mem_toFinset.mpr ⟨hH₁_conv, hH₁_nh⟩))

end ValuativeRel
