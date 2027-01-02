/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ComposedValuation
public import ValuationTheory.Tame.Example14_54Base
public import ValuationTheory.Henselian.HenselianPart

/-!
# Helpers for the composite Examples 14.50 (Kuhlmann, §14.14)

* Spherical completeness and maximality of `composeValuativeRel (laurentSeriesValuativeRel k) vbar`.
* Non-henselianity of `composeValuativeRel w vbar` and nontriviality of `henselianPart`.
* Canonical residue-field isomorphism `𝓀[LaurentSeries k] ≃+* k` for `laurentSeriesValuativeRel k`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Examples 14.50 (p. 388).
-/

@[expose] public section

open scoped ValuativeRel WithZero

universe u

namespace ValuativeRel

private lemma val_eq_one_of_res_ne {K : Type u} [Field K] [ValuativeRel K] {x : 𝒪[K]}
    (hx : IsLocalRing.residue 𝒪[K] x ≠ 0) : valuation K x.1 = 1 :=
  le_antisymm (mem_integer_iff_valuation_le_one.mp x.2) (le_of_not_gt fun hlt ↦
    hx ((IsLocalRing.residue_eq_zero_iff _).mpr
      ((mem_maximalIdeal_iff_valuation_lt_one x).mpr hlt)))

section CompositeLaurent

/-- Composing the `t`-adic valuation on `k((t))` with a spherically complete valuation `vbar`
on its residue field yields a spherically complete valuation (Kuhlmann, §14.14, Examples 14.50). -/
theorem isSphericallyComplete_composeValuativeRel_laurentSeries (k : Type u) [Field k]
    (vbar : letI := laurentSeriesValuativeRel k; ValuativeRel 𝓀[LaurentSeries k])
    (hvbar : letI := laurentSeriesValuativeRel k; letI := vbar;
      IsSphericallyComplete (K := 𝓀[LaurentSeries k])) :
    letI := composeValuativeRel (laurentSeriesValuativeRel k) vbar
    IsSphericallyComplete (K := LaurentSeries k) := by
  let w := laurentSeriesValuativeRel k; let v := composeValuativeRel w vbar
  let vw : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  have hw_vle (x y : LaurentSeries k) : w.vle x y ↔ vw x ≤ vw y := by
    let := w; have := laurentSeriesValuation_compatible k; exact Valuation.vle_iff_le (v := vw)
  have hv_le {x y : LaurentSeries k} (h : v.vle x y) : vw x ≤ vw y :=
    (hw_vle x y).mp (isCoarsening_composeValuativeRel w vbar x y h)
  have hv_lt {x y : LaurentSeries k} (h : vw x < vw y) : v.vle x y :=
    (composeValuativeRel_vle_iff w vbar x y).mpr
      (Or.inl ⟨(hw_vle x y).mpr h.le, fun h' ↦ not_le_of_gt h ((hw_vle y x).mp h')⟩)
  intro c γ _ hnest
  have hself i : c i ∈ @closedBall _ _ v (c i) (γ i) := by
    change v.vle (c i - c i) (γ i); rw [sub_self]; exact @zero_vle _ _ v (γ i)
  have hsub_vw {i j} (h : @closedBall _ _ v (c i) (γ i) ⊆ @closedBall _ _ v (c j) (γ j)) :
      vw (γ i) ≤ vw (γ j) := by
    have h1 : vw (c i + γ i - c j) ≤ vw (γ j) := hv_le (h (by
      change v.vle (c i + γ i - c i) (γ i); rw [add_sub_cancel_left]; exact v.vle_refl _))
    rw [show γ i = (c i + γ i - c j) - (c i - c j) by ring]
    exact (vw.map_sub _ _).trans (max_le h1 (hv_le (h (hself i))))
  have hsub_lt {i j} (hij : vw (γ i) < vw (γ j)) :
      @closedBall _ _ v (c i) (γ i) ⊆ @closedBall _ _ v (c j) (γ j) :=
    (hnest i j).elim id fun h x hx ↦ by
      change v.vle (x - c j) (γ j); rw [show x - c j = (x - c i) - (c j - c i) by ring]
      exact hv_lt ((vw.map_sub _ _).trans_lt
        ((max_le (hv_le hx) (hv_le (h (hself j)))).trans_lt hij))
  by_cases hmin : ∃ i₀, ∀ j, vw (γ i₀) ≤ vw (γ j)
  · obtain ⟨i₀, hi₀⟩ := hmin
    by_cases ha0 : γ i₀ = 0
    · refine ⟨c i₀, Set.mem_iInter.mpr fun j ↦ (hnest i₀ j).elim (fun h ↦ h (hself i₀)) fun h ↦ ?_⟩
      have h0 : v.vle (c j - c i₀) 0 := by rw [← ha0]; exact h (hself j)
      exact (sub_eq_zero.mp ((@vle_zero_iff _ _ v _).mp h0)).symm ▸ hself j
    · let a := γ i₀; let c₀ := c i₀; let := w
      let S := { j | @closedBall _ _ v (c j) (γ j) ⊆ @closedBall _ _ v c₀ a }
      have hmc {j} (hj : j ∈ S) : (c j - c₀) / a ∈ 𝒪[LaurentSeries k] :=
        (mem_integer_iff_vle_one w _).mpr ((@div_vle_one_iff _ _ w _ _ ha0).mpr
          ((hw_vle _ _).mpr (hv_le (hj (hself j)))))
      have hvw_eq {j} (hj : j ∈ S) : vw (γ j) = vw a := le_antisymm (hsub_vw hj) (hi₀ j)
      have hmg {j} (hj : j ∈ S) : γ j / a ∈ 𝒪[LaurentSeries k] :=
        (mem_integer_iff_vle_one w _).mpr ((@div_vle_one_iff _ _ w _ _ ha0).mpr
          ((hw_vle _ _).mpr (hvw_eq hj).le))
      let cbar j (hj : j ∈ S) := IsLocalRing.residue 𝒪[LaurentSeries k] ⟨(c j - c₀) / a, hmc hj⟩
      let gbar j (hj : j ∈ S) := IsLocalRing.residue 𝒪[LaurentSeries k] ⟨γ j / a, hmg hj⟩
      have hball {j} (hj : j ∈ S) (u : 𝒪[LaurentSeries k]) :
          (c₀ + a * u.1) ∈ @closedBall _ _ v (c j) (γ j) ↔
            vbar.vle (IsLocalRing.residue 𝒪[LaurentSeries k] u - cbar j hj) (gbar j hj) := by
        let d := u.1 - (c j - c₀) / a; let g := γ j / a
        have hd : d ∈ 𝒪[LaurentSeries k] := 𝒪[LaurentSeries k].sub_mem u.2 (hmc hj)
        have hvg : vw g = 1 := by
          rw [map_div₀, hvw_eq hj, div_self ((Valuation.ne_zero_iff vw).mpr ha0)]
        have hg0 : g ≠ 0 := (Valuation.ne_zero_iff vw).mp (hvg ▸ one_ne_zero)
        have hrg : gbar j hj ≠ 0 := fun h0 ↦ not_lt_of_ge ((valuation _).vle_iff_le.mp
          ((hw_vle 1 g).mpr (by rw [map_one, hvg]))) (by
          rw [map_one]
          exact (mem_maximalIdeal_iff_valuation_lt_one ⟨g, hmg hj⟩).mp
            ((IsLocalRing.residue_eq_zero_iff _).mp h0))
        have hwdg : w.vle d g := (hw_vle d g).mpr (((hw_vle d 1).mp
          ((mem_integer_iff_vle_one w d).mp hd)).trans (by rw [map_one, hvg]))
        have hveq : v.vle (c₀ + a * u.1 - c j) (γ j) ↔ v.vle d g := by
          rw [show c₀ + a * u.1 - c j = a * d by
              dsimp only [d]; rw [mul_sub, mul_div_cancel₀ _ ha0]; ring,
            show γ j = a * g from (mul_div_cancel₀ _ ha0).symm]
          let := v
          have ha_pos : (0 : ValueGroupWithZero (LaurentSeries k)) < valuation _ a :=
            lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff _).mpr ha0).symm
          simp only [(valuation _).vle_iff_le, map_mul]
          exact mul_le_mul_iff_right₀ ha_pos
        change v.vle (c₀ + a * u.1 - c j) (γ j) ↔ _
        rw [hveq, ← show IsLocalRing.residue 𝒪[LaurentSeries k] ⟨d, hd⟩ =
            IsLocalRing.residue 𝒪[LaurentSeries k] u - cbar j hj from
              map_sub (IsLocalRing.residue 𝒪[LaurentSeries k]) u ⟨(c j - c₀) / a, hmc hj⟩,
          composeValuativeRel_vle_iff w vbar d g]
        by_cases hwgd : w.vle g d
        · have hdg : d / g ∈ 𝒪[LaurentSeries k] :=
            (mem_integer_iff_vle_one w _).mpr ((@div_vle_one_iff _ _ w _ _ hg0).mpr hwdg)
          have hres : IsLocalRing.residue 𝒪[LaurentSeries k] ⟨d / g, hdg⟩ =
              IsLocalRing.residue 𝒪[LaurentSeries k] ⟨d, hd⟩ / gbar j hj := eq_div_of_mul_eq hrg
            (by rw [← map_mul]; congr 1; exact Subtype.ext (div_mul_cancel₀ d hg0))
          refine ⟨?_, fun h ↦ Or.inr ⟨hwdg, hwgd, Or.inr fun _ ↦
            hres ▸ (@div_vle_one_iff _ _ vbar _ _ hrg).mpr h⟩⟩
          rintro (⟨_, h⟩ | ⟨_, _, h0 | h⟩)
          · exact (h hwgd).elim
          · exact (hg0 h0).elim
          · exact (@div_vle_one_iff _ _ vbar _ _ hrg).mp (hres ▸ h hdg)
        · have hrd0 : IsLocalRing.residue 𝒪[LaurentSeries k] ⟨d, hd⟩ = 0 := by
            refine (IsLocalRing.residue_eq_zero_iff _).mpr
              ((mem_maximalIdeal_iff_valuation_lt_one ⟨d, hd⟩).mpr
                (lt_of_le_of_ne (mem_integer_iff_valuation_le_one.mp hd) fun h1 ↦ hwgd ?_))
            refine (hw_vle g d).mpr ?_
            rw [hvg]
            simpa using (hw_vle 1 d).mp ((valuation _).vle_iff_le.mpr (by simp [h1]))
          rw [hrd0]; exact ⟨fun _ ↦ @zero_vle _ _ vbar _, fun _ ↦ Or.inl ⟨hwdg, hwgd⟩⟩
      have hbar_sub {j₁ j₂} (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S)
          (hsub : @closedBall _ _ v (c j₁) (γ j₁) ⊆ @closedBall _ _ v (c j₂) (γ j₂)) :
          @closedBall _ _ vbar (cbar j₁ hj₁) (gbar j₁ hj₁) ⊆
            @closedBall _ _ vbar (cbar j₂ hj₂) (gbar j₂ hj₂) := fun z hz ↦ by
        obtain ⟨u, rfl⟩ := IsLocalRing.residue_surjective z
        exact (hball hj₂ u).mp (hsub ((hball hj₁ u).mpr hz))
      classical
      let pick (r : 𝓀[LaurentSeries k]) :=
        if h : ∃ j, ∃ hj : j ∈ S, gbar j hj = r then Classical.choose h else i₀
      have hpm r : pick r ∈ S := by
        dsimp only [pick]
        split_ifs with h
        · exact (Classical.choose_spec h).1
        · exact Set.Subset.rfl
      let c' r := cbar (pick r) (hpm r); let γ' r := gbar (pick r) (hpm r)
      obtain ⟨ζ, hζ⟩ := hvbar c' γ' (fun r ↦ ⟨c' r, by
          change vbar.vle (c' r - c' r) (γ' r); rw [sub_self]; exact @zero_vle _ _ vbar _⟩)
        (fun r₁ r₂ ↦ (hnest (pick r₁) (pick r₂)).imp (hbar_sub (hpm r₁) (hpm r₂))
          (hbar_sub (hpm r₂) (hpm r₁)))
      obtain ⟨u, hu⟩ := IsLocalRing.residue_surjective ζ
      refine ⟨c₀ + a * u.1, Set.mem_iInter.mpr fun j ↦ (hnest i₀ j).elim (fun h ↦ h
        ((hball Set.Subset.rfl u).mpr (hu.symm ▸
          hbar_sub (hpm 0) Set.Subset.rfl (hpm 0) (Set.mem_iInter.mp hζ 0)))) fun hj ↦ ?_⟩
      let r := gbar j hj
      have hgr : γ' r = r := by
        dsimp only [γ', pick]; split_ifs with h
        · exact (Classical.choose_spec h).2
        · exact (h ⟨j, hj, rfl⟩).elim
      have hζr : vbar.vle (ζ - c' r) (γ' r) := Set.mem_iInter.mp hζ r
      refine (hball hj u).mpr (hu.symm ▸ (hnest (pick r) j).elim (fun hsub ↦
        hbar_sub (hpm r) hj hsub hζr) fun hsub ↦ ?_)
      have hcj : vbar.vle (cbar j hj - c' r) (γ' r) := hbar_sub hj (hpm r) hsub (by
        change vbar.vle (cbar j hj - cbar j hj) (gbar j hj)
        rw [sub_self]; exact @zero_vle _ _ vbar _)
      change vbar.vle (ζ - cbar j hj) r
      rw [← hgr, show ζ - cbar j hj = (ζ - c' r) - (cbar j hj - c' r) by ring]
      let := vbar
      exact (valuation _).vle_iff_le.mpr (((valuation _).map_sub _ _).trans
        (max_le ((valuation _).vle_iff_le.mp hζr) ((valuation _).vle_iff_le.mp hcj)))
  · have hsub_w {i j} (h : @closedBall _ _ v (c i) (γ i) ⊆ @closedBall _ _ v (c j) (γ j)) :
        @closedBall _ _ w (c i) (γ i) ⊆ @closedBall _ _ w (c j) (γ j) := fun x hx ↦
      (hw_vle _ _).mpr (by
        rw [show x - c j = (x - c i) + (c i - c j) by ring]
        exact (vw.map_add _ _).trans (max_le (((hw_vle _ _).mp hx).trans (hsub_vw h))
          (hv_le (h (hself i)))))
    obtain ⟨x, hx⟩ := isSphericallyComplete_laurentSeries k c γ
      (fun i ↦ ⟨c i, by change w.vle (c i - c i) (γ i); rw [sub_self]; exact @zero_vle _ _ w _⟩)
      (fun i j ↦ (hnest i j).imp hsub_w hsub_w)
    refine ⟨x, Set.mem_iInter.mpr fun j ↦ ?_⟩
    have hex : ∃ j', vw (γ j') < vw (γ j) := by
      by_contra h; exact hmin ⟨j, fun j' ↦ not_lt.mp fun hlt ↦ h ⟨j', hlt⟩⟩
    obtain ⟨j', hj'⟩ := hex
    have h1 : v.vle (x - c j') (γ j) :=
      hv_lt (((hw_vle _ _).mp (Set.mem_iInter.mp hx j')).trans_lt hj')
    have h2 : v.vle (c j' - c j) (γ j) := hsub_lt hj' (hself j')
    change v.vle (x - c j) (γ j); let := v; rw [show x - c j = (x - c j') + (c j' - c j) by ring]
    exact (valuation _).vle_iff_le.mpr ((Valuation.map_add_le_max' _ _ _).trans
      (max_le ((valuation _).vle_iff_le.mp h1) ((valuation _).vle_iff_le.mp h2)))

/-- Composing the `t`-adic valuation on `k((t))` with a maximal valuation `vbar` on its
residue field yields a maximal valued field (Kuhlmann, §14.14, Examples 14.50). -/
theorem isMaximalField_composeValuativeRel_laurentSeries (k : Type u) [Field k]
    (vbar : letI := laurentSeriesValuativeRel k; ValuativeRel 𝓀[LaurentSeries k])
    (hvbar : letI := laurentSeriesValuativeRel k; letI := vbar;
      IsMaximalField 𝓀[LaurentSeries k]) :
    letI := composeValuativeRel (laurentSeriesValuativeRel k) vbar
    IsMaximalField (LaurentSeries k) := by
  let := composeValuativeRel (laurentSeriesValuativeRel k) vbar
  exact (isSphericallyComplete_composeValuativeRel_laurentSeries k vbar
    (by let := laurentSeriesValuativeRel k; let := vbar;
        exact hvbar.isSphericallyComplete)).isMaximalField

end CompositeLaurent

section Henselian

private lemma henselianLocalRing_of_surj_local_hom {R S : Type u}
    [CommRing R] [HenselianLocalRing R]
    [CommRing S] [IsLocalRing S]
    (φ : R →+* S) (hsurj : Function.Surjective φ)
    (hunit : ∀ x : R, IsUnit (φ x) ↔ IsUnit x) : HenselianLocalRing S := by
  have hmax (x : R) : φ x ∈ IsLocalRing.maximalIdeal S ↔ x ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff, hunit]
  have heval (p : Polynomial R) (x : R) : (p.map φ).eval (φ x) = φ (p.eval x) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp
  refine ⟨fun f hf a ha hu ↦ ?_⟩
  choose lift hlift using hsurj
  let F : Polynomial R := Polynomial.X ^ f.natDegree +
    ∑ i ∈ Finset.range f.natDegree, Polynomial.C (lift (f.coeff i)) * Polynomial.X ^ i
  have hFm : F.Monic := Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun i hi ↦
      (Polynomial.degree_C_mul_X_pow_le i _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))))
  have hFmap : F.map φ = f := by
    dsimp only [F]
    rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, hlift]
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow f]
    rw [Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul, add_comm]
  obtain ⟨b', hb'r, hb's⟩ := HenselianLocalRing.is_henselian F hFm (lift a)
    (by rw [← hmax, ← heval, hFmap, hlift]; exact ha)
    (by rw [← hunit, ← heval, ← Polynomial.derivative_map, hFmap, hlift]; exact hu)
  exact ⟨φ b', by rw [← hFmap, Polynomial.IsRoot, heval, hb'r.eq_zero, map_zero],
    by rw [← hlift a, ← map_sub, hmax]; exact hb's⟩

/-- If `(K, composeValuativeRel w vbar)` is henselian, then `(𝓀[K], vbar)` is henselian.
(Kuhlmann, §14.14, Examples 14.50) -/
theorem isHenselian_residue_of_isHenselian_composeValuativeRel
    {K : Type u} [Field K] (w : ValuativeRel K)
    (vbar : letI := w; ValuativeRel 𝓀[K])
    (hH : @IsHenselian K _ (composeValuativeRel w vbar)) :
    letI := w; @IsHenselian 𝓀[K] _ vbar := by
  let v := composeValuativeRel w vbar; let := w; let := vbar; let Rv := (@valuation K _ v).integer
  have hmem (x : K) : x ∈ Rv ↔ x ∈ composeValuationSubring w vbar := by
    rw [mem_integer_iff_vle_one v x, composeValuativeRel_vle_one_iff]
  let φ : Rv →+* 𝒪[𝓀[K]] :=
    { toFun := fun x ↦ ⟨IsLocalRing.residue 𝒪[K] ⟨x.1, ((hmem x.1).mp x.2).1⟩,
        ((hmem x.1).mp x.2).2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul (IsLocalRing.residue 𝒪[K])
        ⟨a.1, ((hmem a.1).mp a.2).1⟩ ⟨b.1, ((hmem b.1).mp b.2).1⟩)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add (IsLocalRing.residue 𝒪[K])
        ⟨a.1, ((hmem a.1).mp a.2).1⟩ ⟨b.1, ((hmem b.1).mp b.2).1⟩) }
  have hsurj : Function.Surjective φ := fun r ↦ by
    obtain ⟨⟨x, hxw⟩, hrx⟩ := IsLocalRing.residue_surjective r.1
    exact ⟨⟨x, (hmem x).mpr ⟨hxw, hrx.symm ▸ r.2⟩⟩, Subtype.ext hrx⟩
  have hunit (x : Rv) : IsUnit (φ x) ↔ IsUnit x := ⟨fun ⟨u, hu⟩ ↦ by
    let ui : 𝒪[𝓀[K]] := (u⁻¹ : (𝒪[𝓀[K]])ˣ)
    have hmul : (φ x).1 * ui.1 = 1 :=
      congrArg Subtype.val (by rw [← hu]; exact Units.mul_inv u : φ x * ui = 1)
    have hr0 : (φ x).1 ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmul)
    have hx1 : valuation K x.1 = 1 := val_eq_one_of_res_ne (x := ⟨x.1, ((hmem x.1).mp x.2).1⟩) hr0
    have hx0 : x.1 ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
    have hiw : x.1⁻¹ ∈ 𝒪[K] :=
      mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, hx1, inv_one])
    have hir : IsLocalRing.residue 𝒪[K] ⟨x.1⁻¹, hiw⟩ = ui.1 := mul_left_cancel₀ hr0 (by
      have h1 : (φ x).1 * IsLocalRing.residue 𝒪[K] ⟨x.1⁻¹, hiw⟩ = 1 := by
        change IsLocalRing.residue 𝒪[K] ⟨x.1, _⟩ * _ = 1
        rw [← map_mul, show (⟨x.1, _⟩ : 𝒪[K]) * ⟨x.1⁻¹, hiw⟩ = 1 from
          Subtype.ext (mul_inv_cancel₀ hx0), map_one]
      exact h1.trans hmul.symm)
    exact isUnit_iff_exists_inv.mpr ⟨⟨x.1⁻¹, (hmem x.1⁻¹).mpr ⟨hiw, hir.symm ▸ ui.2⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩, fun hu ↦ hu.map φ⟩
  exact ⟨@henselianLocalRing_of_surj_local_hom Rv _ _ hH.henselianLocalRing _ _ φ hsurj hunit⟩

/-- If `w` is a nontrivial henselian valuation on `K`, then
`henselianPart (composeValuativeRel w vbar)` is nontrivial, and
`w` is a coarsening of the henselian part (the henselian part is finer than `w`).
(Kuhlmann, §14.14, Examples 14.50) -/
theorem not_isTrivial_henselianPart_composeValuativeRel
    {K : Type u} [Field K] (w : ValuativeRel K) (hw_nt : ¬ IsTrivial w)
    (hw_h : @IsHenselian K _ w) (vbar : letI := w; ValuativeRel 𝓀[K]) :
    ¬ IsTrivial (henselianPart (composeValuativeRel w vbar)) ∧
      IsCoarsening (henselianPart (composeValuativeRel w vbar)) w := by
  have hcoars : (henselianPart (composeValuativeRel w vbar)).IsCoarsening w :=
    henselianPart_isCoarsening_of_isHenselian (composeValuativeRel w vbar) w
      (isCoarsening_composeValuativeRel w vbar) hw_h
  refine ⟨fun htriv ↦ hw_nt ((isTrivial_iff_integer_eq_top w).mpr (eq_top_iff.mpr ?_)), hcoars⟩
  exact ((isTrivial_iff_integer_eq_top _).mp htriv) ▸ (isCoarsening_iff_integer_le _ w).mp hcoars

end Henselian

section LaurentResidue

private lemma mem_integer_laurentSeries_iff (k : Type u) [Field k] (f : LaurentSeries k) :
    (letI := laurentSeriesValuativeRel k; f ∈ 𝒪[LaurentSeries k]) ↔
      ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  let w := laurentSeriesValuativeRel k; let vw : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  have hvle : w.vle f 1 ↔ vw f ≤ vw 1 := by
    let := w; have := laurentSeriesValuation_compatible k; exact Valuation.vle_iff_le (v := vw)
  rw [mem_integer_iff_vle_one w f, hvle, map_one, ← WithZero.exp_zero,
    show (0 : ℤ) = -(0 : ℤ) from rfl]
  exact LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k

/-- Every constant Laurent series `HahnSeries.C c` lies in the `t`-adic valuation ring. -/
lemma laurentSeries_C_mem_integer (k : Type u) [Field k] (c : k) :
    letI := laurentSeriesValuativeRel k
    (HahnSeries.C c : LaurentSeries k) ∈ 𝒪[LaurentSeries k] :=
  (mem_integer_laurentSeries_iff k _).mpr fun _ hn ↦ by simp [HahnSeries.C_apply, ne_of_lt hn]

lemma mem_maximalIdeal_laurentSeries_iff (k : Type u) [Field k]
    (x : letI := laurentSeriesValuativeRel k; 𝒪[LaurentSeries k]) :
    (letI := laurentSeriesValuativeRel k; x ∈ IsLocalRing.maximalIdeal 𝒪[LaurentSeries k]) ↔
      x.1.coeff 0 = 0 := by
  let := laurentSeriesValuativeRel k; have := laurentSeriesValuation_compatible k
  let vw : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  rw [mem_maximalIdeal_iff_valuation_lt_one]
  have h1 : valuation (LaurentSeries k) x.1 < 1 ↔ vw x.1 < 1 := by
    have h1a : (1 : LaurentSeries k) ≤ᵥ x.1 ↔ 1 ≤ valuation (LaurentSeries k) x.1 := by
      simpa using (valuation (LaurentSeries k)).vle_iff_le (x := 1) (y := x.1)
    have h1b : (1 : LaurentSeries k) ≤ᵥ x.1 ↔ 1 ≤ vw x.1 := by
      simpa using Valuation.vle_iff_le (v := vw) (x := 1) (y := x.1)
    rw [← not_le, ← not_le]
    exact not_congr (h1a.symm.trans h1b)
  have h2 : vw x.1 < 1 ↔ vw x.1 ≤ WithZero.exp (-1 : ℤ) := ⟨fun h ↦ by
    by_cases h0 : vw x.1 = 0
    · rw [h0]; exact zero_le
    · rw [← WithZero.log_le_iff_le_exp h0]
      have : WithZero.log (vw x.1) < 0 := by
        rw [← WithZero.log_one]; exact (WithZero.log_lt_log h0 one_ne_zero).mpr h
      omega, fun h ↦ h.trans_lt (by
        rw [← WithZero.exp_zero]
        exact (show WithZero.exp (-1 : ℤ) < WithZero.exp (0 : ℤ) from
          WithZero.exp_lt_exp.mpr (by decide)))⟩
  rw [h1, h2, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k]
  refine ⟨fun h ↦ h 0 (by norm_num), fun h0 n hn ↦ ?_⟩
  rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
  · exact (mem_integer_laurentSeries_iff k x.1).mp x.2 n hneg
  · exact h0

noncomputable def laurentSeriesConstCoeffHom (k : Type u) [Field k] :
    letI := laurentSeriesValuativeRel k; 𝒪[LaurentSeries k] →+* k :=
  letI := laurentSeriesValuativeRel k
  { toFun := fun x ↦ x.1.coeff 0, map_one' := by simp, map_zero' := by simp
    map_add' := fun _ _ ↦ by simp
    map_mul' := fun x y ↦ by
      let vw : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
      have hle1 (z : 𝒪[LaurentSeries k]) : vw z.1 ≤ 1 := by
        rw [← WithZero.exp_zero, show (0 : ℤ) = -(0 : ℤ) from rfl]
        exact (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr
          ((mem_integer_laurentSeries_iff k z.1).mp z.2)
      have hsub (z : 𝒪[LaurentSeries k]) :
          vw (z.1 - HahnSeries.C (z.1.coeff 0)) ≤ WithZero.exp (-1 : ℤ) :=
        (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mpr fun n hn ↦ by
          rcases lt_or_eq_of_le (show n ≤ 0 by omega) with hneg | rfl
          · simp [(mem_integer_laurentSeries_iff k z.1).mp z.2 n hneg,
              HahnSeries.C_apply, ne_of_lt hneg]
          · simp [HahnSeries.C_apply]
      have hdiff : vw (x.1 * y.1 - HahnSeries.C (x.1.coeff 0 * y.1.coeff 0)) ≤
          WithZero.exp (-1 : ℤ) := by
        rw [map_mul, show x.1 * y.1 - HahnSeries.C (x.1.coeff 0) * HahnSeries.C (y.1.coeff 0) =
          x.1 * (y.1 - HahnSeries.C (y.1.coeff 0)) +
            (x.1 - HahnSeries.C (x.1.coeff 0)) * HahnSeries.C (y.1.coeff 0) by ring]
        exact (vw.map_add _ _).trans (max_le
          (by rw [map_mul]; exact (mul_le_mul' (hle1 x) (hsub y)).trans (by rw [one_mul]))
          (by rw [map_mul]; exact (mul_le_mul' (hsub x)
            (hle1 ⟨_, laurentSeries_C_mem_integer k _⟩)).trans (by rw [mul_one])))
      have h0 := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).mp hdiff 0 (by norm_num)
      rw [HahnSeries.coeff_sub, sub_eq_zero] at h0; simpa [HahnSeries.C_apply] using h0 }

/-- The residue field of `LaurentSeries k` for `laurentSeriesValuativeRel k` is canonically
isomorphic to `k` via the constant-term map `f ↦ f.coeff 0`. -/
noncomputable def laurentSeriesResidueEquiv (k : Type u) [Field k] :
    letI := laurentSeriesValuativeRel k; 𝓀[LaurentSeries k] ≃+* k :=
  letI := laurentSeriesValuativeRel k
  let toFun : 𝓀[LaurentSeries k] →+* k := Ideal.Quotient.lift
    (IsLocalRing.maximalIdeal 𝒪[LaurentSeries k]) (laurentSeriesConstCoeffHom k)
    (fun a ha ↦ (mem_maximalIdeal_laurentSeries_iff k a).mp ha)
  { toFun := toFun, map_mul' := toFun.map_mul, map_add' := toFun.map_add
    invFun := fun c ↦
      IsLocalRing.residue 𝒪[LaurentSeries k] ⟨HahnSeries.C c, laurentSeries_C_mem_integer k c⟩
    left_inv := fun r ↦ by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      change IsLocalRing.residue 𝒪[LaurentSeries k]
          ⟨HahnSeries.C (x.1.coeff 0), laurentSeries_C_mem_integer k _⟩ =
        IsLocalRing.residue 𝒪[LaurentSeries k] x
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_laurentSeries_iff]; simp [HahnSeries.C_apply]
    right_inv := fun c ↦ by
      change (HahnSeries.C c : LaurentSeries k).coeff 0 = c; simp [HahnSeries.C_apply] }

/-- `laurentSeriesResidueEquiv` sends the residue of `x ∈ 𝒪[k((t))]` to its constant term. -/
@[simp]
theorem laurentSeriesResidueEquiv_apply_residue (k : Type u) [Field k]
    (x : letI := laurentSeriesValuativeRel k; 𝒪[LaurentSeries k]) :
    letI := laurentSeriesValuativeRel k
    laurentSeriesResidueEquiv k (IsLocalRing.residue 𝒪[LaurentSeries k] x) = x.1.coeff 0 := rfl

/-- The inverse of `laurentSeriesResidueEquiv` sends `c : k` to the residue of `HahnSeries.C c`. -/
@[simp]
theorem laurentSeriesResidueEquiv_symm_apply (k : Type u) [Field k] (c : k) :
    letI := laurentSeriesValuativeRel k
    (laurentSeriesResidueEquiv k).symm c =
      IsLocalRing.residue 𝒪[LaurentSeries k] ⟨HahnSeries.C c, laurentSeries_C_mem_integer k c⟩ :=
  rfl

end LaurentResidue

end ValuativeRel
