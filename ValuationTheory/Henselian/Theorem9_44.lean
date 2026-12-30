/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.WeakApproximation
public import ValuationTheory.Tame.KrasnerSplitting
public import ValuationTheory.Tame.CoarseningHenselian
public import ValuationTheory.Tame.Lemma13_47Residue
public import Mathlib.FieldTheory.IsSepClosed

/-!
# F. K. Schmidt's Theorem (Kuhlmann, §9.13, Theorem 9.44 and Corollary 9.45)

Formalizes **Kuhlmann, §9.13, Theorem 9.44** (a field admitting two non-trivial independent
henselian valuations is separably closed) and **Kuhlmann, §9.13, Corollary 9.45** (if a field
admits two incomparable henselian valuations, then the residue field of their finest common
coarsening is separably closed).

## Main results

* `ValuativeRel.theorem9_44`: **Kuhlmann, §9.13, Theorem 9.44** (F. K. Schmidt).
* `ValuativeRel.corollary9_45`: **Kuhlmann, §9.13, Corollary 9.45**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §9.13, Theorem 9.44 and Corollary 9.45.
-/

@[expose] public section

noncomputable section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

/-! ### Kuhlmann, §9.13, Theorem 9.44 -/

private lemma separable_mul_of_isCoprime {R : Type*} [CommRing R] {p q : R[X]}
    (hp : p.Separable) (hq : q.Separable) (hcop : IsCoprime p q) : (p * q).Separable := by
  rw [Polynomial.Separable, Polynomial.derivative_mul]
  obtain ⟨u₁, v₁, h₁⟩ := hp.mul_right hcop
  obtain ⟨u₂, v₂, h₂⟩ := hq.mul_right hcop.symm
  exact IsCoprime.mul_left ⟨u₁ - v₁ * q.derivative, v₁, by rw [← h₁]; ring⟩
    ⟨u₂ - v₂ * p.derivative, v₂, by rw [← h₂]; ring⟩

private lemma prod_X_sub_C_props {K : Type u} [Field K] {a : ℕ → K}
    (ha : ∀ {i j : ℕ}, i < j → a j ≠ a i) (n : ℕ) :
    (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (a i))).Monic ∧
    (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (a i))).natDegree = n ∧
    (∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (a i))).Separable := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.prod_empty]
    refine ⟨Polynomial.monic_one, Polynomial.natDegree_one, ?_⟩
    rw [Polynomial.Separable, Polynomial.derivative_one]
    exact isCoprime_one_left
  | succ k ih =>
    rw [Finset.prod_range_succ]
    set q : K[X] := ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (a i))
    have hX_monic : (Polynomial.X - Polynomial.C (a k)).Monic := Polynomial.monic_X_sub_C (a k)
    have hX_sep : (Polynomial.X - Polynomial.C (a k)).Separable := by
      rw [Polynomial.Separable, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero]
      exact isCoprime_one_right
    have hcop : IsCoprime q (Polynomial.X - Polynomial.C (a k)) :=
      ((Polynomial.irreducible_X_sub_C (a k)).coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have h0 : q.eval (a k) = 0 := Polynomial.dvd_iff_isRoot.mp hdvd
        have hev : q.eval (a k) = ∏ i ∈ Finset.range k, (a k - a i) := by
          change (Polynomial.evalRingHom (a k)) q = _
          rw [map_prod]
          exact Finset.prod_congr rfl fun i _ ↦ by simp
        rw [hev, Finset.prod_eq_zero_iff] at h0
        obtain ⟨i, hi, hik⟩ := h0
        exact ha (Finset.mem_range.mp hi) (sub_eq_zero.mp hik)).symm
    refine ⟨ih.1.mul hX_monic, ?_, separable_mul_of_isCoprime ih.2.2 hX_sep hcop⟩
    rw [Polynomial.natDegree_mul ih.1.ne_zero hX_monic.ne_zero, ih.2.1,
      Polynomial.natDegree_X_sub_C]

private lemma exists_monic_natDegree_coeff {K : Type u} [Field K] (n : ℕ) (c : ℕ → K) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = n ∧ ∀ i < n, g.coeff i = c i := by
  let g : K[X] := Polynomial.X ^ n + ∑ i ∈ Finset.range n, Polynomial.monomial i (c i)
  have hsum_coeff (s : Finset ℕ) (k : ℕ) :
      (∑ i ∈ s, Polynomial.monomial i (c i)).coeff k =
        ∑ i ∈ s, (Polynomial.monomial i (c i)).coeff k := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  have hsum_val (k : ℕ) :
      (∑ i ∈ Finset.range n, Polynomial.monomial i (c i)).coeff k =
        if k < n then c k else 0 := by
    rw [hsum_coeff]
    simp only [Polynomial.coeff_monomial]
    split_ifs with hk
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hbk
        split_ifs with h
        · exact (hbk (by omega)).elim
        · rfl
      · intro h; exact (h (Finset.mem_range.mpr hk)).elim
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with h
      · exact (hk (by have := Finset.mem_range.mp hb; omega)).elim
      · rfl
  have hX_ne {k : ℕ} (hk : k ≠ n) : (Polynomial.X ^ n : K[X]).coeff k = 0 := by
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact (hk (by omega)).elim
    · rfl
  have hg_lt (k : ℕ) (hk : k < n) : g.coeff k = c k := by
    rw [Polynomial.coeff_add, hX_ne (Nat.ne_of_lt hk), zero_add, hsum_val]
    simp [hk]
  have hg_eq : g.coeff n = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self, hsum_val]
    simp
  have hg_gt (k : ℕ) (hk : n < k) : g.coeff k = 0 := by
    rw [Polynomial.coeff_add, hX_ne (Nat.ne_of_gt hk), zero_add, hsum_val]
    simp [not_lt_of_gt hk]
  have hg_deg : g.natDegree = n :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hg_eq]; exact one_ne_zero))
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_eq]
  exact ⟨g, hg_monic, hg_deg, hg_lt⟩

/-- **Kuhlmann, §9.13, Theorem 9.44** (F. K. Schmidt): if a field `K` admits two non-trivial
independent henselian valuations, then `K` is separably closed. -/
theorem theorem9_44 {K : Type u} [Field K] {v₁ v₂ : ValuativeRel K}
    (h₁ : ¬ IsTrivial v₁) (h₂ : ¬ IsTrivial v₂) (hind : IsIndependent v₁ v₂)
    (hh₁ : @IsHenselian K _ v₁) (hh₂ : @IsHenselian K _ v₂) :
    IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun f hf_monic hf_irr hf_sep ↦ ?_
  let n := f.natDegree
  have hnt₁ : letI := v₁; Nontrivial (ValueGroupWithZero K)ˣ := by
    by_contra h
    exact h₁ (not_nontrivial_iff_subsingleton.mp h)
  obtain ⟨x, hx0, hx1⟩ := @exists_lt_one_of_nontrivial K _ v₁ hnt₁
  have hpow_ne {i j : ℕ} (hij : i < j) : x ^ j ≠ x ^ i := by
    let := v₁
    have hxpos : 0 < valuation K x := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0)
    have hlt : valuation K (x ^ j) < valuation K (x ^ i) := by
      induction hij with
      | refl =>
        rw [map_pow, map_pow, pow_succ]
        have hpos : 0 < valuation K x ^ i := zero_lt_iff.mpr (pow_ne_zero i hxpos.ne')
        have hmul := mul_lt_mul_of_pos_left hx1 hpos
        rwa [mul_one] at hmul
      | @step m _ ih =>
        refine lt_trans ?_ ih
        rw [map_pow, map_pow, pow_succ]
        have hpos : 0 < valuation K x ^ m := zero_lt_iff.mpr (pow_ne_zero m hxpos.ne')
        have hmul := mul_lt_mul_of_pos_left hx1 hpos
        rwa [mul_one] at hmul
    intro heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  let h : K[X] := ∏ i ∈ Finset.range n, (Polynomial.X - Polynomial.C (x ^ i))
  obtain ⟨hh_monic, hh_deg, hh_sep⟩ := prod_X_sub_C_props hpow_ne n
  have hstab₁ : ∃ γ₁ : (letI := v₁; (ValueGroupWithZero K)ˣ),
      ∀ g : K[X], g.Monic → g.natDegree = n →
        (∀ i < n, (letI := v₁; valuation K (f.coeff i - g.coeff i) <
          (γ₁ : ValueGroupWithZero K))) →
        g.Separable ∧ splittingFieldIn g = splittingFieldIn f := by
    let := v₁
    have := hh₁
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    exact exists_stability_splittingField hf_monic hf_sep
  have hstab₂ : ∃ γ₂ : (letI := v₂; (ValueGroupWithZero K)ˣ),
      ∀ g : K[X], g.Monic → g.natDegree = n →
        (∀ i < n, (letI := v₂; valuation K (h.coeff i - g.coeff i) <
          (γ₂ : ValueGroupWithZero K))) →
        g.Separable ∧ splittingFieldIn g = splittingFieldIn h := by
    let := v₂
    have := hh₂
    let := absoluteValuativeRel K
    have := absoluteValuativeExtension K
    have hst := exists_stability_splittingField hh_monic hh_sep
    rwa [hh_deg] at hst
  obtain ⟨γ₁, hγ₁_stab⟩ := hstab₁
  obtain ⟨γ₂, hγ₂_stab⟩ := hstab₂
  have hγ₁_pos : (letI := v₁; 0 < (γ₁ : ValueGroupWithZero K)) := by
    let := v₁; exact zero_lt_iff.mpr γ₁.ne_zero
  have hγ₂_pos : (letI := v₂; 0 < (γ₂ : ValueGroupWithZero K)) := by
    let := v₂; exact zero_lt_iff.mpr γ₂.ne_zero
  have happrox (i : ℕ) : ∃ c : K,
      (letI := v₁; valuation K (f.coeff i - c) < (γ₁ : ValueGroupWithZero K)) ∧
      (letI := v₂; valuation K (h.coeff i - c) < (γ₂ : ValueGroupWithZero K)) := by
    obtain ⟨c, hc₁, hc₂⟩ := exists_val_sub_lt_of_isIndependent h₁ h₂ hind (f.coeff i) (h.coeff i)
      γ₁.1 hγ₁_pos γ₂.1 hγ₂_pos
    exact ⟨c,
      by let := v₁; rwa [Valuation.map_sub_swap],
      by let := v₂; rwa [Valuation.map_sub_swap]⟩
  obtain ⟨g, hg_monic, hg_deg, hg_coeff⟩ :=
    exists_monic_natDegree_coeff n fun i ↦ (happrox i).choose
  have hsf₁ : splittingFieldIn g = splittingFieldIn f :=
    (hγ₁_stab g hg_monic hg_deg fun i hi ↦ by
      rw [hg_coeff i hi]; exact (happrox i).choose_spec.1).2
  have hsf₂ : splittingFieldIn g = splittingFieldIn h :=
    (hγ₂_stab g hg_monic hg_deg fun i hi ↦ by
      rw [hg_coeff i hi]; exact (happrox i).choose_spec.2).2
  have hh_sf : splittingFieldIn h ≤ ⊥ := by
    rw [splittingFieldIn_le_iff]
    intro α hα
    simp only [h, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hα
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hα
    exact IntermediateField.mem_bot.mpr ⟨x ^ i, (sub_eq_zero.mp hi).symm⟩
  have hdeg_map : (f.map (algebraMap K (AlgebraicClosure K))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective]
    exact (Polynomial.degree_pos_of_irreducible hf_irr).ne'
  obtain ⟨α, hα_root⟩ :=
    IsAlgClosed.exists_root (f.map (algebraMap K (AlgebraicClosure K))) hdeg_map
  have hα : Polynomial.aeval α f = 0 := by
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hα_bot : α ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) :=
    hh_sf (hsf₂ ▸ hsf₁.symm ▸ mem_splittingFieldIn_of_aeval_eq_zero hα)
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hα_bot
  exact ⟨r, (algebraMap K (AlgebraicClosure K)).injective (by
    rw [map_zero, ← Polynomial.eval_map_apply, hr]; exact hα_root)⟩

/-! ### Kuhlmann, §9.13, Corollary 9.45 -/

private def residueValuationSubringOfIsCoarsening {K : Type u} [Field K]
    (v w : ValuativeRel K) : letI := w; ValuationSubring 𝓀[K] :=
  letI := w
  { carrier := { r : 𝓀[K] | ∃ x : 𝒪[K], (letI := v; x.1 ∈ 𝒪[K]) ∧
      IsLocalRing.residue 𝒪[K] x = r }
    zero_mem' := ⟨0, (letI := v; 𝒪[K].zero_mem), map_zero _⟩
    one_mem' := ⟨1, (letI := v; 𝒪[K].one_mem), map_one _⟩
    neg_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨-x, (letI := v; 𝒪[K].neg_mem hx), map_neg _ x⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x + y, (letI := v; 𝒪[K].add_mem hx hy), map_add _ x y⟩
    mul_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, (letI := v; 𝒪[K].mul_mem hx hy), map_mul _ x y⟩
    mem_or_inv_mem' := fun r ↦ by
      by_cases hr : r = 0
      · subst hr
        exact Or.inl ⟨0, (letI := v; 𝒪[K].zero_mem), map_zero _⟩
      · obtain ⟨x, hxres⟩ := IsLocalRing.residue_surjective r
        have hx1 : valuation K x.1 = 1 := val_eq_one_of_res_ne_zero (hxres.symm ▸ hr)
        have hx0 : x.1 ≠ 0 := (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
        have hinv_w : x.1⁻¹ ∈ 𝒪[K] :=
          mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, hx1, inv_one])
        let xinv : 𝒪[K] := ⟨x.1⁻¹, hinv_w⟩
        have hmul : x * xinv = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
        have hres_inv : IsLocalRing.residue 𝒪[K] xinv = r⁻¹ :=
          eq_inv_of_mul_eq_one_right (by rw [← hxres, ← map_mul, hmul, map_one])
        rcases (letI := v; Valuation.val_le_one_or_val_inv_le_one (valuation K) x.1) with
          hv | hv
        · exact Or.inl ⟨x, (letI := v; mem_integer_iff_valuation_le_one.mpr hv), hxres⟩
        · exact Or.inr ⟨xinv, (letI := v; mem_integer_iff_valuation_le_one.mpr hv), hres_inv⟩ }

@[instance_reducible]
private def residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    (v w : ValuativeRel K) : letI := w; ValuativeRel 𝓀[K] :=
  letI := w
  ofValuationSubring (residueValuationSubringOfIsCoarsening v w)

private lemma mem_residueValuationSubring_iff {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : IsCoarsening v w) (x : letI := w; 𝒪[K]) :
    (letI := w; IsLocalRing.residue 𝒪[K] x ∈ residueValuationSubringOfIsCoarsening v w) ↔
      (letI := v; x.1 ∈ 𝒪[K]) := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hsub_w : (letI := w; valuation K (x.1 - y.1) < 1) := by
    let := w
    exact (mem_maximalIdeal_iff_valuation_lt_one (x - y)).mp
      ((IsLocalRing.residue_eq_zero_iff (x - y)).mp (by rw [map_sub, hyx, sub_self]))
  have hsub_v : (letI := v; valuation K (x.1 - y.1) < 1) := by
    let := v
    rw [← map_one (valuation K)]
    exact valuation_lt_of_coarsening_lt h (by let := w; rwa [map_one])
  let := v
  have hsub_mem : x.1 - y.1 ∈ 𝒪[K] := mem_integer_iff_valuation_le_one.mpr hsub_v.le
  exact (show y.1 + (x.1 - y.1) = x.1 by ring) ▸ 𝒪[K].add_mem hy hsub_mem

private lemma isHenselian_residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : IsCoarsening v w) (hv : @IsHenselian K _ v) :
    letI := w
    @IsHenselian 𝓀[K] _ (residueValuativeRelOfIsCoarsening v w) := by
  let Ow := (letI := w; 𝒪[K])
  let Kw := (letI := w; 𝓀[K])
  let res : Ow →+* Kw := (letI := w; IsLocalRing.residue 𝒪[K])
  let vb : ValuativeRel Kw := residueValuativeRelOfIsCoarsening v w
  let φ : (letI := v; 𝒪[K]) →+* Ow :=
    { toFun := fun x ↦ ⟨x.1, (isCoarsening_iff_integer_le v w).mp h x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ψ : (letI := v; 𝒪[K]) →+* (letI := vb; 𝒪[Kw]) :=
    { toFun := fun x ↦ ⟨res (φ x),
        (mem_integer_ofValuationSubring_iff
          (residueValuationSubringOfIsCoarsening v w) (res (φ x))).mpr ⟨φ x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (by change res (φ 1) = 1; rw [map_one, map_one])
      map_mul' := fun x y ↦ Subtype.ext (by
        change res (φ (x * y)) = res (φ x) * res (φ y); rw [map_mul, map_mul])
      map_zero' := Subtype.ext (by change res (φ 0) = 0; rw [map_zero, map_zero])
      map_add' := fun x y ↦ Subtype.ext (by
        change res (φ (x + y)) = res (φ x) + res (φ y); rw [map_add, map_add]) }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨x, hx, hres⟩ := (mem_integer_ofValuationSubring_iff
      (residueValuationSubringOfIsCoarsening v w) y.1).mp y.2
    exact ⟨⟨x.1, hx⟩, Subtype.ext hres⟩
  have hψ_max (x : letI := v; 𝒪[K]) :
      (letI := vb; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw]) ↔
        (letI := v; x ∈ IsLocalRing.maximalIdeal 𝒪[K]) := by
    have h1 : (letI := vb; ψ x ∈ IsLocalRing.maximalIdeal 𝒪[Kw]) ↔
        (letI := vb; valuation Kw (res (φ x)) < 1) := by
      let := vb; exact mem_maximalIdeal_iff_valuation_lt_one (ψ x)
    have h2 : (letI := v; x ∈ IsLocalRing.maximalIdeal 𝒪[K]) ↔
        (letI := v; valuation K x.1 < 1) := by
      let := v; exact mem_maximalIdeal_iff_valuation_lt_one x
    rw [h1, h2]
    by_cases hr : res (φ x) = 0
    · constructor
      · intro _
        have hw_lt : (letI := w; valuation K x.1 < 1) := by
          let := w
          exact (mem_maximalIdeal_iff_valuation_lt_one (φ x)).mp
            ((IsLocalRing.residue_eq_zero_iff (φ x)).mp hr)
        let := v
        rw [← map_one (valuation K)]
        exact valuation_lt_of_coarsening_lt h (by let := w; rwa [map_one])
      · intro _; let := vb; rw [hr, map_zero]; exact zero_lt_one
    · have hx1 : (letI := w; valuation K x.1 = 1) :=
        @val_eq_one_of_res_ne_zero K _ w (φ x) hr
      have hx0 : x.1 ≠ 0 := by
        let := w; exact (Valuation.ne_zero_iff _).mp (hx1 ▸ one_ne_zero)
      have hinv_w : (letI := w; x.1⁻¹ ∈ 𝒪[K]) := by
        let := w
        exact mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, hx1, inv_one])
      let xinv : Ow := ⟨x.1⁻¹, hinv_w⟩
      have hmul : φ x * xinv = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
      have hres_inv : res xinv = (res (φ x))⁻¹ :=
        eq_inv_of_mul_eq_one_right (by rw [← map_mul, hmul, map_one])
      have hL : (letI := vb; valuation Kw (res (φ x)) < 1) ↔
          ¬ (letI := vb; (res (φ x))⁻¹ ∈ 𝒪[Kw]) := by
        rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem]
        exact ⟨fun hlt ↦ (hlt.resolve_left hr).2, fun hnot ↦ Or.inr ⟨hr, hnot⟩⟩
      have hR : (letI := v; valuation K x.1 < 1) ↔ ¬ (letI := v; x.1⁻¹ ∈ 𝒪[K]) := by
        rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem]
        exact ⟨fun hlt ↦ (hlt.resolve_left hx0).2, fun hnot ↦ Or.inr ⟨hx0, hnot⟩⟩
      rw [hL, hR, ← hres_inv]
      exact not_congr
        ((mem_integer_ofValuationSubring_iff
            (residueValuationSubringOfIsCoarsening v w) (res xinv)).trans
          (mem_residueValuationSubring_iff h xinv))
  exact (@isHenselian_and_residueEquiv_of_surj K Kw _ _ v vb hv ψ hψ_surj hψ_max).1

private lemma not_isTrivial_residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : IsCoarsening v w) (hne : v ≠ w) :
    letI := w
    ¬ IsTrivial (residueValuativeRelOfIsCoarsening v w) := by
  intro htriv
  apply hne
  refine isCoarsening_antisymm h ((isCoarsening_iff_integer_le w v).mpr fun x hx ↦ ?_)
  let := w
  have htop : (letI := residueValuativeRelOfIsCoarsening v w; 𝒪[𝓀[K]]) = ⊤ :=
    (isTrivial_iff_integer_eq_top (residueValuativeRelOfIsCoarsening v w)).mp htriv
  have hmem : (letI := residueValuativeRelOfIsCoarsening v w;
      IsLocalRing.residue 𝒪[K] (⟨x, hx⟩ : 𝒪[K]) ∈ 𝒪[𝓀[K]]) :=
    htop ▸ Subring.mem_top _
  exact (mem_residueValuationSubring_iff h ⟨x, hx⟩).mp
    ((mem_integer_ofValuationSubring_iff (residueValuationSubringOfIsCoarsening v w) _).mp hmem)

private lemma isIndependent_residueValuativeRel_finestCommonCoarsening {K : Type u} [Field K]
    (v₁ v₂ : ValuativeRel K) :
    letI := finestCommonCoarsening v₁ v₂
    IsIndependent
      (residueValuativeRelOfIsCoarsening v₁ (finestCommonCoarsening v₁ v₂))
      (residueValuativeRelOfIsCoarsening v₂ (finestCommonCoarsening v₁ v₂)) := by
  let w := finestCommonCoarsening v₁ v₂
  have hw₁ : IsCoarsening v₁ w := isCoarsening_finestCommonCoarsening_left v₁ v₂
  have hw₂ : IsCoarsening v₂ w := isCoarsening_finestCommonCoarsening_right v₁ v₂
  let := w
  intro wbar h₁ h₂
  let u : ValuativeRel K := composeValuativeRel w wbar
  have hcoars (v : ValuativeRel K) (hw : IsCoarsening v w)
      (hvb : IsCoarsening (residueValuativeRelOfIsCoarsening v w) wbar) : IsCoarsening v u :=
    (isCoarsening_iff_integer_le v u).mpr fun x hx ↦ by
      let := w
      have hxw : x ∈ 𝒪[K] := (isCoarsening_iff_integer_le v w).mp hw hx
      have hres_vb : (letI := residueValuativeRelOfIsCoarsening v w;
          IsLocalRing.residue 𝒪[K] (⟨x, hxw⟩ : 𝒪[K]) ∈ 𝒪[𝓀[K]]) :=
        (mem_integer_ofValuationSubring_iff (residueValuationSubringOfIsCoarsening v w) _).mpr
          ⟨⟨x, hxw⟩, hx, rfl⟩
      have hres_wb : (letI := wbar; IsLocalRing.residue 𝒪[K] (⟨x, hxw⟩ : 𝒪[K]) ∈ 𝒪[𝓀[K]]) :=
        (isCoarsening_iff_integer_le _ wbar).mp hvb hres_vb
      exact (mem_integer_iff_vle_one u x).mpr
        ((composeValuativeRel_vle_one_iff w wbar x).mpr ⟨hxw, hres_wb⟩)
  have hwu : IsCoarsening w u :=
    finestCommonCoarsening_isCoarsening (hcoars v₁ hw₁ h₁) (hcoars v₂ hw₂ h₂)
  refine (isTrivial_iff_integer_eq_top wbar).mpr (eq_top_iff.mpr fun r _ ↦ ?_)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  have hxu : (letI := u; x.1 ∈ 𝒪[K]) := (isCoarsening_iff_integer_le w u).mp hwu x.2
  obtain ⟨_, hres⟩ := (composeValuativeRel_vle_one_iff w wbar x.1).mp
    ((mem_integer_iff_vle_one u x.1).mp hxu)
  exact hres

/-- **Kuhlmann, §9.13, Corollary 9.45**: if a field `K` admits two incomparable henselian
valuations `v₁, v₂`, then the residue field of their finest common coarsening is separably
closed. -/
theorem corollary9_45 {K : Type u} [Field K] {v₁ v₂ : ValuativeRel K}
    (hinc : ¬ IsComparable v₁ v₂)
    (hh₁ : @IsHenselian K _ v₁) (hh₂ : @IsHenselian K _ v₂) :
    letI := finestCommonCoarsening v₁ v₂
    IsSepClosed 𝓀[K] := by
  let w := finestCommonCoarsening v₁ v₂
  have hw₁ : IsCoarsening v₁ w := isCoarsening_finestCommonCoarsening_left v₁ v₂
  have hw₂ : IsCoarsening v₂ w := isCoarsening_finestCommonCoarsening_right v₁ v₂
  have hne₁ : v₁ ≠ w := fun h ↦ hinc (Or.inr (h ▸ hw₂))
  have hne₂ : v₂ ≠ w := fun h ↦ hinc (Or.inl (h ▸ hw₁))
  let := w
  exact theorem9_44
    (not_isTrivial_residueValuativeRelOfIsCoarsening hw₁ hne₁)
    (not_isTrivial_residueValuativeRelOfIsCoarsening hw₂ hne₂)
    (isIndependent_residueValuativeRel_finestCommonCoarsening v₁ v₂)
    (isHenselian_residueValuativeRelOfIsCoarsening hw₁ hh₁)
    (isHenselian_residueValuativeRelOfIsCoarsening hw₂ hh₂)

end ValuativeRel

end
