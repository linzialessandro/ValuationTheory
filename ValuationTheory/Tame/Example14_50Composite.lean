/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_50
public import ValuationTheory.Tame.Example14_50CompositeBase

/-!
# Examples 14.50 (composite variant): nontrivial henselian part (§14.14)
Formalizes the second paragraph of **Kuhlmann, *Valuation Theory*, §14.14, Examples 14.50**
(p. 388): composing the `t`-adic valuation on `ℂ((t))` with the maximal valuations on `ℂ` from
`Example14_50.lean` gives degree-2 immediate extensions `(ℂ((t)) | ℝ((t)), v' ∘ vᵢ)` where
`ℂ((t))` is maximal, `ℝ((t))` is not henselian, and its henselian part is the `t`-adic valuation.
-/
@[expose] public section
open scoped ValuativeRel WithZero
open ValuativeExtension
universe u
namespace ValuativeRel

/-! ### 1. The degree-2 extension `ℝ((t)) →+* ℂ((t))` -/
/-- Canonical ring homomorphism `ℝ((t)) →+* ℂ((t))` acting coefficientwise via `algebraMap ℝ ℂ`. -/
noncomputable def laurentSeriesRealToComplex : LaurentSeries ℝ →+* LaurentSeries ℂ where
  toFun f := f.map (algebraMap ℝ ℂ).toNonUnitalRingHom
  map_one' := by
    ext n; by_cases h : n = 0
    · simp only [HahnSeries.map_coeff, HahnSeries.coeff_one, h, ↓reduceIte]
      exact map_one (algebraMap ℝ ℂ)
    · simp [h]
  map_mul' f g := HahnSeries.map_mul (algebraMap ℝ ℂ).toNonUnitalRingHom (x := f) (y := g)
  map_zero' := by ext n; simp
  map_add' _ _ := by ext n; simp
@[simp] lemma laurentSeriesRealToComplex_coeff (f : LaurentSeries ℝ) (n : ℤ) :
    (laurentSeriesRealToComplex f).coeff n = (f.coeff n : ℂ) := rfl
/-- The `ℝ((t))`-algebra structure on `ℂ((t))` induced by `laurentSeriesRealToComplex`. -/
@[instance_reducible]
noncomputable def laurentSeriesRealComplexAlgebra : Algebra (LaurentSeries ℝ) (LaurentSeries ℂ) :=
  laurentSeriesRealToComplex.toAlgebra
/-- The extension `ℂ((t)) / ℝ((t))` has degree `2`. -/
theorem finrank_laurentSeries_real_complex :
    letI := laurentSeriesRealComplexAlgebra
    Module.finrank (LaurentSeries ℝ) (LaurentSeries ℂ) = 2 := by
  let := laurentSeriesRealComplexAlgebra
  let reS (f : LaurentSeries ℂ) : LaurentSeries ℝ :=
    ⟨fun n ↦ (f.coeff n).re, f.isPWO_support'.mono fun _ hn h0 ↦ hn (by simp [h0])⟩
  let imS (f : LaurentSeries ℂ) : LaurentSeries ℝ :=
    ⟨fun n ↦ (f.coeff n).im, f.isPWO_support'.mono fun _ hn h0 ↦ hn (by simp [h0])⟩
  let e : (LaurentSeries ℝ × LaurentSeries ℝ) ≃ₗ[LaurentSeries ℝ] LaurentSeries ℂ := {
    toFun := fun p ↦ laurentSeriesRealToComplex p.1 +
      HahnSeries.C Complex.I * laurentSeriesRealToComplex p.2
    invFun := fun f ↦ (reS f, imS f)
    map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring
    map_smul' := fun r p ↦ by
      change laurentSeriesRealToComplex (r * p.1) +
          HahnSeries.C Complex.I * laurentSeriesRealToComplex (r * p.2) =
        laurentSeriesRealToComplex r * (laurentSeriesRealToComplex p.1 +
          HahnSeries.C Complex.I * laurentSeriesRealToComplex p.2)
      rw [map_mul, map_mul]; ring
    left_inv := fun p ↦ Prod.ext
      (by ext n; change ((laurentSeriesRealToComplex p.1 +
            HahnSeries.C Complex.I * laurentSeriesRealToComplex p.2).coeff n).re = p.1.coeff n
          rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            laurentSeriesRealToComplex_coeff, laurentSeriesRealToComplex_coeff]; simp)
      (by ext n; change ((laurentSeriesRealToComplex p.1 +
            HahnSeries.C Complex.I * laurentSeriesRealToComplex p.2).coeff n).im = p.2.coeff n
          rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            laurentSeriesRealToComplex_coeff, laurentSeriesRealToComplex_coeff]; simp)
    right_inv := fun f ↦ by
      ext n; rw [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
        laurentSeriesRealToComplex_coeff, laurentSeriesRealToComplex_coeff]
      exact Complex.ext (by simp [reS, imS]) (by simp [reS, imS]) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]
private lemma mem_integer_laurentSeries_iff (k : Type u) [Field k] (f : LaurentSeries k) :
    (letI := laurentSeriesValuativeRel k; f ∈ 𝒪[LaurentSeries k]) ↔
      ∀ n : ℤ, n < 0 → f.coeff n = 0 := by
  let w := laurentSeriesValuativeRel k; let vw : Valuation (LaurentSeries k) ℤᵐ⁰ := Valued.v
  have hvle : w.vle f 1 ↔ vw f ≤ vw 1 := by
    let := w; have := laurentSeriesValuation_compatible k; exact Valuation.vle_iff_le (v := vw)
  rw [mem_integer_iff_vle_one w f, hvle, map_one, ← WithZero.exp_zero,
    show (0 : ℤ) = -(0 : ℤ) from rfl]; exact LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k
private lemma laurentSeriesRealToComplex_mem_integer_iff (f : LaurentSeries ℝ) :
    (letI := laurentSeriesValuativeRel ℂ; laurentSeriesRealToComplex f ∈ 𝒪[LaurentSeries ℂ]) ↔
      (letI := laurentSeriesValuativeRel ℝ; f ∈ 𝒪[LaurentSeries ℝ]) := by
  rw [mem_integer_laurentSeries_iff ℂ, mem_integer_laurentSeries_iff ℝ]
  exact forall₂_congr fun n _ ↦ by rw [laurentSeriesRealToComplex_coeff, Complex.ofReal_eq_zero]
/-- `ℂ((t)) / ℝ((t))` is a valuative extension for the `t`-adic valuations. -/
theorem valuativeExtension_laurentSeries_real_complex :
    letI := laurentSeriesRealComplexAlgebra
    letI := laurentSeriesValuativeRel ℝ; letI := laurentSeriesValuativeRel ℂ
    ValuativeExtension (LaurentSeries ℝ) (LaurentSeries ℂ) := by
  let := laurentSeriesRealComplexAlgebra; let := laurentSeriesValuativeRel ℝ
  let := laurentSeriesValuativeRel ℂ; refine ⟨fun f g ↦ ?_⟩
  by_cases hg : g = 0
  · subst hg; change (laurentSeriesValuativeRel ℂ).vle _ (laurentSeriesRealToComplex 0) ↔ _
    rw [map_zero, @vle_zero_iff _ _ (laurentSeriesValuativeRel ℂ),
      @vle_zero_iff _ _ (laurentSeriesValuativeRel ℝ), map_eq_zero]
  · change (laurentSeriesValuativeRel ℂ).vle (laurentSeriesRealToComplex f)
      (laurentSeriesRealToComplex g) ↔ (laurentSeriesValuativeRel ℝ).vle f g
    rw [← @div_vle_one_iff _ _ (laurentSeriesValuativeRel ℂ) _ _ ((map_ne_zero _).mpr hg),
      ← @div_vle_one_iff _ _ (laurentSeriesValuativeRel ℝ) _ _ hg, ← map_div₀,
      ← mem_integer_iff_vle_one (laurentSeriesValuativeRel ℂ),
      ← mem_integer_iff_vle_one (laurentSeriesValuativeRel ℝ)]
    exact laurentSeriesRealToComplex_mem_integer_iff (f / g)

/-! ### 2. Private transfer and composite-valuation helpers -/
private lemma not_isTrivial_laurentSeries (k : Type u) [Field k] :
    ¬ IsTrivial (laurentSeriesValuativeRel k) := fun h ↦ by
  let := laurentSeriesValuativeRel k
  have h0 := (mem_integer_laurentSeries_iff k (HahnSeries.single (-1 : ℤ) (1 : k))).mp
    ((isTrivial_iff_integer_eq_top _).mp h ▸ trivial) (-1) (by decide)
  simp at h0

private lemma isSphericallyComplete_comap_ringEquiv {K M : Type u} [Field K] [Field M]
    [ValuativeRel M] (e : K ≃+* M) (hsc : IsSphericallyComplete (K := M)) :
    letI : ValuativeRel K := ValuativeRel.comap e.toRingHom
    IsSphericallyComplete (K := K) := by
  let : ValuativeRel K := ValuativeRel.comap e.toRingHom; intro c γ _ hnest
  have hmem (x y r : K) : x ∈ closedBall y r ↔ e x ∈ closedBall (e y) (e r) := by
    change x - y ≤ᵥ r ↔ e x - e y ≤ᵥ e r; rw [← map_sub]; exact ValuativeRel.comap_vle_iff _
  have hsub {i j} (h : closedBall (c i) (γ i) ⊆ closedBall (c j) (γ j)) :
      closedBall (e (c i)) (e (γ i)) ⊆ closedBall (e (c j)) (e (γ j)) := fun z hz ↦ by
    have h1 := (hmem _ _ _).mp (h ((hmem _ _ _).mpr (by rwa [e.apply_symm_apply])))
    rwa [e.apply_symm_apply] at h1
  obtain ⟨y, hy⟩ := hsc (fun i ↦ e (c (e.symm i))) (fun i ↦ e (γ (e.symm i)))
    (fun i ↦ ⟨e (c (e.symm i)), by rw [mem_closedBall, sub_self]; exact zero_vle _⟩)
    (fun i j ↦ (hnest (e.symm i) (e.symm j)).imp hsub hsub)
  refine ⟨e.symm y, Set.mem_iInter.mpr fun i ↦ (hmem _ _ _).mpr ?_⟩
  rw [e.apply_symm_apply]; simpa only [e.symm_apply_apply] using Set.mem_iInter.mp hy (e i)

private lemma isHenselian_of_comap_ringEquiv {K M : Type u} [Field K] [Field M] [ValuativeRel M]
    (e : K ≃+* M) (hH : @IsHenselian K _ (ValuativeRel.comap e.toRingHom)) : IsHenselian M := by
  let vK : ValuativeRel K := ValuativeRel.comap e.toRingHom; let := vK
  have hmem (x : K) : x ∈ 𝒪[K] ↔ e x ∈ 𝒪[M] := by
    rw [mem_integer_iff_vle_one vK x, mem_integer_iff_vle_one _ (e x), ← map_one e]
    exact ValuativeRel.comap_vle_iff e.toRingHom
  let φ : 𝒪[K] ≃+* 𝒪[M] := {
    toFun := fun x ↦ ⟨e x.1, (hmem x.1).mp x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, (hmem _).mpr (by simp)⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_mul' := fun _ _ ↦ Subtype.ext (map_mul e _ _)
    map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _) }
  have hmax (x : 𝒪[K]) :
      φ x ∈ IsLocalRing.maximalIdeal 𝒪[M] ↔ x ∈ IsLocalRing.maximalIdeal 𝒪[K] := by
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      mem_nonunits_iff]
    exact not_congr ⟨fun hu ↦ by simpa using hu.map φ.symm.toRingHom, fun hu ↦ hu.map φ.toRingHom⟩
  have heval (p : Polynomial 𝒪[M]) (x : 𝒪[M]) :
      (p.map φ.symm.toRingHom).eval (φ.symm x) = φ.symm (p.eval x) := Polynomial.induction_on' p
    (fun _ _ hp hq ↦ by simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq])
    (fun _ _ ↦ by simp)
  refine ⟨⟨fun f hf a ha hu ↦ ?_⟩⟩; have : HenselianLocalRing 𝒪[K] := hH.henselianLocalRing
  obtain ⟨b, hb, hba⟩ := HenselianLocalRing.is_henselian (f.map φ.symm.toRingHom) (hf.map _)
    (φ.symm a) (by rw [heval, ← hmax, φ.apply_symm_apply]; exact ha)
    (by rw [Polynomial.derivative_map, heval]; exact hu.map φ.symm.toRingHom)
  exact ⟨φ b, φ.symm.injective (by rw [map_zero, ← heval, φ.symm_apply_apply]; exact hb.eq_zero),
    by rw [show φ b - a = φ (b - φ.symm a) by rw [map_sub, φ.apply_symm_apply]]
       exact (hmax _).mpr hba⟩

private lemma composeValuativeRel_residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) :
    composeValuativeRel w (residueValuativeRelOfIsCoarsening v w h) = v := by
  refine isCoarsening_antisymm ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
    ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
  · obtain ⟨hxw, hres⟩ := (composeValuativeRel_vle_one_iff w _ x).mp hx
    obtain ⟨y, hyv, hyx⟩ := (mem_integer_ofValuationSubring_iff _ _).mp hres
    have hsub_v : @valuation K _ v (x - y.1) < 1 := by
      let := v; rw [← map_one (valuation K)]
      refine valuation_lt_of_coarsening_lt h (by
        let := w; rw [map_one]; exact (mem_maximalIdeal_iff_valuation_lt_one (⟨x, hxw⟩ - y)).mp
          ((IsLocalRing.residue_eq_zero_iff _).mp (by rw [map_sub, hyx, sub_self])))
    let := v; exact (mem_integer_iff_vle_one v x).mp ((show y.1 + (x - y.1) = x by ring) ▸
      𝒪[K].add_mem hyv (mem_integer_iff_valuation_le_one.mpr hsub_v.le))
  · have hxv : x ∈ (@valuation K _ v).integer := (mem_integer_iff_vle_one v x).mpr hx
    have hxw : x ∈ (@valuation K _ w).integer := (isCoarsening_iff_integer_le v w).mp h hxv
    exact (composeValuativeRel_vle_one_iff w _ x).mpr
      ⟨hxw, (mem_integer_ofValuationSubring_iff _ _).mpr ⟨⟨x, hxw⟩, hxv, rfl⟩⟩

private lemma inv_mem_laurentSeries_of_coeff_zero_ne_zero (k : Type u) [Field k]
    {u : LaurentSeries k}
    (hu : letI := laurentSeriesValuativeRel k; u ∈ 𝒪[LaurentSeries k]) (hu0 : u.coeff 0 ≠ 0) :
    u ≠ 0 ∧ (letI := laurentSeriesValuativeRel k; u⁻¹ ∈ 𝒪[LaurentSeries k]) ∧
      (u⁻¹).coeff 0 = (u.coeff 0)⁻¹ := by
  have hne : u ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hu0; let := laurentSeriesValuativeRel k
  have hval1 : valuation (LaurentSeries k) u = 1 :=
    le_antisymm (mem_integer_iff_valuation_le_one.mp hu) (le_of_not_gt fun hlt ↦
      hu0 ((mem_maximalIdeal_laurentSeries_iff k ⟨u, hu⟩).mp
        ((mem_maximalIdeal_iff_valuation_lt_one ⟨u, hu⟩).mpr hlt)))
  have hinv : u⁻¹ ∈ 𝒪[LaurentSeries k] :=
    mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, hval1, inv_one])
  have hmul : u.coeff 0 * (u⁻¹).coeff 0 = 1 := by
    have h1 := congrArg (laurentSeriesConstCoeffHom k)
      (show (⟨u, hu⟩ : 𝒪[LaurentSeries k]) * ⟨u⁻¹, hinv⟩ = 1 from
        Subtype.ext (mul_inv_cancel₀ hne))
    rw [map_mul, map_one] at h1; exact h1
  exact ⟨hne, hinv, eq_inv_of_mul_eq_one_right hmul⟩

lemma mem_composeLaurent_iff (k : Type u) [Field k] (v : ValuativeRel k) (f : LaurentSeries k) :
    (composeValuativeRel (laurentSeriesValuativeRel k)
      (@ValuativeRel.comap _ k _ _ v (laurentSeriesResidueEquiv k).toRingHom)).vle f 1 ↔
      (letI := laurentSeriesValuativeRel k; f ∈ 𝒪[LaurentSeries k]) ∧ v.vle (f.coeff 0) 1 := by
  let vbar := @ValuativeRel.comap _ k _ _ v (laurentSeriesResidueEquiv k).toRingHom
  rw [composeValuativeRel_vle_one_iff]
  refine ⟨fun ⟨hf, hres⟩ ↦ ⟨hf, ?_⟩, fun ⟨hf, h0⟩ ↦ ⟨hf, (mem_integer_iff_vle_one vbar _).mpr ?_⟩⟩
  · have hv := (@ValuativeRel.comap_vle_iff _ k _ _ v (laurentSeriesResidueEquiv k).toRingHom).mp
      ((mem_integer_iff_vle_one vbar _).mp hres)
    change v.vle (laurentSeriesResidueEquiv k _) (laurentSeriesResidueEquiv k 1) at hv
    rwa [laurentSeriesResidueEquiv_apply_residue, map_one] at hv
  · rw [@ValuativeRel.comap_vle_iff _ k _ _ v (laurentSeriesResidueEquiv k).toRingHom]
    change v.vle (laurentSeriesResidueEquiv k _) (laurentSeriesResidueEquiv k 1)
    rwa [laurentSeriesResidueEquiv_apply_residue, map_one]

/-! ### 3. General composite builder from a valuation on `ℂ` -/
/-- The composite valuation `v' ∘ vℂ` on `ℂ((t))`. -/
@[instance_reducible]
noncomputable def laurentSeriesCompositeValuativeRel (vℂ : ValuativeRel ℂ) :
    ValuativeRel (LaurentSeries ℂ) := composeValuativeRel (laurentSeriesValuativeRel ℂ)
  (@ValuativeRel.comap _ ℂ _ _ vℂ (laurentSeriesResidueEquiv ℂ).toRingHom)

/-- Canonical residue-field isomorphism `𝓀[ℂ((t))] ≃+* 𝓀[ℂ]` for `v' ∘ vℂ`. -/
noncomputable def laurentSeriesCompositeResidueEquiv (vℂ : ValuativeRel ℂ) :
    (letI := laurentSeriesCompositeValuativeRel vℂ; 𝓀[LaurentSeries ℂ]) ≃+*
      (letI := vℂ; 𝓀[ℂ]) := by
  let vL := laurentSeriesCompositeValuativeRel vℂ; let := vL; let Rvℂ := (@valuation ℂ _ vℂ).integer
  have hmem (x : 𝒪[LaurentSeries ℂ]) :
      x.1 ∈ (@valuation (LaurentSeries ℂ) _ (laurentSeriesValuativeRel ℂ)).integer ∧
        x.1.coeff 0 ∈ Rvℂ := by
    obtain ⟨hw, h0⟩ := (mem_composeLaurent_iff ℂ vℂ x.1).mp
      ((mem_integer_iff_vle_one vL x.1).mp x.2)
    exact ⟨hw, (mem_integer_iff_vle_one vℂ _).mpr h0⟩
  let ψ : 𝒪[LaurentSeries ℂ] →+* IsLocalRing.ResidueField Rvℂ := {
    toFun := fun x ↦ IsLocalRing.residue Rvℂ ⟨x.1.coeff 0, (hmem x).2⟩
    map_one' := by rw [← map_one (IsLocalRing.residue Rvℂ)]; congr 1; exact Subtype.ext (by simp)
    map_zero' := map_zero (IsLocalRing.residue Rvℂ)
    map_add' := fun x y ↦
      map_add (IsLocalRing.residue Rvℂ) ⟨x.1.coeff 0, (hmem x).2⟩ ⟨y.1.coeff 0, (hmem y).2⟩
    map_mul' := fun x y ↦ by
      rw [← map_mul]; congr 1; exact Subtype.ext
        (map_mul (laurentSeriesConstCoeffHom ℂ) ⟨x.1, (hmem x).1⟩ ⟨y.1, (hmem y).1⟩) }
  have hker : ∀ x ∈ IsLocalRing.maximalIdeal 𝒪[LaurentSeries ℂ], ψ x = 0 := fun x hx ↦ by
    by_contra hne; have hx0_ne : x.1.coeff 0 ≠ 0 := fun h0 ↦ hne (by
      change IsLocalRing.residue Rvℂ ⟨x.1.coeff 0, (hmem x).2⟩ = 0
      rw [← map_zero (IsLocalRing.residue Rvℂ)]; congr 1; exact Subtype.ext h0)
    have hv0_1 : @valuation ℂ _ vℂ (x.1.coeff 0) = 1 := by
      let := vℂ; exact le_antisymm (mem_integer_iff_valuation_le_one.mp (hmem x).2)
        (le_of_not_gt fun hlt ↦ hne ((IsLocalRing.residue_eq_zero_iff _).mpr
          ((mem_maximalIdeal_iff_valuation_lt_one ⟨x.1.coeff 0, (hmem x).2⟩).mpr hlt)))
    obtain ⟨hxne, hinv_w, hinv_0⟩ := inv_mem_laurentSeries_of_coeff_zero_ne_zero ℂ (hmem x).1 hx0_ne
    have hinv_vL : vL.vle x.1⁻¹ 1 := (mem_composeLaurent_iff ℂ vℂ x.1⁻¹).mpr ⟨hinv_w, by
      rw [hinv_0]; let := vℂ; exact (mem_integer_iff_vle_one vℂ _).mp
        (mem_integer_iff_valuation_le_one.mpr (by rw [map_inv₀, hv0_1, inv_one]))⟩
    have h1x : vL.vle 1 x.1 := (@div_vle_one_iff _ _ vL 1 x.1 hxne).mp (by rwa [one_div])
    exact not_lt_of_ge (by simpa using (valuation (LaurentSeries ℂ)).vle_iff_le.mp h1x)
      ((mem_maximalIdeal_iff_valuation_lt_one x).mp hx)
  let φ : 𝓀[LaurentSeries ℂ] →+* IsLocalRing.ResidueField Rvℂ :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal 𝒪[LaurentSeries ℂ]) ψ hker
  refine RingEquiv.ofBijective φ ⟨φ.injective, fun r ↦ ?_⟩
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective r
  have hcL : (HahnSeries.C c.1 : LaurentSeries ℂ) ∈ 𝒪[LaurentSeries ℂ] :=
    (mem_integer_iff_vle_one vL _).mpr ((mem_composeLaurent_iff ℂ vℂ _).mpr
      ⟨laurentSeries_C_mem_integer ℂ c.1,
        by simpa [HahnSeries.C_apply] using (mem_integer_iff_vle_one vℂ c.1).mp c.2⟩)
  refine ⟨IsLocalRing.residue 𝒪[LaurentSeries ℂ] ⟨HahnSeries.C c.1, hcL⟩, ?_⟩
  change IsLocalRing.residue Rvℂ ⟨(HahnSeries.C c.1 : LaurentSeries ℂ).coeff 0, _⟩ = _
  congr 1; exact Subtype.ext (by simp [HahnSeries.C_apply])

lemma laurentSeriesCompositeResidueEquiv_apply_residue (vℂ : ValuativeRel ℂ)
    (x : letI := laurentSeriesCompositeValuativeRel vℂ; 𝒪[LaurentSeries ℂ]) :
    letI := laurentSeriesCompositeValuativeRel vℂ
    laurentSeriesCompositeResidueEquiv vℂ (IsLocalRing.residue 𝒪[LaurentSeries ℂ] x) =
      IsLocalRing.residue (@valuation ℂ _ vℂ).integer
        ⟨x.1.coeff 0, (mem_integer_iff_vle_one vℂ _).mpr ((mem_composeLaurent_iff ℂ vℂ x.1).mp
          ((mem_integer_iff_vle_one (laurentSeriesCompositeValuativeRel vℂ) x.1).mp x.2)).2⟩ := rfl

private lemma henselianPart_eq_laurentSeries_real (vK : ValuativeRel (LaurentSeries ℝ))
    (hcoarsHP : (henselianPart vK).IsCoarsening (laurentSeriesValuativeRel ℝ)) :
    henselianPart vK = laurentSeriesValuativeRel ℝ := by
  let u := henselianPart vK; let w := laurentSeriesValuativeRel ℝ; let := w
  let r := residueValuativeRelOfIsCoarsening u w hcoarsHP
  have hr_h : @IsHenselian 𝓀[LaurentSeries ℝ] _ r :=
    isHenselian_residue_of_isHenselian_composeValuativeRel w r
      (by rw [composeValuativeRel_residueValuativeRelOfIsCoarsening hcoarsHP]
          exact isHenselian_henselianPart vK)
  let rℝ : ValuativeRel ℝ :=
    @ValuativeRel.comap ℝ _ _ _ r (laurentSeriesResidueEquiv ℝ).symm.toRingHom
  have hr_eq : @ValuativeRel.comap _ ℝ _ _ rℝ (laurentSeriesResidueEquiv ℝ).toRingHom = r :=
    isCoarsening_antisymm (fun x y h ↦ by
      rw [@ValuativeRel.comap_vle_iff _ ℝ _ _ rℝ (laurentSeriesResidueEquiv ℝ).toRingHom,
        @ValuativeRel.comap_vle_iff ℝ _ _ _ r (laurentSeriesResidueEquiv ℝ).symm.toRingHom] at h
      simpa using h) (fun x y h ↦ by
      rw [@ValuativeRel.comap_vle_iff _ ℝ _ _ rℝ (laurentSeriesResidueEquiv ℝ).toRingHom,
        @ValuativeRel.comap_vle_iff ℝ _ _ _ r (laurentSeriesResidueEquiv ℝ).symm.toRingHom]
      simpa using h)
  have hrℝ_triv : IsTrivial rℝ := @isTrivial_of_isHenselian_real rℝ
    (@isHenselian_of_comap_ringEquiv _ ℝ _ _ rℝ (laurentSeriesResidueEquiv ℝ) (hr_eq ▸ hr_h))
  refine isCoarsening_antisymm hcoarsHP ((isCoarsening_iff_vle_one w u).mpr fun x hx ↦ ?_)
  have hu_eq : u = composeValuativeRel w r :=
    (composeValuativeRel_residueValuativeRelOfIsCoarsening hcoarsHP).symm
  change u.vle x 1; rw [hu_eq, composeValuativeRel_vle_one_iff]
  refine ⟨(mem_integer_iff_vle_one w x).mpr hx, (mem_integer_iff_vle_one r _).mpr ?_⟩
  rw [← hr_eq, @ValuativeRel.comap_vle_iff _ ℝ _ _ rℝ (laurentSeriesResidueEquiv ℝ).toRingHom]
  change rℝ.vle _ (laurentSeriesResidueEquiv ℝ 1); rw [map_one]
  exact (mem_integer_iff_vle_one rℝ _).mp ((isTrivial_iff_integer_eq_top rℝ).mp hrℝ_triv ▸ trivial)

/-- General composite builder (Kuhlmann, §14.14, Examples 14.50). -/
theorem example14_50_composite_of_complex (vℂ : ValuativeRel ℂ) (hmaxℂ : @IsMaximalField ℂ _ vℂ)
    (hnhℝ : ¬ @IsHenselian ℝ _ (@ValuativeRel.comap ℝ ℂ _ _ vℂ (algebraMap ℝ ℂ)))
    (himmℝℂ : letI := vℂ; letI : ValuativeRel ℝ := ValuativeRel.comap (algebraMap ℝ ℂ)
      haveI : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      IsImmediate ℝ ℂ) :
    letI := laurentSeriesRealComplexAlgebra
    letI : ValuativeRel (LaurentSeries ℂ) := laurentSeriesCompositeValuativeRel vℂ
    letI : ValuativeRel (LaurentSeries ℝ) := ValuativeRel.comap laurentSeriesRealToComplex
    haveI : ValuativeExtension (LaurentSeries ℝ) (LaurentSeries ℂ) :=
      ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff laurentSeriesRealToComplex).symm⟩
    ¬ IsTrivial (laurentSeriesCompositeValuativeRel vℂ) ∧ IsMaximalField (LaurentSeries ℂ) ∧
    ¬ IsHenselian (LaurentSeries ℝ) ∧
    ¬ IsTrivial (henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ))) ∧
    henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ)) = laurentSeriesValuativeRel ℝ ∧
    Module.finrank (LaurentSeries ℝ) (LaurentSeries ℂ) = 2 ∧
    IsImmediate (LaurentSeries ℝ) (LaurentSeries ℂ) := by
  let := laurentSeriesRealComplexAlgebra; let vL := laurentSeriesCompositeValuativeRel vℂ
  let vℝ : ValuativeRel ℝ := @ValuativeRel.comap ℝ ℂ _ _ vℂ (algebraMap ℝ ℂ)
  let vℂbar := @ValuativeRel.comap _ ℂ _ _ vℂ (laurentSeriesResidueEquiv ℂ).toRingHom
  let vℝbar := @ValuativeRel.comap _ ℝ _ _ vℝ (laurentSeriesResidueEquiv ℝ).toRingHom
  let vK : ValuativeRel (LaurentSeries ℝ) :=
    @ValuativeRel.comap _ _ _ _ vL laurentSeriesRealToComplex
  let := vL; let := vK
  have : ValuativeExtension (LaurentSeries ℝ) (LaurentSeries ℂ) :=
    ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff laurentSeriesRealToComplex).symm⟩
  have hvK_eq : vK = composeValuativeRel (laurentSeriesValuativeRel ℝ) vℝbar := by
    have hiff (f : LaurentSeries ℝ) :
        vK.vle f 1 ↔ (composeValuativeRel (laurentSeriesValuativeRel ℝ) vℝbar).vle f 1 := by
      rw [mem_composeLaurent_iff ℝ vℝ f,
        show vK.vle f 1 ↔ vL.vle (laurentSeriesRealToComplex f) 1 by
          rw [@ValuativeRel.comap_vle_iff _ _ _ _ vL laurentSeriesRealToComplex, map_one]]
      refine (mem_composeLaurent_iff ℂ vℂ (laurentSeriesRealToComplex f)).trans ?_
      rw [laurentSeriesRealToComplex_mem_integer_iff f, laurentSeriesRealToComplex_coeff]
      exact and_congr_right fun _ ↦
        (@ValuativeRel.comap_vle_iff ℝ ℂ _ _ vℂ (algebraMap ℝ ℂ) (f.coeff 0) 1).symm
    exact isCoarsening_antisymm ((isCoarsening_iff_vle_one _ _).mpr fun f h ↦ (hiff f).mp h)
      ((isCoarsening_iff_vle_one _ _).mpr fun f h ↦ (hiff f).mpr h)
  have hntL : ¬ IsTrivial vL := fun htriv ↦ not_isTrivial_laurentSeries ℂ
    ((isTrivial_iff_integer_eq_top _).mpr (eq_top_iff.mpr (((isTrivial_iff_integer_eq_top vL).mp
      htriv) ▸ (isCoarsening_iff_integer_le vL (laurentSeriesValuativeRel ℂ)).mp
        (isCoarsening_composeValuativeRel _ _))))
  have hmaxL : @IsMaximalField (LaurentSeries ℂ) _ vL :=
    (isSphericallyComplete_composeValuativeRel_laurentSeries ℂ vℂbar
      (@isSphericallyComplete_comap_ringEquiv _ ℂ _ _ vℂ (laurentSeriesResidueEquiv ℂ)
        hmaxℂ.isSphericallyComplete)).isMaximalField
  have hnhK : ¬ @IsHenselian (LaurentSeries ℝ) _ vK := fun hH ↦ hnhℝ <|
    @isHenselian_of_comap_ringEquiv _ ℝ _ _ vℝ (laurentSeriesResidueEquiv ℝ)
      (isHenselian_residue_of_isHenselian_composeValuativeRel (laurentSeriesValuativeRel ℝ) vℝbar
        (hvK_eq ▸ hH))
  have ⟨hntHP, hcoarsHP⟩ := not_isTrivial_henselianPart_composeValuativeRel
    (laurentSeriesValuativeRel ℝ) (not_isTrivial_laurentSeries ℝ)
    (by let := laurentSeriesValuativeRel ℝ; exact (isMaximalField_laurentSeries ℝ).isHenselian)
    vℝbar; rw [← hvK_eq] at hntHP hcoarsHP
  have hHP_eq := henselianPart_eq_laurentSeries_real vK hcoarsHP
  have himmKL : IsImmediate (LaurentSeries ℝ) (LaurentSeries ℂ) := ⟨fun γ ↦ by
    obtain ⟨f, rfl⟩ := valuation_surjective (K := LaurentSeries ℂ) γ
    by_cases hf : f = 0; · exact ⟨0, by rw [hf, map_zero, map_zero]⟩
    let n := f.order; let tC : LaurentSeries ℂ := HahnSeries.single n 1
    let u : LaurentSeries ℂ := HahnSeries.single (-n) 1 * f
    have hu_w : u ∈ (@valuation (LaurentSeries ℂ) _ (laurentSeriesValuativeRel ℂ)).integer :=
      (mem_integer_laurentSeries_iff ℂ u).mpr fun m hm ↦ by
        dsimp only [u]; rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    have hc0 : u.coeff 0 ≠ 0 := by
      dsimp only [u]; rw [HahnSeries.coeff_single_mul, one_mul, zero_sub, neg_neg]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hf
    have htu : tC * u = f := by
      dsimp only [tC, u]; rw [← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
        mul_one, HahnSeries.single_zero_one, one_mul]
    have hrc : ∃ r : ℝ, r ≠ 0 ∧ vℂ.vle (u.coeff 0 / (r : ℂ)) 1 ∧
        vℂ.vle ((r : ℂ) / u.coeff 0) 1 := by
      let := vℂ; let := vℝ
      have : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      obtain ⟨γR, hγR⟩ := himmℝℂ.1 (valuation ℂ (u.coeff 0))
      obtain ⟨r, rfl⟩ := valuation_surjective (K := ℝ) γR
      rw [mapValueGroupWithZero_valuation] at hγR
      have hr0 : r ≠ 0 := fun h0 ↦
        (Valuation.ne_zero_iff (valuation ℂ)).mpr hc0 (by rw [← hγR, h0, map_zero, map_zero])
      exact ⟨r, hr0, (@div_vle_one_iff ℂ _ vℂ _ _ (Complex.ofReal_ne_zero.mpr hr0)).mpr
        ((valuation ℂ).vle_iff_le.mpr hγR.ge),
        (@div_vle_one_iff ℂ _ vℂ _ _ hc0).mpr ((valuation ℂ).vle_iff_le.mpr hγR.le)⟩
    obtain ⟨r, hr0, hcr, hrc'⟩ := hrc
    let g : LaurentSeries ℝ := HahnSeries.single n 1 * HahnSeries.C r
    have hgC : laurentSeriesRealToComplex g = tC * HahnSeries.C (r : ℂ) := by
      rw [show g = HahnSeries.single n 1 * HahnSeries.C r from rfl, map_mul]; congr 1
      · ext m; rw [laurentSeriesRealToComplex_coeff]; by_cases h : m = n <;> simp [tC, h]
      · ext m; rw [laurentSeriesRealToComplex_coeff]
        by_cases h : m = 0 <;> simp [HahnSeries.C_apply, h]
    have htC0 : tC ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
    have hrC0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
    have hle1 : vL.vle f (laurentSeriesRealToComplex g) := by
      refine (@div_vle_one_iff _ _ vL _ _
        (by rw [hgC]; exact mul_ne_zero htC0 (HahnSeries.C_ne_zero hrC0))).mp ?_
      rw [← htu, hgC, mul_div_mul_left _ _ htC0, div_eq_mul_inv,
        show (HahnSeries.C (r : ℂ) : LaurentSeries ℂ)⁻¹ = HahnSeries.C (r : ℂ)⁻¹ from
          inv_eq_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hrC0, map_one])]
      refine (mem_composeLaurent_iff ℂ vℂ _).mpr ?_
      exact ⟨(mem_integer_laurentSeries_iff ℂ _).mpr fun m hm ↦ by
          rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero,
            (mem_integer_laurentSeries_iff ℂ u).mp hu_w m hm, zero_mul],
        by rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, ← div_eq_mul_inv]; exact hcr⟩
    obtain ⟨_, huinv_w, huinv_0⟩ := inv_mem_laurentSeries_of_coeff_zero_ne_zero ℂ hu_w hc0
    have hle2 : vL.vle (laurentSeriesRealToComplex g) f := by
      refine (@div_vle_one_iff _ _ vL _ _ hf).mp ?_
      rw [← htu, hgC, mul_div_mul_left _ _ htC0, div_eq_mul_inv]
      refine (mem_composeLaurent_iff ℂ vℂ _).mpr ?_
      exact ⟨(mem_integer_laurentSeries_iff ℂ _).mpr fun m hm ↦ by
          rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul,
            (mem_integer_laurentSeries_iff ℂ u⁻¹).mp huinv_w m hm, mul_zero],
        by rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul, huinv_0, ← div_eq_mul_inv]
           exact hrc'⟩
    refine ⟨valuation (LaurentSeries ℝ) g, ?_⟩; rw [mapValueGroupWithZero_valuation]
    exact le_antisymm ((valuation (LaurentSeries ℂ)).vle_iff_le.mp hle2)
      ((valuation (LaurentSeries ℂ)).vle_iff_le.mp hle1), fun ζ ↦ by
    let eRes := laurentSeriesCompositeResidueEquiv vℂ
    let Rvℝ := (@valuation ℝ _ vℝ).integer; let Rvℂ := (@valuation ℂ _ vℂ).integer
    have hlift : ∃ r : Rvℝ, ∃ hrC : (r.1 : ℂ) ∈ Rvℂ,
        IsLocalRing.residue Rvℂ ⟨(r.1 : ℂ), hrC⟩ = eRes ζ := by
      let := vℂ; let := vℝ
      have : ValuativeExtension ℝ ℂ :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff (algebraMap ℝ ℂ)).symm⟩
      obtain ⟨rbar, hrbar⟩ := himmℝℂ.2 (eRes ζ)
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective rbar
      rw [IsLocalRing.ResidueField.algebraMap_residue] at hrbar
      exact ⟨r, (algebraMap 𝒪[ℝ] 𝒪[ℂ] r).2, hrbar⟩
    obtain ⟨r, _, hr_eq⟩ := hlift
    have hgK : (HahnSeries.C r.1 : LaurentSeries ℝ) ∈ 𝒪[LaurentSeries ℝ] := by
      rw [mem_integer_iff_vle_one vK, hvK_eq, mem_composeLaurent_iff ℝ vℝ]
      exact ⟨laurentSeries_C_mem_integer ℝ r.1,
        by simpa [HahnSeries.C_apply] using (mem_integer_iff_vle_one vℝ r.1).mp r.2⟩
    refine ⟨IsLocalRing.residue 𝒪[LaurentSeries ℝ] ⟨HahnSeries.C r.1, hgK⟩, eRes.injective ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue,
      laurentSeriesCompositeResidueEquiv_apply_residue]
    refine Eq.trans ?_ hr_eq; congr 1; exact Subtype.ext (by
      change (laurentSeriesRealToComplex (HahnSeries.C r.1)).coeff 0 = (r.1 : ℂ)
      rw [laurentSeriesRealToComplex_coeff]; simp [HahnSeries.C_apply])⟩
  exact ⟨hntL, hmaxL, hnhK, hntHP, hHP_eq, finrank_laurentSeries_real_complex, himmKL⟩

/-! ### 4. Main theorems: composite Examples 14.50 in residue char 0 and mixed char `p` -/
/-- **Kuhlmann, §14.14, Examples 14.50** (composite, residue char `0`): maximal `v` on `ℂ((t))`
with immediate degree-2 `ℂ((t))|ℝ((t))`, non-henselian `ℝ((t))`, henselian part `t`-adic. -/
theorem example14_50_composite_charZero :
    letI := laurentSeriesRealComplexAlgebra; ∃ v : ValuativeRel (LaurentSeries ℂ),
      letI : ValuativeRel (LaurentSeries ℂ) := v
      letI : ValuativeRel (LaurentSeries ℝ) := ValuativeRel.comap laurentSeriesRealToComplex
      haveI : ValuativeExtension (LaurentSeries ℝ) (LaurentSeries ℂ) :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff laurentSeriesRealToComplex).symm⟩
      ¬ IsTrivial v ∧ IsMaximalField (LaurentSeries ℂ) ∧ CharZero 𝓀[LaurentSeries ℂ] ∧
      ¬ IsHenselian (LaurentSeries ℝ) ∧
      ¬ IsTrivial (henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ))) ∧
      henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ)) = laurentSeriesValuativeRel ℝ ∧
      Module.finrank (LaurentSeries ℝ) (LaurentSeries ℂ) = 2 ∧
      IsImmediate (LaurentSeries ℝ) (LaurentSeries ℂ) := by
  obtain ⟨vℂ, _, hmaxℂ, hcharℂ, _, hnhℝ, _, himmℝℂ⟩ := example14_50_complex_charZero
  obtain ⟨hntL, hmaxL, hnhK, hntHP, hHP_eq, hdeg, himmKL⟩ :=
    example14_50_composite_of_complex vℂ hmaxℂ hnhℝ himmℝℂ
  let eRes := laurentSeriesCompositeResidueEquiv vℂ
  have hcharL : letI := laurentSeriesCompositeValuativeRel vℂ; CharZero 𝓀[LaurentSeries ℂ] :=
    ⟨fun m n h ↦ hcharℂ.cast_injective (by simpa only [map_natCast] using congrArg eRes h)⟩
  exact ⟨laurentSeriesCompositeValuativeRel vℂ, hntL, hmaxL, hcharL, hnhK, hntHP, hHP_eq,
    hdeg, himmKL⟩

/-- **Kuhlmann, §14.14, Examples 14.50** (composite, mixed char `p`): maximal `v` on `ℂ((t))`
with immediate degree-2 `ℂ((t))|ℝ((t))`, non-henselian `ℝ((t))`, henselian part `t`-adic. -/
theorem example14_50_composite_mixedChar (p : ℕ) [Fact p.Prime] :
    letI := laurentSeriesRealComplexAlgebra; ∃ v : ValuativeRel (LaurentSeries ℂ),
      letI : ValuativeRel (LaurentSeries ℂ) := v
      letI : ValuativeRel (LaurentSeries ℝ) := ValuativeRel.comap laurentSeriesRealToComplex
      haveI : ValuativeExtension (LaurentSeries ℝ) (LaurentSeries ℂ) :=
        ⟨fun _ _ ↦ (ValuativeRel.comap_vle_iff laurentSeriesRealToComplex).symm⟩
      ¬ IsTrivial v ∧ IsMaximalField (LaurentSeries ℂ) ∧ CharP 𝓀[LaurentSeries ℂ] p ∧
      ¬ IsHenselian (LaurentSeries ℝ) ∧
      ¬ IsTrivial (henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ))) ∧
      henselianPart (inferInstance : ValuativeRel (LaurentSeries ℝ)) = laurentSeriesValuativeRel ℝ ∧
      Module.finrank (LaurentSeries ℝ) (LaurentSeries ℂ) = 2 ∧
      IsImmediate (LaurentSeries ℝ) (LaurentSeries ℂ) := by
  obtain ⟨vℂ, _, hmaxℂ, hcharℂ, _, hnhℝ, _, himmℝℂ⟩ := example14_50_complex_mixedChar p
  obtain ⟨hntL, hmaxL, hnhK, hntHP, hHP_eq, hdeg, himmKL⟩ :=
    example14_50_composite_of_complex vℂ hmaxℂ hnhℝ himmℝℂ
  let eRes := laurentSeriesCompositeResidueEquiv vℂ
  have hcharL : letI := laurentSeriesCompositeValuativeRel vℂ; CharP 𝓀[LaurentSeries ℂ] p := by
    let := vℂ; have := hcharℂ
    exact ⟨fun n ↦ ⟨fun h ↦ (CharP.cast_eq_zero_iff 𝓀[ℂ] p n).mp
        (by simpa only [map_natCast, map_zero] using congrArg eRes h),
      fun h ↦ eRes.injective (by rw [map_natCast, map_zero,
        (CharP.cast_eq_zero_iff 𝓀[ℂ] p n).mpr h])⟩⟩
  exact ⟨laurentSeriesCompositeValuativeRel vℂ, hntL, hmaxL, hcharL, hnhK, hntHP, hHP_eq,
    hdeg, himmKL⟩
end ValuativeRel
