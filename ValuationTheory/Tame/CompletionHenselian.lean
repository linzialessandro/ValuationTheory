/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.CompletionBasic
public import ValuationTheory.Tame.Diameter

/-!
# Henselianity and separable closure in the completion
Formalization of Kuhlmann's *Valuation Theory*, §14.10, Theorem 14.37 (Warner, Theorem 32.19):
`isHenselian_completion`, `mem_range_of_isSeparable_of_mem_completion`,
`irreducible_map_completion_of_separable`, and `irreducible_minpoly_map_completion`.
-/

@[expose] public section
open UniformSpace Polynomial ValuativeExtension
open IsLocalRing (maximalIdeal residue residue_eq_zero_iff residue_ne_zero_iff_isUnit
  mem_maximalIdeal)
open scoped IntermediateField Polynomial Topology Uniformity ValuativeRel
universe u
namespace ValuativeRel
private def polyDiffQuot {R : Type*} [CommRing R] (f : R[X]) (x y : R) : R :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    f.coeff i * ∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j)
private theorem mul_polyDiffQuot {R : Type*} [CommRing R] (f : R[X]) (x y : R) :
    (x - y) * polyDiffQuot f x y = f.eval x - f.eval y := by
  have hpow : ∀ i : ℕ,
      (x - y) * ∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j) = x ^ i - y ^ i := fun i ↦ by
    induction i with | zero => simp | succ i ih =>
      rw [Finset.sum_range_succ]; simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hsum : ∑ j ∈ Finset.range i, x ^ j * y ^ (i - j) =
          y * ∑ j ∈ Finset.range i, x ^ j * y ^ (i - 1 - j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have := Finset.mem_range.mp hj; rw [show i - j = (i - 1 - j) + 1 by omega, pow_succ]; ring
      rw [hsum, mul_add, mul_left_comm, ih]; ring
  rw [polyDiffQuot, Finset.mul_sum, eval_eq_sum_range, eval_eq_sum_range,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, hpow i, mul_sub]
private theorem polyDiffQuot_self {R : Type*} [CommRing R] (f : R[X]) (x : R) :
    polyDiffQuot f x x = f.derivative.eval x := by
  rcases eq_or_ne f.natDegree 0 with h0 | hpos
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h0; simp [polyDiffQuot]
  · have hterm (i : ℕ) :
        ∑ j ∈ Finset.range i, x ^ j * x ^ (i - 1 - j) = (i : R) * x ^ (i - 1) := by
      have hc : ∀ j ∈ Finset.range i, x ^ j * x ^ (i - 1 - j) = x ^ (i - 1) := fun j hj ↦ by
        rw [← pow_add]; congr 1; have := Finset.mem_range.mp hj; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [polyDiffQuot]; simp_rw [hterm]
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero,
      eval_eq_sum_range' (natDegree_derivative_lt hpos)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.add_sub_cancel, coeff_derivative]; push_cast; ring
private theorem map_polyDiffQuot {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : R[X]) (x y : R) : φ (polyDiffQuot f x y) = ∑ i ∈ Finset.range (f.natDegree + 1),
      φ (f.coeff i) * ∑ j ∈ Finset.range i, φ x ^ j * φ y ^ (i - 1 - j) := by
  simp [polyDiffQuot, map_sum, map_mul, map_pow]
private theorem valuation_sum_le_of_forall {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (g : ι → F) {M : ValueGroupWithZero F}
    (hg : ∀ i ∈ s, valuation F (g i) ≤ M) : valuation F (∑ i ∈ s, g i) ≤ M := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Valuation.map_add_le_max' (valuation F) _ _).trans (max_le
      (hg a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
private theorem valuation_sum_lt_of_forall {F : Type*} [Field F] [ValuativeRel F] {ι : Type*}
    (s : Finset ι) (g : ι → F) {M : ValueGroupWithZero F} (hM : 0 < M)
    (hg : ∀ i ∈ s, valuation F (g i) < M) : valuation F (∑ i ∈ s, g i) < M := by
  classical
  induction s using Finset.induction_on with | empty => simpa using hM | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (Valuation.map_add_le_max' (valuation F) _ _).trans_lt
      (max_lt (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))
private theorem valuation_eq_one_of_isUnit {F : Type*} [Field F] [ValuativeRel F]
    {u : 𝒪[F]} (hu : IsUnit u) : valuation F (u : F) = 1 :=
  le_antisymm (mem_integer_iff_valuation_le_one.mp u.2) (le_of_not_gt fun hlt ↦
    (mem_maximalIdeal _).mp (by rwa [mem_maximalIdeal_iff_valuation_lt_one]) hu)
private theorem valuation_eval_lt_of_coeff_lt {K : Type u} [Field K] [ValuativeRel K]
    (h : (Completion K)[X]) {M : ValueGroupWithZero (Completion K)} (hM : 0 < M)
    (hcoeff : ∀ i : ℕ, valuation (Completion K) (h.coeff i) < M) (x : 𝒪[Completion K]) :
    valuation (Completion K) (h.eval (x : Completion K)) < M := by
  rw [eval_eq_sum_range]; refine valuation_sum_lt_of_forall _ _ hM fun i _ ↦ ?_
  rw [map_mul, map_pow]; have h0 : 0 ≤ valuation (Completion K) (h.coeff i) := zero_le
  exact ((mul_le_mul_of_nonneg_left
    (pow_le_one₀ zero_le (mem_integer_iff_valuation_le_one.mp x.2)) h0).trans_eq
    (mul_one _)).trans_lt (hcoeff i)

/-- If `(K, v)` is henselian, then `Completion K` is henselian (Kuhlmann, Theorem 14.37). -/
instance isHenselian_completion {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] :
    IsHenselian (Completion K) := by
  refine ⟨⟨fun f hf a₀ ha₀ hderiv ↦ ?_⟩⟩
  let vC := valuation (Completion K); let mC := mapValueGroupWithZero K (Completion K)
  let ι : 𝒪[K] →+* 𝒪[Completion K] := algebraMap 𝒪[K] 𝒪[Completion K]
  have hι (c : 𝒪[K]) :
      ((ι c : 𝒪[Completion K]) : Completion K) = ((c : K) : Completion K) := by
    simp [ι, Completion.algebraMap_def]
  have hmC_mono : StrictMono mC := mapValueGroupWithZero_strictMono (A := K) (B := Completion K)
  let fC : (Completion K)[X] := f.map (algebraMap 𝒪[Completion K] (Completion K))
  have hevalC (x : 𝒪[Completion K]) : ((f.eval x : 𝒪[Completion K]) : Completion K) =
      fC.eval (x : Completion K) := (eval_map_apply (algebraMap _ _) x).symm
  have hderivC (x : 𝒪[Completion K]) :
      ((f.derivative.eval x : 𝒪[Completion K]) : Completion K) =
      fC.derivative.eval (x : Completion K) := by
    change (algebraMap 𝒪[Completion K] (Completion K)) (f.derivative.eval x) = _
    rw [← eval_map_apply, ← derivative_map]; rfl
  have hmul (x y : 𝒪[Completion K]) : ((x : Completion K) - (y : Completion K)) *
      ((polyDiffQuot f x y : 𝒪[Completion K]) : Completion K) =
      fC.eval (x : Completion K) - fC.eval (y : Completion K) := by
    simpa [hevalC] using
      congrArg (Subtype.val : 𝒪[Completion K] → Completion K) (mul_polyDiffQuot f x y)
  have hres_eq {x y : 𝒪[Completion K]} (h : x - y ∈ maximalIdeal 𝒪[Completion K]) :
      residue 𝒪[Completion K] x = residue 𝒪[Completion K] y :=
    sub_eq_zero.mp (by rw [← map_sub, residue_eq_zero_iff]; exact h)
  have hpolyDiff_unit {r₁ r₂ : 𝒪[Completion K]}
      (hr₁ : r₁ - a₀ ∈ maximalIdeal 𝒪[Completion K])
      (hr₂ : r₂ - a₀ ∈ maximalIdeal 𝒪[Completion K]) :
      IsUnit (polyDiffQuot f r₁ r₂) := by
    rw [← residue_ne_zero_iff_isUnit, map_polyDiffQuot, hres_eq hr₁, hres_eq hr₂,
      ← map_polyDiffQuot, polyDiffQuot_self, residue_ne_zero_iff_isUnit]; exact hderiv
  obtain ⟨c₀, hc₀⟩ := exists_coe_residue_eq a₀
  let c₀C : 𝒪[Completion K] := ι c₀; have hc₀_res := (hres_eq hc₀).symm
  have hev_res (p : 𝒪[Completion K][X]) (x : 𝒪[Completion K]) :
      residue 𝒪[Completion K] (p.eval x) =
      (p.map (residue 𝒪[Completion K])).eval (residue 𝒪[Completion K] x) :=
    (eval_map_apply (residue 𝒪[Completion K]) x).symm
  have hfc₀_lt : vC (fC.eval ((c₀ : K) : Completion K)) < 1 := by
    rw [← hι c₀, ← hevalC c₀C, ← mem_maximalIdeal_iff_valuation_lt_one,
      ← residue_eq_zero_iff, hev_res, hc₀_res, ← hev_res, residue_eq_zero_iff]; exact ha₀
  have hfc₀_deriv_eq : vC (fC.derivative.eval ((c₀ : K) : Completion K)) = 1 := by
    rw [← hι c₀, ← hderivC c₀C]; refine valuation_eq_one_of_isUnit ?_
    rwa [← residue_ne_zero_iff_isUnit, hev_res, hc₀_res, ← hev_res,
      residue_ne_zero_iff_isUnit]
  have hlift (δ : (ValueGroupWithZero (Completion K))ˣ) :
      ∃ γ : (ValueGroupWithZero K)ˣ, mC (γ : ValueGroupWithZero K) = δ := by
    obtain ⟨γ₀, hγ₀⟩ :=
      mapValueGroupWithZero_completion_surjective K (δ : ValueGroupWithZero _)
    exact ⟨Units.mk0 γ₀ fun h0 ↦ δ.ne_zero (by rw [← hγ₀, h0, map_zero]), hγ₀⟩
  let S : (ValueGroupWithZero K)ˣ → Set (Completion K) := fun γ ↦
    { x | ∃ r : 𝒪[K], x = ((r : K) : Completion K) ∧
      ι r - a₀ ∈ maximalIdeal 𝒪[Completion K] ∧
      vC (fC.eval x) < mC (γ : ValueGroupWithZero K) }
  have hS_nonempty : ∀ γ : (ValueGroupWithZero K)ˣ, (S γ).Nonempty := fun γ ↦ by
    let γ' : (ValueGroupWithZero K)ˣ := if (γ : ValueGroupWithZero K) ≤ 1 then γ else 1
    have hmapγ'_pos : 0 < mC (γ' : ValueGroupWithZero K) := by
      simpa [map_zero] using hmC_mono (zero_lt_iff.mpr γ'.ne_zero)
    have hmapγ'_le1 : mC (γ' : ValueGroupWithZero K) ≤ 1 := by
      simpa [map_one] using hmC_mono.monotone
        (show (γ' : ValueGroupWithZero K) ≤ 1 by dsimp [γ']; split_ifs with h <;> simp [h])
    have hmapγ'_le : mC (γ' : ValueGroupWithZero K) ≤ mC (γ : ValueGroupWithZero K) :=
      hmC_mono.monotone (if h : (γ : ValueGroupWithZero K) ≤ 1 then by simp [γ', h]
        else by simpa [γ', h] using le_of_not_ge h)
    obtain ⟨gK, hgK_monic, -, hgK_approx⟩ :=
      exists_approx_polynomial (hf.map (algebraMap 𝒪[Completion K] (Completion K))) γ'
    have hgK_mem (i : ℕ) : gK.coeff i ∈ 𝒪[K] := by
      rw [mem_integer_iff_valuation_le_one]
      have hf_le : vC (fC.coeff i) ≤ 1 := by
        dsimp [fC]; rw [coeff_map]; exact mem_integer_iff_valuation_le_one.mp (f.coeff i).2
      have hgi : vC (gK.coeff i : Completion K) ≤ 1 := by
        rw [show (gK.coeff i : Completion K) =
          fC.coeff i - (fC.coeff i - (gK.coeff i : Completion K)) by ring]
        exact vC.map_sub_le hf_le ((hgK_approx i).le.trans hmapγ'_le1)
      exact hmC_mono.le_iff_le.mp (by rw [map_one, ← valuation_completion_coe]; exact hgi)
    have hg_lifts : gK ∈ lifts (algebraMap 𝒪[K] K) :=
      (lifts_iff_coeff_lifts gK).mpr fun i ↦ ⟨⟨gK.coeff i, hgK_mem i⟩, rfl⟩
    obtain ⟨g, hg_map⟩ := (mem_lifts gK).mp hg_lifts
    have hg_monic : g.Monic := Subtype.ext (by
      change (algebraMap 𝒪[K] K) g.leadingCoeff = 1
      rw [← leadingCoeff_map_of_injective Subtype.val_injective, hg_map]; exact hgK_monic)
    let gC : (Completion K)[X] := gK.map (algebraMap K (Completion K))
    have hdiff_coeff (i : ℕ) : vC ((fC - gC).coeff i) < mC (γ' : ValueGroupWithZero K) := by
      simpa [fC, gC, coeff_sub, coeff_map, Completion.algebraMap_def] using hgK_approx i
    have hdiff_eval (x : 𝒪[Completion K]) : vC (fC.eval (x : Completion K) -
        gC.eval (x : Completion K)) < mC (γ' : ValueGroupWithZero K) := by
      rw [← eval_sub]; exact valuation_eval_lt_of_coeff_lt (fC - gC) hmapγ'_pos hdiff_coeff x
    have hdiff_deriv (x : 𝒪[Completion K]) : vC (fC.derivative.eval (x : Completion K) -
        gC.derivative.eval (x : Completion K)) < mC (γ' : ValueGroupWithZero K) := by
      rw [← eval_sub, ← derivative_sub]
      refine valuation_eval_lt_of_coeff_lt (fC - gC).derivative hmapγ'_pos (fun i ↦ ?_) x
      rw [coeff_derivative, map_mul]; have h0 : 0 ≤ vC ((fC - gC).coeff (i + 1)) := zero_le
      have hnat : vC ((i : Completion K) + 1) ≤ 1 := by
        simpa using mem_integer_iff_valuation_le_one.mp (((i + 1 : ℕ) : 𝒪[Completion K]).2)
      exact ((mul_le_mul_of_nonneg_left hnat h0).trans_eq (mul_one _)).trans_lt (hdiff_coeff _)
    have hgeval (q : 𝒪[K][X]) (x : 𝒪[K]) : (((q.eval x : 𝒪[K]) : K) : Completion K) =
        ((q.map (algebraMap 𝒪[K] K)).map (algebraMap K (Completion K))).eval
          ((x : K) : Completion K) := by
      have h1 : (q.map (algebraMap 𝒪[K] K)).eval (x : K) = ((q.eval x : 𝒪[K]) : K) :=
        eval_map_apply (algebraMap 𝒪[K] K) x
      have h2 := (eval_map_apply (algebraMap K (Completion K)) (x : K) :
        ((q.map (algebraMap 𝒪[K] K)).map (algebraMap K (Completion K))).eval _ = _).symm
      simpa [Completion.algebraMap_def, h1] using h2
    have hgc₀ : g.eval c₀ ∈ maximalIdeal 𝒪[K] := by
      rw [mem_maximalIdeal_iff_valuation_lt_one]
      have hlt : vC (((g.eval c₀ : 𝒪[K]) : K) : Completion K) < 1 := by
        rw [hgeval g c₀, hg_map]; change vC (gC.eval ((c₀ : K) : Completion K)) < 1
        rw [show gC.eval ((c₀ : K) : Completion K) = fC.eval ((c₀ : K) : Completion K) +
          -(fC.eval ((c₀ : K) : Completion K) - gC.eval ((c₀ : K) : Completion K)) by ring]
        refine (vC.map_add _ _).trans_lt (max_lt hfc₀_lt ?_); rw [Valuation.map_neg]
        have hd := hdiff_eval c₀C; dsimp [c₀C] at hd; rw [hι c₀] at hd
        exact hd.trans_le hmapγ'_le1
      rw [valuation_completion_coe, ← map_one mC] at hlt; exact hmC_mono.lt_iff_lt.mp hlt
    have hgderiv_c₀ : IsUnit (g.derivative.eval c₀) := by
      by_contra hnu
      have hltC : vC (((g.derivative.eval c₀ : 𝒪[K]) : K) : Completion K) < 1 := by
        rw [valuation_completion_coe, ← map_one mC]; refine hmC_mono ?_
        rw [← mem_maximalIdeal_iff_valuation_lt_one]; exact (mem_maximalIdeal _).mpr hnu
      have heq : vC (gC.derivative.eval ((c₀ : K) : Completion K)) = 1 := by
        rw [← hfc₀_deriv_eq]; refine Valuation.map_eq_of_sub_lt vC ?_
        rw [Valuation.map_sub_swap, hfc₀_deriv_eq]; have hd := hdiff_deriv c₀C
        dsimp [c₀C] at hd; rw [hι c₀] at hd; exact hd.trans_le hmapγ'_le1
      rw [hgeval g.derivative c₀, ← derivative_map, hg_map, ← derivative_map] at hltC
      change vC (gC.derivative.eval ((c₀ : K) : Completion K)) < 1 at hltC
      rw [heq] at hltC; exact lt_irrefl 1 hltC
    obtain ⟨r, hr_root, hr_sub⟩ :=
      HenselianLocalRing.is_henselian g hg_monic c₀ hgc₀ hgderiv_c₀
    refine ⟨((r : K) : Completion K), r, rfl, ?_, ?_⟩
    · have hrc₀ : ι r - c₀C ∈ maximalIdeal 𝒪[Completion K] := by
        rw [mem_maximalIdeal_iff_valuation_lt_one]
        have hcoe : ((ι r - c₀C : 𝒪[Completion K]) : Completion K) =
            (((r - c₀ : 𝒪[K]) : K) : Completion K) := by
          dsimp [c₀C]; rw [← AddSubgroupClass.coe_sub, ← map_sub ι, hι,
            ← AddSubgroupClass.coe_sub]
        rw [hcoe, valuation_completion_coe, ← map_one mC]
        refine hmC_mono ?_; rwa [← mem_maximalIdeal_iff_valuation_lt_one]
      rw [show ι r - a₀ = (ι r - c₀C) - (a₀ - c₀C) by ring]
      exact (maximalIdeal 𝒪[Completion K]).sub_mem hrc₀ hc₀
    · have hg0 : gC.eval ((r : K) : Completion K) = 0 := by
        dsimp [gC]
        rw [← hg_map, ← hgeval g r, hr_root, ZeroMemClass.coe_zero, Completion.coe_zero]
      have hsub := hdiff_eval (ι r)
      rw [hι, hg0, sub_zero] at hsub; exact hsub.trans_le hmapγ'_le
  let F : Filter (Completion K) := ⨅ γ : (ValueGroupWithZero K)ˣ, Filter.principal (S γ)
  have hF_basis : F.HasBasis (fun _ ↦ True) S :=
    Filter.hasBasis_iInf_principal fun γ₁ γ₂ ↦ by
      let γ₃ : (ValueGroupWithZero K)ˣ :=
        if (γ₁ : ValueGroupWithZero K) ≤ γ₂ then γ₁ else γ₂
      have h1 : (γ₃ : ValueGroupWithZero K) ≤ γ₁ := by
        dsimp [γ₃]; split_ifs with h <;> first | exact le_rfl | exact le_of_not_ge h
      have h2 : (γ₃ : ValueGroupWithZero K) ≤ γ₂ := by
        dsimp [γ₃]; split_ifs with h <;> simp [h]
      exact ⟨γ₃,
        fun _ ⟨r, hr, hrm, hrv⟩ ↦ ⟨r, hr, hrm, hrv.trans_le (hmC_mono.monotone h1)⟩,
        fun _ ⟨r, hr, hrm, hrv⟩ ↦ ⟨r, hr, hrm, hrv.trans_le (hmC_mono.monotone h2)⟩⟩
  have hF_mem (γ) : S γ ∈ F := hF_basis.mem_iff.mpr ⟨γ, trivial, Set.Subset.rfl⟩
  have hF_neBot : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨γ, -, hγ⟩ :=
      hF_basis.mem_iff.mp (hbot ▸ (Filter.mem_bot : (∅ : Set _) ∈ ⊥))
    obtain ⟨_, hx⟩ := hS_nonempty γ; simpa using hγ hx
  have hCauchy : Cauchy F := ⟨hF_neBot, fun U hU ↦ by
    rw [uniformity_eq_comap_nhds_zero, Filter.mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU; obtain ⟨δ, hδV⟩ := IsValuativeTopology.mem_nhds_iff'.mp hV
    obtain ⟨γ, hγ⟩ := hlift δ
    refine Filter.mem_of_superset (Filter.prod_mem_prod (hF_mem γ) (hF_mem γ)) ?_
    rintro ⟨_, _⟩ ⟨⟨r₁, rfl, hr₁m, hr₁v⟩, ⟨r₂, rfl, hr₂m, hr₂v⟩⟩
    apply hVU; apply hδV; simp only [Set.mem_ofPred_eq, sub_zero]
    have hmul' := hmul (ι r₂) (ι r₁); rw [hι, hι] at hmul'
    change vC (((r₂ : K) : Completion K) - ((r₁ : K) : Completion K)) < δ
    have hveq : vC (((r₂ : K) : Completion K) - ((r₁ : K) : Completion K)) =
        vC (fC.eval ((r₂ : K) : Completion K) - fC.eval ((r₁ : K) : Completion K)) := by
      rw [← hmul', map_mul, valuation_eq_one_of_isUnit (hpolyDiff_unit hr₂m hr₁m), mul_one]
    rw [hveq, sub_eq_add_neg]; exact (vC.map_add _ _).trans_lt
      (max_lt (hγ ▸ hr₂v) (by rw [Valuation.map_neg]; exact hγ ▸ hr₁v))⟩
  obtain ⟨a, ha⟩ := CompleteSpace.complete hCauchy
  have ha_sub_lt : vC (a - (a₀ : Completion K)) < 1 := by
    have hU : { z : Completion K | vC (z - a) < (1 : (ValueGroupWithZero (Completion K))ˣ) } ∈
        𝓝 a := IsValuativeTopology.mem_nhds_iff'.mpr ⟨1, Set.Subset.rfl⟩
    obtain ⟨_, hxU, r, rfl, hrm, -⟩ :=
      hF_neBot.nonempty_of_mem (Filter.inter_mem (ha hU) (hF_mem 1))
    rw [show a - (a₀ : Completion K) =
      (((r : K) : Completion K) - (a₀ : Completion K)) + -(((r : K) : Completion K) - a) by ring]
    refine (vC.map_add _ _).trans_lt (max_lt ?_ (by rw [Valuation.map_neg]; simpa using hxU))
    rw [mem_maximalIdeal_iff_valuation_lt_one, AddSubgroupClass.coe_sub, hι] at hrm; exact hrm
  have ha_mem : a ∈ 𝒪[Completion K] := by
    rw [mem_integer_iff_valuation_le_one,
      show a = (a - (a₀ : Completion K)) + (a₀ : Completion K) by ring]
    exact (vC.map_add _ _).trans (max_le ha_sub_lt.le (mem_integer_iff_valuation_le_one.mp a₀.2))
  let aO : 𝒪[Completion K] := ⟨a, ha_mem⟩
  refine ⟨aO, ?_, by rw [mem_maximalIdeal_iff_valuation_lt_one]; exact ha_sub_lt⟩
  rw [IsRoot.def]; apply Subtype.ext; rw [hevalC aO, ZeroMemClass.coe_zero]; by_contra hne
  let δ := Units.mk0 (vC (fC.eval a)) ((Valuation.ne_zero_iff _).mpr hne)
  obtain ⟨γ, hγ⟩ := hlift δ
  have hU : { z : Completion K | vC (z - a) < δ } ∈ 𝓝 a :=
    IsValuativeTopology.mem_nhds_iff'.mpr ⟨δ, Set.Subset.rfl⟩
  obtain ⟨_, hxU, r, rfl, -, hrv⟩ :=
    hF_neBot.nonempty_of_mem (Filter.inter_mem (ha hU) (hF_mem γ))
  let rO := ι r; have hmul' := hmul aO rO; dsimp [aO, rO] at hmul'; rw [hι] at hmul'
  have hdiff_lt : vC (fC.eval a - fC.eval ((r : K) : Completion K)) < δ := by
    rw [← hmul', map_mul]; have h0 : 0 ≤ vC (a - ((r : K) : Completion K)) := zero_le
    exact ((mul_le_mul_of_nonneg_left (mem_integer_iff_valuation_le_one.mp
      (polyDiffQuot f aO rO).2) h0).trans_eq
      (by rw [mul_one, Valuation.map_sub_swap])).trans_lt hxU
  exact lt_irrefl (δ : ValueGroupWithZero (Completion K)) (by
    change vC (fC.eval a) < δ; rw [show fC.eval a =
      (fC.eval a - fC.eval ((r : K) : Completion K)) + fC.eval ((r : K) : Completion K) by ring]
    exact (vC.map_add _ _).trans_lt (max_lt hdiff_lt (hγ ▸ hrv)))

section SeparableClosure
variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K
private theorem exists_mapValueGroupWithZero_le_of_ne_zero [ValuativeRel K] [ValuativeRel K̃]
    [ValuativeExtension K K̃] {δ : ValueGroupWithZero K̃} (hδ : δ ≠ 0) :
    ∃ γ : (ValueGroupWithZero K)ˣ,
      mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) ≤ δ := by
  obtain ⟨z, rfl⟩ := valuation_surjective (K := K̃) δ
  have hz : z ≠ 0 := fun h0 ↦ hδ (by simp [h0])
  by_cases h1 : 1 ≤ valuation K̃ z
  · exact ⟨1, by simpa using h1⟩
  · push Not at h1
    have hint : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    let p : K[X] := minpoly K z; have hp_monic : p.Monic := minpoly.monic hint
    have hp_pos : 0 < p.natDegree := minpoly.natDegree_pos hint
    have hc0_ne : p.coeff 0 ≠ 0 := fun h0 ↦ by
      obtain ⟨q, hq⟩ := X_dvd_iff.mpr h0
      rcases (minpoly.irreducible hint).isUnit_or_isUnit hq with hX | hqU
      · exact Nat.one_ne_zero (by simpa using natDegree_eq_zero_of_isUnit hX)
      · obtain ⟨c, -, hc⟩ := isUnit_iff.mp hqU
        have hlc : c = 1 := by simpa [hq, ← hc, leadingCoeff_mul] using hp_monic.leadingCoeff
        exact hz (by simpa [p, hq, ← hc, hlc] using minpoly.aeval K z)
    let s : Finset ℕ := Finset.Icc 1 p.natDegree
    have hs_ne : s.Nonempty := ⟨p.natDegree, Finset.mem_Icc.mpr ⟨hp_pos, le_rfl⟩⟩
    let M : ValueGroupWithZero K := s.sup' hs_ne fun i ↦ valuation K (p.coeff i)
    have hM_pos : 0 < M := zero_lt_one.trans_le (by
      have hle := Finset.le_sup' (f := fun i ↦ valuation K (p.coeff i))
        (Finset.mem_Icc.mpr ⟨hp_pos, le_rfl⟩)
      rwa [coeff_natDegree, hp_monic.leadingCoeff, map_one] at hle)
    let γ : (ValueGroupWithZero K)ˣ := Units.mk0 (valuation K (p.coeff 0) / M)
      (div_ne_zero ((Valuation.ne_zero_iff _).mpr hc0_ne) hM_pos.ne')
    refine ⟨γ, ?_⟩
    have hmapM_pos : 0 < mapValueGroupWithZero K K̃ M := by
      simpa [map_zero] using mapValueGroupWithZero_strictMono (A := K) (B := K̃) hM_pos
    have hsum0 : algebraMap K K̃ (p.coeff 0) = - ∑ i ∈ Finset.range p.natDegree,
        algebraMap K K̃ (p.coeff (i + 1)) * z ^ (i + 1) := by
      have haev : aeval z p = 0 := minpoly.aeval K z
      rw [aeval_def, eval₂_eq_eval_map, eval_eq_sum_range,
        natDegree_map_eq_of_injective (algebraMap K K̃).injective,
        Finset.sum_range_succ', coeff_map, pow_zero, mul_one] at haev
      simp_rw [coeff_map] at haev; exact eq_neg_of_add_eq_zero_right haev
    have hmul_le : mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) *
        mapValueGroupWithZero K K̃ M ≤ valuation K̃ z * mapValueGroupWithZero K K̃ M := by
      rw [← map_mul, show (γ : ValueGroupWithZero K) * M = valuation K (p.coeff 0) from
        div_mul_cancel₀ _ hM_pos.ne', mapValueGroupWithZero_valuation, hsum0, Valuation.map_neg]
      refine valuation_sum_le_of_forall _ _ fun i hi ↦ ?_
      rw [map_mul, map_pow, pow_succ, ← mapValueGroupWithZero_valuation, mul_comm]
      have hz0 : 0 ≤ valuation K̃ z := zero_le
      have hpow : valuation K̃ z ^ i * valuation K̃ z ≤ valuation K̃ z := by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le h1.le) hz0
      exact mul_le_mul' hpow ((mapValueGroupWithZero_strictMono (A := K) (B := K̃)).monotone
        (Finset.le_sup' (f := fun j ↦ valuation K (p.coeff j))
          (show i + 1 ∈ s from Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩)))
    have hinv : 0 ≤ (mapValueGroupWithZero K K̃ M)⁻¹ := zero_le
    simpa [mul_assoc, mul_inv_cancel₀ hmapM_pos.ne'] using mul_le_mul_of_nonneg_right hmul_le hinv

/-- `K` is separable-algebraically closed in `Completion K` (Kuhlmann, Theorem 14.37). -/
theorem mem_range_of_isSeparable_of_mem_completion [ValuativeRel K] [IsHenselian K]
    {x : Completion K} (hx : IsSeparable K x) : x ∈ (algebraMap K (Completion K)).range := by
  let := absoluteValuativeRel K; have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let L : IntermediateField K (Completion K) := K⟮x⟯
  have : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let xL : L := ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩
  let φ : L →ₐ[K] K̃ := IsAlgClosed.lift; let a : K̃ := φ xL
  have ha_sep : IsSeparable K a := by
    have hxL : aeval xL (minpoly K x) = 0 := Subtype.val_injective (by
      change L.val (aeval xL (minpoly K x)) = L.val 0
      rw [← aeval_algHom_apply L.val, map_zero]; exact minpoly.aeval K x)
    exact hx.of_dvd (minpoly.dvd K a (by
      change aeval (φ xL) (minpoly K x) = 0; rw [aeval_algHom_apply φ xL, hxL, map_zero]))
  let vL₁ : ValuativeRel L := ValuativeRel.comap (algebraMap L (Completion K))
  let vL₂ : ValuativeRel L := ValuativeRel.comap φ.toRingHom
  have hvL₁ : @ValuativeExtension K L _ _ _ vL₁ _ :=
    @ValuativeExtension.mk K L _ _ _ vL₁ _ fun u v ↦ by
      rw [@ValuativeRel.comap_vle_iff L (Completion K) _ _ _ (algebraMap L (Completion K)) _ _]
      exact ValuativeExtension.vle_iff_vle (A := K) (B := Completion K) u v
  have hvL₂ : @ValuativeExtension K L _ _ _ vL₂ _ :=
    @ValuativeExtension.mk K L _ _ _ vL₂ _ fun u v ↦ by
      rw [@ValuativeRel.comap_vle_iff L K̃ _ _ _ φ.toRingHom _ _]
      change (φ (algebraMap K L u) ≤ᵥ φ (algebraMap K L v)) ↔ u ≤ᵥ v
      rw [AlgHom.commutes, AlgHom.commutes]; exact ValuativeExtension.vle_iff_vle u v
  have hvL_eq : vL₁ = vL₂ := by
    have := IsHenselian.subsingleton_extensions (K := K) (L := L)
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨vL₁, hvL₁⟩ : extensions K L) (⟨vL₂, hvL₂⟩ : extensions K L))
  have hdiam_lt (γ : (ValueGroupWithZero K)ˣ) :
      diameter a < mapValueGroupWithZero K K̃ (γ : ValueGroupWithZero K) := by
    obtain ⟨t, ht⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
    obtain ⟨b, hb⟩ := exists_coe_sub_lt x γ
    have hltC : valuation (Completion K) (x - algebraMap K (Completion K) b) <
        valuation (Completion K) (algebraMap K (Completion K) t) := by
      rw [← mapValueGroupWithZero_valuation, ht]; simpa [Completion.algebraMap_def] using hb
    have hnot2 : ¬ (@vle L _ vL₂ (algebraMap K L t) (xL - algebraMap K L b)) := by
      rw [← hvL_eq,
        @ValuativeRel.comap_vle_iff L (Completion K) _ _ _ (algebraMap L (Completion K)) _ _]
      change ¬ (algebraMap K (Completion K) t ≤ᵥ x - algebraMap K (Completion K) b)
      rw [(valuation (Completion K)).vle_iff_le]; exact not_le_of_gt hltC
    refine (diameter_le_valuation_sub_of_isHenselian a b).trans_lt ?_
    rw [← ht, mapValueGroupWithZero_valuation]; refine lt_of_not_ge fun hle ↦ hnot2 ?_
    rw [@ValuativeRel.comap_vle_iff L K̃ _ _ _ φ.toRingHom _ _]
    change φ (algebraMap K L t) ≤ᵥ φ (xL - algebraMap K L b)
    rw [map_sub, AlgHom.commutes, AlgHom.commutes, (valuation K̃).vle_iff_le]; exact hle
  have hdiam0 : diameter a = 0 := by
    by_contra hne; obtain ⟨γ, hγ⟩ := exists_mapValueGroupWithZero_le_of_ne_zero hne
    exact not_lt_of_ge hγ (hdiam_lt γ)
  have ha_fixed (σ : K̃ ≃ₐ[K] K̃) : σ a = a := (sub_eq_zero.mp ((Valuation.zero_iff _).mp
    (le_antisymm (hdiam0 ▸ valuation_sub_le_diameter a σ) zero_le))).symm
  let S := separableClosure K K̃; let s : S := ⟨a, ha_sep⟩
  have hs_fixed : ∀ τ : Gal(S/K), τ s = s := fun τ ↦ Subtype.ext <|
    (AlgEquiv.liftNormal_commutes τ K̃ s).symm.trans (ha_fixed (τ.liftNormal K̃))
  obtain ⟨k, hk⟩ :=
    IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed s).mpr hs_fixed)
  have hka : algebraMap K K̃ k = a := by
    simpa [← IsScalarTower.algebraMap_apply K S K̃, s] using congrArg (algebraMap S K̃) hk
  exact ⟨k, congrArg Subtype.val (φ.toRingHom.injective (by
    change φ (algebraMap K L k) = a; rw [AlgHom.commutes, hka]))⟩
end SeparableClosure

/-- Irreducible separable polynomials over `K` remain irreducible over `Completion K`.
(Kuhlmann, Theorem 14.37) -/
theorem irreducible_map_completion_of_separable {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {p : K[X]} (hirr : Irreducible p) (hsep : p.Separable) :
    Irreducible (p.map (algebraMap K (Completion K))) := by
  let i : K →+* Completion K := algebraMap K (Completion K)
  let pC : (Completion K)[X] := p.map i
  have hpC_deg : pC.natDegree = p.natDegree := natDegree_map_eq_of_injective i.injective p
  have hpC_ne : pC ≠ 0 := map_ne_zero hirr.ne_zero; change Irreducible pC
  refine ⟨fun hu ↦ hirr.natDegree_pos.ne' (hpC_deg ▸ natDegree_eq_zero_of_isUnit hu),
    fun q r hqr ↦ ?_⟩
  have hq_ne : q ≠ 0 := fun h0 ↦ hpC_ne (by simp [hqr, h0])
  have hr_ne : r ≠ 0 := fun h0 ↦ hpC_ne (by simp [hqr, h0])
  have hqlc_ne : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq_ne
  let q₁ : (Completion K)[X] := C q.leadingCoeff⁻¹ * q
  have hq₁_monic : q₁.Monic := by
    simp [Monic, q₁, leadingCoeff_mul, inv_mul_cancel₀ hqlc_ne]
  have hq₁_dvd : q₁ ∣ pC := ⟨C q.leadingCoeff * r, by
    rw [hqr, show q₁ * (C q.leadingCoeff * r) =
      C (q.leadingCoeff⁻¹ * q.leadingCoeff) * (q * r) by
      simp only [q₁, map_mul]; ring, inv_mul_cancel₀ hqlc_ne, map_one, one_mul]⟩
  have hq_eq : q = C q.leadingCoeff * q₁ := by
    simp only [q₁, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hqlc_ne, map_one, one_mul]
  let E := AlgebraicClosure (Completion K); let j : Completion K →+* E := algebraMap _ E
  let q₁E : E[X] := q₁.map j; have hq₁E_monic : q₁E.Monic := hq₁_monic.map j
  let S := separableClosure K E
  have hroots : ∀ z ∈ q₁E.roots, IsSeparable K z := fun z hz ↦ by
    obtain ⟨t, ht⟩ : q₁E ∣ p.map (algebraMap K E) := by
      have h := Polynomial.map_dvd j hq₁_dvd; dsimp only [q₁E, pC] at h ⊢
      rwa [Polynomial.map_map] at h
    exact hsep.of_dvd (minpoly.dvd K z (by
      rw [aeval_def, eval₂_eq_eval_map, ht, eval_mul, (mem_roots hq₁E_monic.ne_zero).mp hz,
        zero_mul]))
  let qS : S[X] := (q₁E.roots.attach.map fun z ↦ X - C (⟨z.1, hroots z.1 z.2⟩ : S)).prod
  have hqS_map : qS.map (algebraMap S E) = q₁E := by
    change (mapRingHom (algebraMap S E)) qS = q₁E; rw [map_multiset_prod, Multiset.map_map]
    have hcomp : (⇑(mapRingHom (algebraMap S E)) ∘
        fun z : {z // z ∈ q₁E.roots} ↦ (X - C (⟨z.1, hroots z.1 z.2⟩ : S) : S[X])) =
        (fun a : E ↦ X - C a) ∘ Subtype.val := by funext z; simp [coe_mapRingHom]
    rw [hcomp, ← Multiset.map_map, Multiset.attach_map_val]
    exact ((IsAlgClosed.splits q₁E).eq_prod_roots_of_monic hq₁E_monic).symm
  have hq₁_lifts : q₁ ∈ lifts i := (lifts_iff_coeff_lifts q₁).mpr fun n ↦ by
    let w : S := qS.coeff n
    have heq : (w : E) = j (q₁.coeff n) := by
      simpa [w, q₁E, coeff_map] using congrArg (fun f : E[X] ↦ f.coeff n) hqS_map
    refine mem_range_of_isSeparable_of_mem_completion (w.2.of_dvd (minpoly.dvd K _ ?_))
    apply j.injective
    have h : aeval (j (q₁.coeff n)) (minpoly K (w : E)) =
        j (aeval (q₁.coeff n) (minpoly K (w : E))) :=
      aeval_algHom_apply (IsScalarTower.toAlgHom K (Completion K) E) (q₁.coeff n) _
    rw [map_zero, ← h, ← heq]; exact minpoly.aeval K (w : E)
  obtain ⟨q₀, hq₀_map⟩ := (mem_lifts q₁).mp hq₁_lifts
  have hq₀_monic : q₀.Monic := i.injective (by
    rw [← leadingCoeff_map_of_injective i.injective, hq₀_map,
      hq₁_monic.leadingCoeff, map_one])
  obtain ⟨s₀, hs₀⟩ : q₀ ∣ p := by
    rw [← EuclideanDomain.mod_eq_zero]; by_contra hr0
    have hdiv := congrArg (Polynomial.map i) (EuclideanDomain.mod_add_div p q₀)
    rw [Polynomial.map_add, Polynomial.map_mul, hq₀_map] at hdiv
    have hle := natDegree_le_of_dvd ((dvd_add_left (dvd_mul_right q₁ _)).mp
      (by rw [hdiv]; exact hq₁_dvd)) (map_ne_zero hr0)
    rw [← hq₀_map, natDegree_map_eq_of_injective i.injective,
      natDegree_map_eq_of_injective i.injective] at hle
    have hlt := degree_mod_lt p hq₀_monic.ne_zero
    rw [degree_eq_natDegree hr0, degree_eq_natDegree hq₀_monic.ne_zero] at hlt
    exact not_lt_of_ge hle (by exact_mod_cast hlt)
  rcases hirr.isUnit_or_isUnit hs₀ with hq₀U | hs₀U
  · left; rw [hq_eq, ← hq₀_map]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hqlc_ne)).mul (hq₀U.map (mapRingHom i))
  · right
    have hq_deg : q.natDegree = p.natDegree := by
      rw [hq_eq, natDegree_mul (C_ne_zero.mpr hqlc_ne) hq₁_monic.ne_zero, natDegree_C, zero_add,
        ← hq₀_map, natDegree_map_eq_of_injective i.injective, hs₀,
        natDegree_mul hq₀_monic.ne_zero hs₀U.ne_zero,
        natDegree_eq_zero_of_isUnit hs₀U, add_zero]
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show r.natDegree = 0 by
      have hdeg := congrArg Polynomial.natDegree hqr
      rw [hpC_deg, natDegree_mul hq_ne hr_ne, hq_deg] at hdeg; omega)
    rw [← hc, isUnit_C, isUnit_iff_ne_zero]
    exact fun hc0 ↦ hr_ne (by rw [← hc, hc0, map_zero])

/-- For separable `α`, `minpoly K α` remains irreducible over `Completion K` (Theorem 14.37). -/
theorem irreducible_minpoly_map_completion {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] {L : Type*} [Field L] [Algebra K L] {α : L} (hα : IsSeparable K α) :
    Irreducible ((minpoly K α).map (algebraMap K (Completion K))) :=
  irreducible_map_completion_of_separable (minpoly.irreducible hα.isIntegral) hα
end ValuativeRel
