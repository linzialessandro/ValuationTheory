/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ApproximationTypeTranscendentalBase
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Transcendental approximation types (Kuhlmann, §8.6–§8.7)

Formalizes **Kuhlmann, Theorem 8.24** (existence and uniqueness of the immediate extension
`K(X) | K` realizing a nontrivial transcendental approximation type `A`) and **Corollary 8.25**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 8 (§8.6–§8.7,
  Theorem 8.24 and Corollary 8.25).
-/

@[expose] public section

noncomputable section
open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u

namespace ValuativeRel

section Universal
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

private lemma valuation_multiset_prod_sub_lt {R : Type*} [Field R] [ValuativeRel R]
    (s : Multiset R) {u v : R → R}
    (h : ∀ r ∈ s, valuation R (u r - v r) < valuation R (u r)) :
    valuation R ((s.map u).prod - (s.map v).prod) < valuation R (s.map u).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, map_zero, map_one]
    exact zero_lt_one
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self a t)
    have ht := ih fun r hr ↦ h r (Multiset.mem_cons_of_mem hr)
    have hva : valuation R (v a) ≤ valuation R (u a) := by
      rw [show v a = u a - (u a - v a) by ring]
      exact Valuation.map_sub_le (valuation R) le_rfl ha.le
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [show u a * (t.map u).prod - v a * (t.map v).prod =
      (u a - v a) * (t.map u).prod + v a * ((t.map u).prod - (t.map v).prod) by ring]
    refine (Valuation.map_add_le_max' (valuation R) _ _).trans_lt (max_lt ?_ ?_)
    · change valuation R _ < _
      rw [map_mul]
      exact mul_lt_mul_of_pos_right ha (lt_of_le_of_lt zero_le ht)
    · change valuation R _ < _
      rw [map_mul]
      calc valuation R (v a) * valuation R ((t.map u).prod - (t.map v).prod)
          ≤ valuation R (u a) * valuation R ((t.map u).prod - (t.map v).prod) := by gcongr
        _ < valuation R (u a) * valuation R (t.map u).prod :=
            mul_lt_mul_of_pos_left ht (lt_of_le_of_lt zero_le ha)

private lemma pow_lt_pow_of_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} (hab : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one]
      exact hab
    | succ m =>
      have hb : 0 < b := lt_of_le_of_lt zero_le hab
      calc a ^ (m + 1 + 1) = a ^ (m + 1) * a := pow_succ a (m + 1)
        _ ≤ a ^ (m + 1) * b := mul_le_mul_of_nonneg_left hab.le zero_le
        _ < b ^ (m + 1) * b := mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) hb
        _ = b ^ (m + 1 + 1) := (pow_succ b (m + 1)).symm

section AlgClosed
variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  [ValuativeRel Ω] [ValuativeExtension L Ω] [ValuativeExtension K Ω]
  {A : ApproximationType K} {y : L}

private lemma valuation_sub_eq_of_approxType_eq (hy : approxType K y = A) {c : K}
    {α : ValueGroupWithZero K} (hball : c ∈ A.ball α) (hnot : c ∉ A.openBall α) :
    valuation Ω (algebraMap L Ω y - algebraMap K Ω c) = mapValueGroupWithZero K Ω α := by
  have hL : valuation L (y - algebraMap K L c) = mapValueGroupWithZero K L α :=
    le_antisymm (mem_approxType_ball.mp (hy.symm ▸ hball))
      (le_of_not_gt (mt (fun h ↦ hy ▸ mem_approxType_openBall.mpr h) hnot))
  rw [IsScalarTower.algebraMap_apply K L Ω, ← map_sub, ← mapValueGroupWithZero_valuation,
    hL, ← MonoidWithZeroHom.comp_apply, mapValueGroupWithZero_comp]

private lemma valuation_sub_le_of_approxType_eq (hy : approxType K y = A) {c : K}
    {α : ValueGroupWithZero K} (hball : c ∈ A.ball α) :
    valuation Ω (algebraMap L Ω y - algebraMap K Ω c) ≤ mapValueGroupWithZero K Ω α := by
  rw [IsScalarTower.algebraMap_apply K L Ω, ← map_sub, ← mapValueGroupWithZero_valuation,
    ← mapValueGroupWithZero_comp (K := K) (F := L) (L := Ω), MonoidWithZeroHom.comp_apply]
  exact (mapValueGroupWithZero_strictMono (A := L) (B := Ω)).monotone
    (mem_approxType_ball.mp (hy.symm ▸ hball))

private lemma valuation_sub_root_eq_of_not_eventually (hA : A.IsTranscendentalType)
    (hnt : ¬ A.IsTrivial) (hy : approxType K y = A) {z : Ω}
    (hnot : ¬ A.Eventually (fun c ↦
      valuation Ω (algebraMap L Ω y - algebraMap K Ω c) < valuation Ω (algebraMap L Ω y - z)))
    (c : K) :
    valuation Ω (algebraMap K Ω c - z) =
      valuation Ω (algebraMap L Ω y - algebraMap K Ω c) := by
  obtain ⟨α, hc_ball, hc_not⟩ := hA.1.1 c
  obtain ⟨β, hβ0, hβs, hβα⟩ :=
    ApproximationType.exists_lt_ball hA.1 hnt (Set.mem_ofPred_eq.mpr ⟨c, hc_ball⟩)
  have hle : valuation Ω (algebraMap L Ω y - z) ≤ mapValueGroupWithZero K Ω β :=
    by_contra fun hgt ↦ hnot ⟨β, hβ0, hβs, fun d hd ↦
      (valuation_sub_le_of_approxType_eq hy hd).trans_lt (lt_of_not_ge hgt)⟩
  have hlt : valuation Ω (algebraMap L Ω y - z) <
      valuation Ω (algebraMap L Ω y - algebraMap K Ω c) := by
    rw [valuation_sub_eq_of_approxType_eq hy hc_ball hc_not]
    exact hle.trans_lt ((mapValueGroupWithZero_strictMono (A := K) (B := Ω)) hβα)
  rw [← Valuation.map_neg (valuation Ω), show -(algebraMap K Ω c - z) =
    (algebraMap L Ω y - algebraMap K Ω c) - (algebraMap L Ω y - z) by ring]
  exact Valuation.map_sub_eq_of_lt_left (valuation Ω) hlt

private lemma eventually_valuation_sub_lt_root_of_approxType_eq [IsAlgClosed Ω]
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) (hy : approxType K y = A)
    {r : Ω} (hr : IsIntegral K r) :
    A.Eventually (fun c ↦
      valuation Ω (algebraMap L Ω y - algebraMap K Ω c) <
        valuation Ω (algebraMap L Ω y - r)) := by
  classical
  by_contra hnot
  set y' := algebraMap L Ω y
  let h : K[X] := minpoly K r
  have hm : h.Monic := minpoly.monic hr
  let h' : Polynomial Ω := h.map (algebraMap K Ω)
  have hsp : h'.Splits := IsAlgClosed.splits h'
  let P : Ω → Prop := fun z ↦
    A.Eventually (fun c ↦ valuation Ω (y' - algebraMap K Ω c) < valuation Ω (y' - z))
  let s₁ : Multiset Ω := h'.roots.filter (fun z ↦ ¬ P z)
  let s₂ : Multiset Ω := h'.roots.filter P
  have hs₁_pos : 0 < s₁.card := by
    refine Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨?_, hnot⟩⟩
    rw [mem_roots (map_ne_zero hm.ne_zero), IsRoot.def, eval_map_algebraMap]
    exact minpoly.aeval K r
  have hs₂_ev : A.Eventually (fun c ↦ ∀ z ∈ s₂.toFinset,
      valuation Ω (y' - algebraMap K Ω c) < valuation Ω (y' - z)) :=
    ApproximationType.Eventually.finset hA.1 s₂.toFinset fun z hz ↦
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2
  let C₀ : ValueGroupWithZero Ω := (s₂.map (fun z ↦ valuation Ω (y' - z))).prod
  have hC₀_ne : C₀ ≠ 0 := Multiset.prod_ne_zero fun h0 ↦ by
    obtain ⟨z, hz, hval0⟩ := Multiset.mem_map.mp h0
    obtain ⟨c, hc⟩ := (Multiset.mem_filter.mp hz).2.exists
    exact (lt_of_le_of_lt zero_le hc).ne' hval0
  obtain ⟨α, _, hαs, hα⟩ := (A.fixedVal_eq hA h).and hs₂_ev
  have hprod : ∀ c ∈ A.ball α, valuation Ω (y' - algebraMap K Ω c) ^ s₁.card * C₀ =
      mapValueGroupWithZero K Ω (A.fixedVal hA h) := fun c hc ↦ by
    obtain ⟨hfc, hs₂c⟩ := hα c hc
    have hv : valuation Ω (algebraMap K Ω (h.eval c)) =
        (h'.roots.map (fun z ↦ valuation Ω (algebraMap K Ω c - z))).prod := by
      have hev := hsp.eval_eq_prod_roots_of_monic (hm.map (algebraMap K Ω)) (algebraMap K Ω c)
      rw [eval_map_algebraMap, aeval_algebraMap_apply] at hev
      rw [show algebraMap K Ω (h.eval c) = (h'.roots.map (algebraMap K Ω c - ·)).prod from hev,
        map_multiset_prod, Multiset.map_map]
      rfl
    have hs₁_val : (s₁.map (fun z ↦ valuation Ω (algebraMap K Ω c - z))).prod =
        valuation Ω (y' - algebraMap K Ω c) ^ s₁.card := by
      rw [Multiset.map_congr rfl fun z hz ↦ valuation_sub_root_eq_of_not_eventually hA hnt hy
        (Multiset.mem_filter.mp hz).2 c, Multiset.map_const', Multiset.prod_replicate]
    have hs₂_val : (s₂.map (fun z ↦ valuation Ω (algebraMap K Ω c - z))).prod = C₀ := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦ ?_)
      rw [show algebraMap K Ω c - z = (y' - z) - (y' - algebraMap K Ω c) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation Ω)
        (hs₂c z (Multiset.mem_toFinset.mpr hz))
    rw [← hs₁_val, ← hs₂_val, ← Multiset.prod_add, ← Multiset.map_add,
      add_comm s₁ s₂, Multiset.filter_add_not P h'.roots, ← hv,
      ← mapValueGroupWithZero_valuation, hfc]
  obtain ⟨c₁, hc₁⟩ := Set.mem_ofPred_eq.mp hαs
  obtain ⟨γ₁, hc₁_ball, hc₁_not⟩ := hA.1.1 c₁
  have hγ₁α : γ₁ ≤ α :=
    le_of_not_gt fun hlt ↦ hc₁_not (A.ball_subset_openBall hlt hc₁)
  obtain ⟨β, _, hβs, hβγ₁⟩ :=
    ApproximationType.exists_lt_ball hA.1 hnt (Set.mem_ofPred_eq.mpr ⟨c₁, hc₁_ball⟩)
  obtain ⟨c₂, hc₂⟩ := Set.mem_ofPred_eq.mp hβs
  have hlt_c : valuation Ω (y' - algebraMap K Ω c₂) <
      valuation Ω (y' - algebraMap K Ω c₁) := by
    rw [valuation_sub_eq_of_approxType_eq hy hc₁_ball hc₁_not]
    exact (valuation_sub_le_of_approxType_eq hy hc₂).trans_lt
      ((mapValueGroupWithZero_strictMono (A := K) (B := Ω)) hβγ₁)
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_of_lt hlt_c hs₁_pos)
    (bot_lt_iff_ne_bot.mpr hC₀_ne)).ne
    ((hprod c₂ (A.ball_mono (hβγ₁.le.trans hγ₁α) hc₂)).trans (hprod c₁ hc₁).symm)
end AlgClosed

/-- For nonzero `g : K[X]` and `y : L` with nontrivial transcendental type `A`, `g(c)` eventually
approximates `g(y)` strictly closer than `v(g(y))`. -/
theorem eventually_valuation_aeval_sub_lt_of_approxType_eq {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial)
    {y : L} (hy : approxType K y = A) {g : K[X]} (hg : g ≠ 0) :
    A.Eventually (fun c ↦
      valuation L (aeval y g - algebraMap K L (g.eval c)) < valuation L (aeval y g)) := by
  classical
  let Lbar := AlgebraicClosure L
  obtain ⟨w, hw⟩ := ValuativeExtension.exists_valuativeRel L Lbar
  let : ValuativeRel Lbar := w
  have : ValuativeExtension L Lbar := hw
  have : ValuativeExtension K Lbar := ValuativeExtension.comp (K := K) (F := L) (L := Lbar)
  set y' := algebraMap L Lbar y
  let g' : Lbar[X] := g.map (algebraMap K Lbar)
  have hg' : g' ≠ 0 := map_ne_zero hg
  have hsp : g'.Splits := IsAlgClosed.splits g'
  have hroots : ∀ r ∈ g'.roots.toFinset, A.Eventually (fun c ↦
      valuation Lbar (y' - algebraMap K Lbar c) < valuation Lbar (y' - r)) := fun r hr ↦ by
    refine eventually_valuation_sub_lt_root_of_approxType_eq hA hnt hy
      (isAlgebraic_iff_isIntegral.mp ⟨g, hg, ?_⟩)
    rw [← eval_map_algebraMap]
    exact (mem_roots hg').mp (Multiset.mem_toFinset.mp hr)
  refine (ApproximationType.Eventually.finset hA.1 g'.roots.toFinset hroots).mono fun c hrc ↦ ?_
  have hev_y : algebraMap L Lbar (aeval y g) = g'.leadingCoeff * (g'.roots.map (y' - ·)).prod := by
    have := hsp.eval_eq_prod_roots y'
    rw [eval_map_algebraMap] at this
    rw [← aeval_algebraMap_apply]
    exact this
  have hev_c : algebraMap L Lbar (algebraMap K L (g.eval c)) =
      g'.leadingCoeff * (g'.roots.map (algebraMap K Lbar c - ·)).prod := by
    rw [← IsScalarTower.algebraMap_apply K L Lbar]
    have := hsp.eval_eq_prod_roots (algebraMap K Lbar c)
    rw [eval_map_algebraMap, aeval_algebraMap_apply] at this
    exact this
  have hprod_lt := valuation_multiset_prod_sub_lt g'.roots (u := fun r ↦ y' - r)
    (v := fun r ↦ algebraMap K Lbar c - r) fun r hr ↦ by
      rw [show (y' - r) - (algebraMap K Lbar c - r) = y' - algebraMap K Lbar c by ring]
      exact hrc r (Multiset.mem_toFinset.mpr hr)
  have hlt_Lbar : valuation Lbar (algebraMap L Lbar (aeval y g - algebraMap K L (g.eval c))) <
      valuation Lbar (algebraMap L Lbar (aeval y g)) := by
    rw [map_sub, hev_y, hev_c, ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hprod_lt
      (bot_lt_iff_ne_bot.mpr ((Valuation.ne_zero_iff _).mpr (leadingCoeff_ne_zero.mpr hg')))
  rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation] at hlt_Lbar
  exact (mapValueGroupWithZero_strictMono (A := L) (B := Lbar)).lt_iff_lt.mp hlt_Lbar

/-- For `y : L` with nontrivial transcendental approximation type `A` over `K`, `v(g(y))` equals
the fixed value of `g` along `A`. -/
theorem valuation_aeval_eq_fixedVal_of_approxType_eq {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial)
    {y : L} (hy : approxType K y = A) (g : K[X]) :
    valuation L (aeval y g) = mapValueGroupWithZero K L (A.fixedVal hA g) := by
  by_cases hg : g = 0
  · subst hg
    simp [A.fixedVal_zero hA]
  obtain ⟨c, hgc, hlt⟩ := ((A.fixedVal_eq hA g).and
    (eventually_valuation_aeval_sub_lt_of_approxType_eq hA hnt hy hg)).exists
  rw [← hgc, mapValueGroupWithZero_valuation,
    show algebraMap K L (g.eval c) =
      aeval y g - (aeval y g - algebraMap K L (g.eval c)) by ring]
  exact (Valuation.map_sub_eq_of_lt_left (valuation L) hlt).symm

/-- Any element with a nontrivial transcendental approximation type over `K` is transcendental. -/
theorem transcendental_of_approxType_eq {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial)
    {y : L} (hy : approxType K y = A) : Transcendental K y := fun ⟨g, hg, h0⟩ ↦ by
  have hval := valuation_aeval_eq_fixedVal_of_approxType_eq hA hnt hy g
  rw [h0, map_zero] at hval
  exact (map_ne_zero (mapValueGroupWithZero K L)).mpr (A.fixedVal_ne_zero hA hnt hg) hval.symm
end Universal

section MainTheorems
variable {K : Type u} [Field K] [ValuativeRel K]

/-- The induced valuation on `K(X)` makes `K(X) | K` an immediate extension. -/
theorem ApproximationType.isImmediate_ratFunc (A : ApproximationType K)
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    letI := A.ratFuncValuativeRel hA hnt
    haveI := A.ratFuncValuativeExtension hA hnt
    IsImmediate K (RatFunc K) := by
  let := A.ratFuncValuativeRel hA hnt
  have := A.ratFuncValuativeExtension hA hnt
  rw [isImmediate_iff_forall_exists_valuation_sub_lt]
  intro φ hφ
  have hp : φ.num ≠ 0 := fun h0 ↦
    hφ (by rw [← RatFunc.num_div_denom φ, h0, map_zero, zero_div])
  have hq : φ.denom ≠ 0 := RatFunc.denom_ne_zero φ
  have hy := A.approxType_ratFuncX hA hnt
  obtain ⟨c, hp_lt, hq_lt⟩ :=
    ((eventually_valuation_aeval_sub_lt_of_approxType_eq hA hnt hy hp).and
      (eventually_valuation_aeval_sub_lt_of_approxType_eq hA hnt hy hq)).exists
  rw [RatFunc.aeval_X_left_eq_algebraMap] at hp_lt hq_lt
  set v := valuation (RatFunc K)
  set pX := algebraMap K[X] (RatFunc K) φ.num
  set qX := algebraMap K[X] (RatFunc K) φ.denom
  set pc := algebraMap K (RatFunc K) (φ.num.eval c)
  set qc := algebraMap K (RatFunc K) (φ.denom.eval c)
  have hφ_eq : φ = pX / qX := (RatFunc.num_div_denom φ).symm
  have hqc_eq : v qc = v qX := by
    rw [show qc = qX - (qX - qc) by ring]
    exact Valuation.map_sub_eq_of_lt_left v hq_lt
  have hpc_le : v pc ≤ v pX := by
    rw [show pc = pX - (pX - pc) by ring]
    exact Valuation.map_sub_le v le_rfl hp_lt.le
  have hqc_pos : 0 < v qc := by
    rw [hqc_eq]
    exact lt_of_le_of_lt zero_le hq_lt
  have hqX_ne : v qX ≠ 0 := by
    rw [← hqc_eq]
    exact hqc_pos.ne'
  have hd_eq : φ - algebraMap K (RatFunc K) (φ.num.eval c / φ.denom.eval c) =
      ((pX - pc) * qc - pc * (qX - qc)) / (qX * qc) := by
    rw [map_div₀]
    change φ - pc / qc = _
    rw [hφ_eq, div_sub_div _ _ (RatFunc.algebraMap_ne_zero hq)
      ((Valuation.ne_zero_iff _).mp hqc_pos.ne')]
    congr 1
    ring
  have hnum : v ((pX - pc) * qc - pc * (qX - qc)) < v pX * v qc := by
    refine (Valuation.map_sub v _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul]
      exact mul_lt_mul_of_pos_right hp_lt hqc_pos
    · rw [map_mul]
      calc v pc * v (qX - qc) ≤ v pX * v (qX - qc) := by gcongr
        _ < v pX * v qX := mul_lt_mul_of_pos_left hq_lt (lt_of_le_of_lt zero_le hp_lt)
        _ = v pX * v qc := by rw [hqc_eq]
  refine ⟨φ.num.eval c / φ.denom.eval c, ?_⟩
  rw [hd_eq, map_div₀, map_mul, hφ_eq, map_div₀]
  change v ((pX - pc) * qc - pc * (qX - qc)) / (v qX * v qc) < v pX / v qX
  rw [← mul_div_mul_right (v pX) (v qX) hqc_pos.ne', div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hnum
    (bot_lt_iff_ne_bot.mpr (inv_ne_zero (mul_ne_zero hqX_ne hqc_pos.ne')))

/-- **Kuhlmann, Theorem 8.24 (existence)**: every nontrivial transcendental approximation type
over `K` is realized as `at(X, K)` in an immediate extension `K(X) | K`. -/
theorem theorem8_24_exists {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) :
    ∃ (v : ValuativeRel (RatFunc K)), letI := v;
      ∃ (_ : ValuativeExtension K (RatFunc K)),
        IsImmediate K (RatFunc K) ∧ approxType K (RatFunc.X : RatFunc K) = A :=
  ⟨A.ratFuncValuativeRel hA hnt, A.ratFuncValuativeExtension hA hnt,
    A.isImmediate_ratFunc hA hnt, A.approxType_ratFuncX hA hnt⟩

variable {L : Type u} [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Theorem 8.24 (uniqueness)**: any realization `y` of a nontrivial transcendental
type `A` over `K` is transcendental over `K`, and `K(X) ≃ₐ[K] K(y)` preserves valuations. -/
theorem theorem8_24_unique {A : ApproximationType K}
    (hA : A.IsTranscendentalType) (hnt : ¬ A.IsTrivial) {y : L} (hy : approxType K y = A) :
    Transcendental K y ∧
      ∃ e : RatFunc K ≃ₐ[K] IntermediateField.adjoin K ({y} : Set L),
        (e RatFunc.X : L) = y ∧
        ∀ φ : RatFunc K,
          valuation L (e φ : L) = mapValueGroupWithZero K L (A.ratFuncValuation hA hnt φ) := by
  have htr : Transcendental K y := transcendental_of_approxType_eq hA hnt hy
  refine ⟨htr, RatFunc.algEquivOfTranscendental y htr,
    RatFunc.algEquivOfTranscendental_X y htr, fun φ ↦ ?_⟩
  rw [RatFunc.algEquivOfTranscendental_apply, map_div₀,
    valuation_aeval_eq_fixedVal_of_approxType_eq hA hnt hy,
    valuation_aeval_eq_fixedVal_of_approxType_eq hA hnt hy,
    ← map_div₀, A.ratFuncValuation_eq_div hA hnt]

/-- **Kuhlmann, Corollary 8.25**: if `at(y, K)` is a nontrivial transcendental approximation type,
then `y` is transcendental over `K` and `K(y) | K` is an immediate extension. -/
theorem isImmediate_and_transcendental_of_isTranscendentalType {y : L}
    (hA : (approxType K y).IsTranscendentalType) (hnt : ¬ (approxType K y).IsTrivial) :
    Transcendental K y ∧
      letI : ValuativeRel (IntermediateField.adjoin K ({y} : Set L)) :=
        ValuativeRel.comap (algebraMap (IntermediateField.adjoin K ({y} : Set L)) L)
      haveI : ValuativeExtension K (IntermediateField.adjoin K ({y} : Set L)) :=
        valuativeExtension_comap_intermediateField (IntermediateField.adjoin K ({y} : Set L))
      IsImmediate K (IntermediateField.adjoin K ({y} : Set L)) := by
  set A := approxType K y
  let E := IntermediateField.adjoin K ({y} : Set L)
  obtain ⟨htr, e, _, heval⟩ := theorem8_24_unique hA hnt (y := y) rfl
  refine ⟨htr, ?_⟩
  let : ValuativeRel E := ValuativeRel.comap (algebraMap E L)
  have : ValuativeExtension E L := ValuativeExtension.of_comap E L
  have : ValuativeExtension K E := valuativeExtension_comap_intermediateField E
  rw [isImmediate_iff_forall_exists_valuation_sub_lt]
  intro a ha
  let φ : RatFunc K := e.symm a
  have hφ : φ ≠ 0 := fun h0 ↦ ha (by
    have hφ0 : e.symm a = 0 := h0
    rw [← e.apply_symm_apply a, hφ0, map_zero])
  obtain ⟨c, hc⟩ : ∃ c : K, A.ratFuncValuation hA hnt (φ - algebraMap K (RatFunc K) c) <
      A.ratFuncValuation hA hnt φ := by
    let := A.ratFuncValuativeRel hA hnt
    have := A.ratFuncValuativeExtension hA hnt
    obtain ⟨c, hc⟩ :=
      isImmediate_iff_forall_exists_valuation_sub_lt.mp (A.isImmediate_ratFunc hA hnt) φ hφ
    rw [A.valuation_ratFunc_eq hA hnt, A.valuation_ratFunc_eq hA hnt,
      (mapValueGroupWithZero_strictMono (A := K) (B := RatFunc K)).lt_iff_lt] at hc
    exact ⟨c, hc⟩
  have h1 : (e (φ - algebraMap K (RatFunc K) c) : L) =
      algebraMap E L (a - algebraMap K E c) := by
    dsimp only [φ]
    rw [map_sub, e.apply_symm_apply, e.commutes]
    rfl
  have h2 : (e φ : L) = algebraMap E L a := by
    dsimp only [φ]
    rw [e.apply_symm_apply]
    rfl
  have hlt_L : valuation L (algebraMap E L (a - algebraMap K E c)) <
      valuation L (algebraMap E L a) := by
    rw [← h1, ← h2, heval, heval]
    exact (mapValueGroupWithZero_strictMono (A := K) (B := L)) hc
  rw [← mapValueGroupWithZero_valuation (A := E) (B := L),
    ← mapValueGroupWithZero_valuation (A := E) (B := L)] at hlt_L
  exact ⟨c, (mapValueGroupWithZero_strictMono (A := E) (B := L)).lt_iff_lt.mp hlt_L⟩

/-- **Kuhlmann, Corollary 8.25**: alias for
`isImmediate_and_transcendental_of_isTranscendentalType`. -/
alias corollary8_25 := isImmediate_and_transcendental_of_isTranscendentalType
end MainTheorems

end ValuativeRel
