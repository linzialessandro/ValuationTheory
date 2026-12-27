/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PseudoCauchy
public import ValuationTheory.Tame.Extremal
public import ValuationTheory.ExtensionExistence
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.Separable

/-!
# Kuhlmann Lemma 14.38 and Corollary 14.39 (§14.11)

Univariate `K`- and `𝒪`-extremality, bridges to `Extremal.lean`, and Kuhlmann, *Valuation
Theory*, §14.11, **Lemma 14.38** (parts 1 and 2) and **Corollary 14.39**.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial ValuativeExtension
universe u
namespace ValuativeRel

/-! ### Univariate extremality and bridges to `Extremal.lean` -/

/-- `(K, v)` is **`K`-extremal** with respect to `f ∈ K[X]` when `{ v(f(a)) | a : K }` has a
least multiplicative element (Kuhlmann, §14.1, §14.11). -/
def IsKExtremalPoly {K : Type u} [Field K] [ValuativeRel K] (f : Polynomial K) : Prop :=
  ∃ a : K, ∀ b : K, valuation K (f.eval a) ≤ valuation K (f.eval b)

/-- `(K, v)` is **`𝒪`-extremal** with respect to `f ∈ K[X]` when `{ v(f(a)) | a : 𝒪[K] }` has a
least multiplicative element (Kuhlmann, §14.1, §14.11). -/
def IsOExtremalPoly {K : Type u} [Field K] [ValuativeRel K] (f : Polynomial K) : Prop :=
  ∃ a : 𝒪[K], ∀ b : 𝒪[K], valuation K (f.eval (a : K)) ≤ valuation K (f.eval (b : K))

private lemma mvEval_aeval_X0 {K : Type u} [Field K] (f : Polynomial K) (v : Fin 1 → K) :
    MvPolynomial.eval v (aeval (MvPolynomial.X (0 : Fin 1)) f) = f.eval (v 0) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, eval_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, eval_monomial, map_mul, map_pow, MvPolynomial.eval_X]
    change MvPolynomial.eval v (MvPolynomial.C a) * (v 0) ^ n = a * (v 0) ^ n
    rw [MvPolynomial.eval_C]

/-- Univariate `K`-extremality agrees with `IsKExtremal` in one variable (Kuhlmann, §14.1,
§14.11). -/
theorem isKExtremalPoly_iff_isKExtremal {K : Type u} [Field K] [ValuativeRel K]
    (f : Polynomial K) :
    IsKExtremalPoly f ↔
      IsKExtremal (K := K) (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, fun b ↦ by simpa [mvEval_aeval_X0] using ha (b 0)⟩,
   fun ⟨a, ha⟩ ↦ ⟨a 0, fun b ↦ by simpa [mvEval_aeval_X0] using ha (fun _ ↦ b)⟩⟩

/-- Univariate `𝒪`-extremality agrees with `IsOExtremal` in one variable (Kuhlmann, §14.1,
§14.11). -/
theorem isOExtremalPoly_iff_isOExtremal {K : Type u} [Field K] [ValuativeRel K]
    (f : Polynomial K) :
    IsOExtremalPoly f ↔
      IsOExtremal (K := K) (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, fun b ↦ by simpa [mvEval_aeval_X0] using ha (b 0)⟩,
   fun ⟨a, ha⟩ ↦ ⟨a 0, fun b ↦ by simpa [mvEval_aeval_X0] using ha (fun _ ↦ b)⟩⟩

/-- An extremal valued field is `𝒪`-extremal with respect to every univariate polynomial
(Kuhlmann, §14.1, §14.11). -/
theorem IsExtremal.isOExtremalPoly {K : Type u} [Field K] [ValuativeRel K]
    (h : IsExtremal K) (f : Polynomial K) : IsOExtremalPoly f :=
  (isOExtremalPoly_iff_isOExtremal f).mpr
    (h.isOExtremal (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) f))

/-! ### Private helpers for Lemma 14.38 -/

private lemma mem_integer_iff_val_le_one {K : Type u} [Field K] [ValuativeRel K] {x : K} :
    x ∈ 𝒪[K] ↔ valuation K x ≤ 1 :=
  Valuation.mem_integer_iff ..

private lemma eval_map_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (f : Polynomial K) (x : K) :
    (f.map (algebraMap K L)).eval (algebraMap K L x) = algebraMap K L (f.eval x) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp

private lemma exists_roots_factorization {L : Type u} [Field L] [IsAlgClosed L]
    (g : Polynomial L) (hg : g ≠ 0) :
    ∃ (l : L) (R : Multiset L), l ≠ 0 ∧ R.card = g.natDegree ∧
      (∀ r ∈ R, g.eval r = 0) ∧ (∀ x : L, g.eval x = l * (R.map fun r ↦ x - r).prod) := by
  suffices ∀ n (g : Polynomial L), g ≠ 0 → g.natDegree = n →
      ∃ (l : L) (R : Multiset L), l ≠ 0 ∧ R.card = n ∧
        (∀ r ∈ R, g.eval r = 0) ∧ (∀ x : L, g.eval x = l * (R.map fun r ↦ x - r).prod) from
    this g.natDegree g hg rfl
  intro n; induction n with
  | zero =>
    intro g hg hn; have hC := eq_C_of_natDegree_eq_zero hn
    refine ⟨g.coeff 0, 0, fun h0 ↦ hg (by rw [hC, h0, map_zero]), rfl, by simp, fun x ↦ ?_⟩
    conv_lhs => rw [hC]
    simp
  | succ n ih =>
    intro g hg hn
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g
      (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr hr; have hh : h ≠ 0 := right_ne_zero_of_mul hg
    have hh_deg : h.natDegree = n := by
      rw [natDegree_mul (X_sub_C_ne_zero r) hh, natDegree_X_sub_C] at hn; omega
    obtain ⟨l, R, hl, hcard, hroots, heval⟩ := ih h hh hh_deg
    refine ⟨l, r ::ₘ R, hl, by simp [hcard], fun r' hr' ↦ ?_, fun x ↦ ?_⟩
    · rcases Multiset.mem_cons.mp hr' with rfl | hr'
      · simp
      · simp [hroots r' hr']
    · simp only [eval_mul, eval_sub, eval_X, eval_C,
        Multiset.map_cons, Multiset.prod_cons, heval x]; ring

private lemma multiset_prod_eq_pow {M : Type*} [CommMonoid M] {α : Type*}
    (s : Multiset α) (f : α → M) (a : M) (h : ∀ x ∈ s, f x = a) :
    (s.map f).prod = a ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp [h x (Multiset.mem_cons_self x t), ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy),
      pow_succ']

private lemma pow_le_pow_of_le {G : Type*} [LinearOrderedCommGroupWithZero G]
    {a b : G} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact (mul_le_mul_left h _).trans (mul_le_mul_right ih _)

private lemma multiset_prod_pos {G : Type*} [LinearOrderedCommGroupWithZero G] {α : Type*}
    (s : Multiset α) (f : α → G) (h : ∀ x ∈ s, 0 < f x) : 0 < (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (h x (Multiset.mem_cons_self x t)).ne'
      (ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)).ne'))

private lemma multiset_prod_lt_pow {G : Type*} [LinearOrderedCommGroupWithZero G] {α : Type*}
    (s : Multiset α) (hs : s ≠ 0) (f : α → G) (b : G) (h : ∀ x ∈ s, f x < b) :
    (s.map f).prod < b ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons x t ih =>
    have hx := h x (Multiset.mem_cons_self x t); have hb : 0 < b := lt_of_le_of_lt zero_le hx
    rcases eq_or_ne t 0 with rfl | ht
    · simpa using hx
    · have hih := ih ht fun y hy ↦ h y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact (mul_le_mul_left hx.le _).trans_lt
        (lt_of_le_of_ne (mul_le_mul_right hih.le b) fun e ↦ hih.ne (mul_left_cancel₀ hb.ne' e))

section Core
variable {K : Type u} [Field K]
local notation "K̃" => AlgebraicClosure K
local notation "ι̃" => algebraMap K (AlgebraicClosure K)

/-- Core construction for Kuhlmann, §14.11, Lemma 14.38 on a nonempty subset `S ⊆ K` where
`{ v(f(x)) | x ∈ S }` has no least multiplicative value. -/
private lemma lemma14_38_core [ValuativeRel K] [ValuativeRel K̃] [ValuativeExtension K K̃]
    {f : Polynomial K} {S : Set K} (hS : S.Nonempty)
    (hno : ∀ a ∈ S, ∃ b ∈ S, valuation K (f.eval b) < valuation K (f.eval a)) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : Nonempty ι) (_ : NoMaxOrder ι)
        (c : ι → K) (a : K̃),
      (∀ i : ι, c i ∈ S) ∧ IsPseudoCauchy c ∧ IsAlgebraicType c ∧
      (∀ x ∈ S, ¬ IsPseudoLimitIn c x) ∧ IsPseudoLimit c a ∧ aeval a f = 0 ∧
      (∀ ⦃i j : ι⦄, i < j → valuation K (f.eval (c j)) < valuation K (f.eval (c i))) ∧
      (∀ x ∈ S, ∃ i : ι, valuation K (f.eval (c i)) < valuation K (f.eval x)) := by
  classical
  have hf0 : f ≠ 0 := by
    rintro rfl; obtain ⟨x, hx⟩ := hS; obtain ⟨_, _, hlt⟩ := hno x hx; simp at hlt
  have hf_deg : 0 < f.natDegree := by
    by_contra h0; have hC := eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
    obtain ⟨x, hx⟩ := hS; obtain ⟨_, _, hlt⟩ := hno x hx
    rw [hC, eval_C, eval_C] at hlt; exact lt_irrefl _ hlt
  let V : Set (ValueGroupWithZero K) := { γ | ∃ x ∈ S, valuation K (f.eval x) = γ }
  let ι₀ : Type u := OrderDual V
  have : Nonempty ι₀ := by
    obtain ⟨x₀, hx₀⟩ := hS; exact ⟨OrderDual.toDual ⟨valuation K (f.eval x₀), x₀, hx₀, rfl⟩⟩
  have : NoMaxOrder ι₀ := ⟨fun i ↦ by
    obtain ⟨x, hx, hγ⟩ := (OrderDual.ofDual i).2; obtain ⟨y, hy, hlt⟩ := hno x hx
    refine ⟨OrderDual.toDual ⟨valuation K (f.eval y), y, hy, rfl⟩, ?_⟩
    change valuation K (f.eval y) < (OrderDual.ofDual i).1; rwa [← hγ]⟩
  let c₀ : ι₀ → K := fun i ↦ Classical.choose (OrderDual.ofDual i).2
  have hc₀_mem (i : ι₀) : c₀ i ∈ S := (Classical.choose_spec (OrderDual.ofDual i).2).1
  have hc₀_val (i : ι₀) : valuation K (f.eval (c₀ i)) = (OrderDual.ofDual i).1 :=
    (Classical.choose_spec (OrderDual.ofDual i).2).2
  have hc₀_dec ⦃i j : ι₀⦄ (hij : i < j) :
      valuation K (f.eval (c₀ j)) < valuation K (f.eval (c₀ i)) := by
    rw [hc₀_val j, hc₀_val i]; exact hij
  let g : Polynomial K̃ := f.map ι̃
  have hg_deg : 0 < g.natDegree := by rwa [natDegree_map]
  obtain ⟨l, R, hl, hR_card, hR_roots, hR_eval⟩ :=
    exists_roots_factorization g (map_ne_zero hf0)
  have hval_g (x : K̃) :
      valuation K̃ (g.eval x) =
        valuation K̃ l * (R.map fun r ↦ valuation K̃ (x - r)).prod := by
    rw [hR_eval x, map_mul, map_multiset_prod, Multiset.map_map]; rfl
  have hval_lt_g (u v : K) :
      valuation K (f.eval u) < valuation K (f.eval v) ↔
        valuation K̃ (g.eval (ι̃ u)) < valuation K̃ (g.eval (ι̃ v)) := by
    rw [← (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt,
      mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation,
      eval_map_algebraMap, eval_map_algebraMap]
  let Rset : Finset K̃ := R.toFinset
  have hRset_ne : Rset.Nonempty := by
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hR_card]; exact hg_deg)
    exact ⟨r, Multiset.mem_toFinset.mpr hr⟩
  let D : Finset (WithTop (ValueGroupWithZero K̃)) :=
    insert ⊤ ((Rset ×ˢ Rset).image fun p ↦ (valuation K̃ (p.1 - p.2) : WithTop _))
  let Good (α : WithTop (ValueGroupWithZero K̃)) : Prop :=
    ∃ r ∈ Rset, ∀ i : ι₀, ∃ j : ι₀, i ≤ j ∧ (valuation K̃ (ι̃ (c₀ j) - r) : WithTop _) < α
  let D_good := D.filter Good
  have hD_good_ne : D_good.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := hRset_ne
    exact ⟨⊤, Finset.mem_filter.mpr
      ⟨Finset.mem_insert_self _ _, r₀, hr₀, fun i ↦ ⟨i, le_rfl, WithTop.coe_lt_top _⟩⟩⟩
  let α : WithTop (ValueGroupWithZero K̃) := D_good.min' hD_good_ne
  have hα_min (β : WithTop (ValueGroupWithZero K̃)) (hβD : β ∈ D) (hβG : Good β) : α ≤ β :=
    Finset.min'_le D_good β (Finset.mem_filter.mpr ⟨hβD, hβG⟩)
  obtain ⟨r₁, hr₁_set, hr₁_cof⟩ := (Finset.mem_filter.mp (Finset.min'_mem D_good hD_good_ne)).2
  have hr₁_R : r₁ ∈ R := Multiset.mem_toFinset.mp hr₁_set
  have hr₁_root : aeval r₁ f = 0 := by rw [aeval_def, ← eval_map]; exact hR_roots r₁ hr₁_R
  let ι₁ : Type u := { i : ι₀ // (valuation K̃ (ι̃ (c₀ i) - r₁) : WithTop _) < α }
  have : Nonempty ι₁ := let ⟨i₀⟩ := ‹Nonempty ι₀›; let ⟨j, _, hj⟩ := hr₁_cof i₀; ⟨⟨j, hj⟩⟩
  have : NoMaxOrder ι₁ := ⟨fun i ↦ by
    obtain ⟨i', hi'⟩ := exists_gt i.1; obtain ⟨j, hj_ge, hj⟩ := hr₁_cof i'
    exact ⟨⟨j, hj⟩, hi'.trans_le hj_ge⟩⟩
  let c₁ : ι₁ → K := fun i ↦ c₀ i.1
  have hzero_lt_α : ((0 : ValueGroupWithZero K̃) : WithTop _) < α := by
    obtain ⟨i₁⟩ := ‹Nonempty ι₁›; exact (WithTop.coe_le_coe.mpr zero_le).trans_lt i₁.2
  let p : K̃ → Prop := fun r ↦ (valuation K̃ (r₁ - r) : WithTop _) < α
  let R_in : Multiset K̃ := R.filter p
  let R_out : Multiset K̃ := R.filter fun r ↦ ¬ p r
  have hR_split : R_in + R_out = R := Multiset.filter_add_not p R
  have hR_in_ne : R_in ≠ 0 :=
    Multiset.card_pos.mp <| Multiset.card_pos_iff_exists_mem.mpr
      ⟨r₁, Multiset.mem_filter.mpr ⟨hr₁_R, by simpa [p] using hzero_lt_α⟩⟩
  have hRout_eq (r : K̃) (hr : r ∈ R_out) (i : ι₁) :
      valuation K̃ (ι̃ (c₁ i) - r) = valuation K̃ (r₁ - r) := by
    have hlt : valuation K̃ (ι̃ (c₁ i) - r₁) < valuation K̃ (r₁ - r) :=
      WithTop.coe_lt_coe.mp (i.2.trans_le (le_of_not_gt (Multiset.mem_filter.mp hr).2))
    rw [show ι̃ (c₁ i) - r = (ι̃ (c₁ i) - r₁) + (r₁ - r) by ring]
    exact Valuation.map_add_eq_of_lt_right (valuation K̃) hlt
  have hRout_pos (r : K̃) (hr : r ∈ R_out) : 0 < valuation K̃ (r₁ - r) :=
    WithTop.coe_lt_coe.mp (hzero_lt_α.trans_le (le_of_not_gt (Multiset.mem_filter.mp hr).2))
  let D_lt := D.filter (· < α)
  have hD_lt_ne : D_lt.Nonempty := ⟨_, Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(r₁, r₁), Finset.mem_product.mpr ⟨hr₁_set, hr₁_set⟩, by simp⟩), hzero_lt_α⟩⟩
  let β : WithTop (ValueGroupWithZero K̃) := D_lt.max' hD_lt_ne
  obtain ⟨hβ_mem, hβ_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem D_lt hD_lt_ne)
  obtain ⟨β₀, hβ₀⟩ :=
    WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp (hβ_lt.trans_le le_top))
  have hβ_eq : β = (β₀ : WithTop _) := hβ₀.symm
  have hRin_le_β₀ (r : K̃) (hr : r ∈ R_in) : valuation K̃ (r₁ - r) ≤ β₀ := by
    have hmemD : (valuation K̃ (r₁ - r) : WithTop _) ∈ D :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(r₁, r), Finset.mem_product.mpr
        ⟨hr₁_set, Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hr).1⟩, rfl⟩)
    refine WithTop.coe_le_coe.mp ?_; rw [hβ₀]
    exact Finset.le_max' D_lt _ (Finset.mem_filter.mpr ⟨hmemD, (Multiset.mem_filter.mp hr).2⟩)
  have hnot_good_β (r' : K̃) (hr' : r' ∈ Rset) :
      ∃ i₀ : ι₀, ∀ j : ι₀, i₀ ≤ j → β₀ ≤ valuation K̃ (ι̃ (c₀ j) - r') := by
    obtain ⟨i₀, hi₀⟩ := Classical.not_forall.mp fun hcof ↦
      not_lt_of_ge (hα_min β hβ_mem ⟨r', hr', hcof⟩) hβ_lt
    exact ⟨i₀, fun j hij ↦ le_of_not_gt fun hlt ↦
      hi₀ ⟨j, hij, by rw [hβ_eq]; exact WithTop.coe_lt_coe.mpr hlt⟩⟩
  have hbound : ∃ i_star : ι₁, ∀ i : ι₁, i_star < i → β₀ < valuation K̃ (ι̃ (c₁ i) - r₁) := by
    by_contra hnb
    have hcof_le (i : ι₁) : ∃ j : ι₁, i < j ∧ valuation K̃ (ι̃ (c₁ j) - r₁) ≤ β₀ := by
      obtain ⟨j, hj⟩ := Classical.not_forall.mp fun h ↦ hnb ⟨i, h⟩
      obtain ⟨hij, hle⟩ := Classical.not_imp.mp hj; exact ⟨j, hij, le_of_not_gt hle⟩
    let bfun : K̃ → ι₀ := fun r' ↦
      if hr' : r' ∈ Rset then Classical.choose (hnot_good_β r' hr') else Classical.arbitrary ι₀
    let M₀ : ι₀ := (Rset.image bfun).max' (hRset_ne.image bfun)
    have hM₀ (r' : K̃) (hr' : r' ∈ Rset) (j : ι₀) (hj : M₀ ≤ j) :
        β₀ ≤ valuation K̃ (ι̃ (c₀ j) - r') := by
      have hle : Classical.choose (hnot_good_β r' hr') ≤ M₀ := by
        simpa [bfun, hr'] using
          Finset.le_max' (Rset.image bfun) (bfun r') (Finset.mem_image_of_mem bfun hr')
      exact Classical.choose_spec (hnot_good_β r' hr') j (hle.trans hj)
    obtain ⟨m, hm_ge, hm⟩ := hr₁_cof M₀; obtain ⟨j₁, hj₁_gt, hj₁_le⟩ := hcof_le ⟨m, hm⟩
    obtain ⟨j₂, hj₂_gt, hj₂_le⟩ := hcof_le j₁
    have hconst_in (j : ι₁) (hge : M₀ ≤ j.1) (hle : valuation K̃ (ι̃ (c₁ j) - r₁) ≤ β₀)
        (r' : K̃) (hr' : r' ∈ R_in) : valuation K̃ (ι̃ (c₁ j) - r') = β₀ := by
      refine le_antisymm ?_
        (hM₀ r' (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mp hr').1) j.1 hge)
      rw [show ι̃ (c₁ j) - r' = (ι̃ (c₁ j) - r₁) + (r₁ - r') by ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
        (max_le hle (hRin_le_β₀ r' hr'))
    have heq_g : valuation K̃ (g.eval (ι̃ (c₁ j₁))) = valuation K̃ (g.eval (ι̃ (c₁ j₂))) := by
      rw [hval_g, hval_g, ← hR_split, Multiset.map_add, Multiset.map_add,
        Multiset.prod_add, Multiset.prod_add]
      congr 1; congr 1
      · refine congrArg Multiset.prod (Multiset.map_congr rfl fun r' hr' ↦ ?_)
        rw [hconst_in j₁ (hm_ge.trans hj₁_gt.le) hj₁_le r' hr',
          hconst_in j₂ ((hm_ge.trans hj₁_gt.le).trans hj₂_gt.le) hj₂_le r' hr']
      · refine congrArg Multiset.prod (Multiset.map_congr rfl fun r' hr' ↦ ?_)
        rw [hRout_eq r' hr' j₁, hRout_eq r' hr' j₂]
    exact ((hval_lt_g _ _).mp (hc₀_dec hj₂_gt)).ne' heq_g
  obtain ⟨i_star, hi_star⟩ := hbound; let ι : Type u := { i : ι₁ // i_star < i }
  have : Nonempty ι := let ⟨j, hj⟩ := exists_gt i_star; ⟨⟨j, hj⟩⟩
  have : NoMaxOrder ι := ⟨fun i ↦ let ⟨j, hj⟩ := exists_gt i.1; ⟨⟨j, i.2.trans hj⟩, hj⟩⟩
  let c : ι → K := fun i ↦ c₁ i.1
  have hc_dec ⦃i j : ι⦄ (hij : i < j) :
      valuation K (f.eval (c j)) < valuation K (f.eval (c i)) := hc₀_dec hij
  have hc_cof (x : K) (hx : x ∈ S) :
      ∃ i : ι, valuation K (f.eval (c i)) < valuation K (f.eval x) := by
    let ix : ι₀ := OrderDual.toDual ⟨valuation K (f.eval x), x, hx, rfl⟩
    obtain ⟨m, hm⟩ := exists_gt (max ix i_star.1); obtain ⟨j, hj_ge, hj⟩ := hr₁_cof m
    refine ⟨⟨⟨j, hj⟩, (le_max_right ix i_star.1).trans_lt (hm.trans_le hj_ge)⟩, ?_⟩
    have h := hc₀_dec ((le_max_left ix i_star.1).trans_lt (hm.trans_le hj_ge))
    rwa [hc₀_val ix] at h
  have hRin_eq (r : K̃) (hr : r ∈ R_in) (i : ι) :
      valuation K̃ (ι̃ (c i) - r) = valuation K̃ (ι̃ (c i) - r₁) := by
    rw [show ι̃ (c i) - r = (r₁ - r) + (ι̃ (c i) - r₁) by ring]
    exact Valuation.map_add_eq_of_lt_right (valuation K̃)
      ((hRin_le_β₀ r hr).trans_lt (hi_star i.1 i.2))
  let C_out : ValueGroupWithZero K̃ := (R_out.map fun r ↦ valuation K̃ (r₁ - r)).prod
  have hC_out_pos : 0 < C_out := multiset_prod_pos R_out _ hRout_pos
  have hl_pos : 0 < valuation K̃ l :=
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.zero_iff (valuation K̃)).not.mpr hl))
  have hval_c (i : ι) : valuation K̃ (g.eval (ι̃ (c i))) =
      (valuation K̃ l * C_out) * (valuation K̃ (ι̃ (c i) - r₁)) ^ R_in.card := by
    rw [hval_g, ← hR_split, Multiset.map_add, Multiset.prod_add,
      multiset_prod_eq_pow R_in _ _ (fun r hr ↦ hRin_eq r hr i),
      congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ hRout_eq r hr i.1),
      mul_comm ((valuation K̃ (ι̃ (c i) - r₁)) ^ R_in.card) C_out, ← mul_assoc]
  have hlim : IsPseudoLimit c r₁ := fun i j hij ↦ by
    have hlt_g := (hval_lt_g (c j) (c i)).mp (hc_dec hij)
    rw [hval_c j, hval_c i] at hlt_g
    rw [← neg_sub (ι̃ (c j)) r₁, Valuation.map_neg, ← neg_sub (ι̃ (c i)) r₁, Valuation.map_neg]
    exact lt_of_not_ge fun hge ↦ not_lt_of_ge
      (mul_le_mul_right (pow_le_pow_of_le hge R_in.card) _) hlt_g
  have hno_lim : ∀ x ∈ S, ¬ IsPseudoLimitIn c x := by
    intro x hx hxlim
    have hxa : IsPseudoLimit c (ι̃ x) := fun i j hij ↦ by
      rw [← map_sub, ← map_sub]
      have h := (mapValueGroupWithZero_strictMono (A := K) (B := K̃)) (hxlim hij)
      rwa [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at h
    obtain ⟨i, hi_lt⟩ := hc_cof x hx; obtain ⟨j, hij⟩ := exists_gt i
    have heq_ai : valuation K̃ (ι̃ x - ι̃ (c i)) = valuation K̃ (r₁ - ι̃ (c i)) := by
      rw [hxa.val_sub_eq hij, hlim.val_sub_eq hij]
    have hdiff_lt : valuation K̃ (ι̃ x - r₁) < valuation K̃ (ι̃ (c i) - r₁) := by
      have hswap (k : ι) : valuation K̃ (r₁ - ι̃ (c k)) = valuation K̃ (ι̃ (c k) - r₁) := by
        rw [← neg_sub (ι̃ (c k)) r₁, Valuation.map_neg]
      rw [show ι̃ x - r₁ = (ι̃ x - ι̃ (c j)) + (ι̃ (c j) - r₁) by ring]
      refine (Valuation.map_add_le_max' (valuation K̃) _ _).trans_lt (max_lt ?_ ?_)
      · rw [← hswap i, ← heq_ai]; exact hxa hij
      · change valuation K̃ (ι̃ (c j) - r₁) < valuation K̃ (ι̃ (c i) - r₁)
        rw [← hswap j, ← hswap i]
        exact hlim hij
    have hprod_in_lt : (R_in.map fun r ↦ valuation K̃ (ι̃ x - r)).prod <
        (valuation K̃ (ι̃ (c i) - r₁)) ^ R_in.card := by
      refine multiset_prod_lt_pow R_in hR_in_ne _ _ fun r hr ↦ ?_
      rw [show ι̃ x - r = (ι̃ x - r₁) + (r₁ - r) by ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans_lt
        (max_lt hdiff_lt ((hRin_le_β₀ r hr).trans_lt (hi_star i.1 i.2)))
    have hprod_out_eq : (R_out.map fun r ↦ valuation K̃ (ι̃ x - r)).prod = C_out := by
      refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr ↦ ?_)
      have hci_lt : valuation K̃ (ι̃ (c i) - r₁) < valuation K̃ (r₁ - r) :=
        WithTop.coe_lt_coe.mp (i.1.2.trans_le (le_of_not_gt (Multiset.mem_filter.mp hr).2))
      rw [show ι̃ x - r = (ι̃ x - r₁) + (r₁ - r) by ring]
      exact Valuation.map_add_eq_of_lt_right (valuation K̃) (hdiff_lt.trans hci_lt)
    have hgx_lt : valuation K̃ (g.eval (ι̃ x)) < valuation K̃ (g.eval (ι̃ (c i))) := by
      rw [hval_g, ← hR_split, Multiset.map_add, Multiset.prod_add, hprod_out_eq, hval_c i,
        mul_comm _ C_out, ← mul_assoc]
      exact lt_of_le_of_ne (mul_le_mul_right hprod_in_lt.le _) fun e ↦
        hprod_in_lt.ne (mul_left_cancel₀ (mul_ne_zero hl_pos.ne' hC_out_pos.ne') e)
    exact lt_asymm ((hval_lt_g x (c i)).mpr hgx_lt) hi_lt
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨ι, inferInstance, inferInstance, inferInstance, c, r₁, fun i ↦ hc₀_mem i.1.1,
    hlim.isPseudoCauchy, ⟨f, hf0, i₀, fun _ _ _ hij ↦ hc_dec hij⟩, hno_lim, hlim, hr₁_root,
    hc_dec, hc_cof⟩

end Core

/-! ### Kuhlmann, §14.11, Lemma 14.38 -/

/-- **Kuhlmann, §14.11, Lemma 14.38(1)**: if `(K, v)` is not `K`-extremal with respect to
`f ∈ K[X]`, then there is a pseudo-Cauchy sequence `c` of algebraic type in `K`, without
pseudo-limit in `K`, admitting a pseudo-limit `a ∈ AlgebraicClosure K` that is a root of `f`,
such that `v(f(c i))` is strictly decreasing and cofinal in `{ v(f(x)) | x ∈ K }`. -/
theorem lemma14_38_K {K : Type u} [Field K] [ValuativeRel K]
    [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
    {f : Polynomial K} (hf : ¬ IsKExtremalPoly f) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : Nonempty ι) (_ : NoMaxOrder ι)
        (c : ι → K) (a : AlgebraicClosure K),
      IsPseudoCauchy c ∧ IsAlgebraicType c ∧ (∀ x : K, ¬ IsPseudoLimitIn c x) ∧
      IsPseudoLimit c a ∧ Polynomial.aeval a f = 0 ∧
      (∀ ⦃i j : ι⦄, i < j → valuation K (f.eval (c j)) < valuation K (f.eval (c i))) ∧
      (∀ x : K, ∃ i : ι, valuation K (f.eval (c i)) < valuation K (f.eval x)) := by
  obtain ⟨ι, _, _, _, c, a, _, hpc, halg, hno_lim, hlim, hroot, hdec, hcof⟩ :=
    lemma14_38_core (K := K) (f := f) (S := Set.univ) ⟨0, trivial⟩ fun a _ ↦ by
      obtain ⟨b, hb⟩ := Classical.not_forall.mp fun hb ↦ hf ⟨a, hb⟩
      exact ⟨b, trivial, lt_of_not_ge hb⟩
  exact ⟨ι, inferInstance, inferInstance, inferInstance, c, a,
    hpc, halg, fun x ↦ hno_lim x trivial, hlim, hroot, hdec, fun x ↦ hcof x trivial⟩

/-- **Kuhlmann, §14.11, Lemma 14.38(2)**: if `(K, v)` is not `𝒪`-extremal with respect to
`f ∈ K[X]`, then there is a pseudo-Cauchy sequence `c` of algebraic type in `𝒪[K]`, without
pseudo-limit in `K`, admitting a pseudo-limit `a ∈ AlgebraicClosure K` that is a root of `f`,
such that `v(f(c i))` is strictly decreasing and cofinal in `{ v(f(x)) | x ∈ 𝒪[K] }`. -/
theorem lemma14_38_O {K : Type u} [Field K] [ValuativeRel K]
    [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
    {f : Polynomial K} (hf : ¬ IsOExtremalPoly f) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : Nonempty ι) (_ : NoMaxOrder ι)
        (c : ι → K) (a : AlgebraicClosure K),
      (∀ i : ι, c i ∈ 𝒪[K]) ∧ IsPseudoCauchy c ∧ IsAlgebraicType c ∧
      (∀ x : K, ¬ IsPseudoLimitIn c x) ∧ IsPseudoLimit c a ∧ Polynomial.aeval a f = 0 ∧
      (∀ ⦃i j : ι⦄, i < j → valuation K (f.eval (c j)) < valuation K (f.eval (c i))) ∧
      (∀ x : 𝒪[K], ∃ i : ι, valuation K (f.eval (c i)) < valuation K (f.eval (x : K))) := by
  obtain ⟨ι, _, _, _, c, a, hc_mem, hpc, halg, hno_lim, hlim, hroot, hdec, hcof⟩ :=
    lemma14_38_core (S := { x : K | x ∈ 𝒪[K] }) ⟨0, zero_mem 𝒪[K]⟩ fun a ha ↦ by
      obtain ⟨b, hb⟩ := Classical.not_forall.mp fun hb ↦ hf ⟨⟨a, ha⟩, hb⟩
      exact ⟨(b : K), b.2, lt_of_not_ge hb⟩
  refine ⟨ι, inferInstance, inferInstance, inferInstance, c, a,
    hc_mem, hpc, halg, fun x hx ↦ ?_, hlim, hroot, hdec, fun x ↦ hcof (x : K) x.2⟩
  exact hno_lim x (mem_integer_iff_val_le_one.mpr (hpc.mem_valuationSubring_of_isPseudoLimit
    (fun i ↦ mem_integer_iff_val_le_one.mp (hc_mem i)) hx)) hx

/-! ### Kuhlmann, §14.11, Corollary 14.39 -/

private lemma exists_ne_zero_not_isOExtremalPoly_comp_inv_mul_X
    {K : Type u} [Field K] [ValuativeRel K] {f : Polynomial K} (hf : ¬ IsKExtremalPoly f) :
    ∃ c₀ : K, c₀ ≠ 0 ∧ ∀ c : K, c ≠ 0 → valuation K c ≤ valuation K c₀ →
      ¬ IsOExtremalPoly (f.comp (C c⁻¹ * X)) := by
  obtain ⟨w, hw⟩ := ValuativeExtension.exists_valuativeRel K (AlgebraicClosure K)
  let := w; have := hw
  obtain ⟨ι, _, _, _, seq, _, hpc, _, _, _, _, hdec, hcof⟩ := lemma14_38_K hf
  obtain ⟨i₀, hi₀⟩ := hpc.eventually_val_le
  have hγ : ∃ c₀ : K, c₀ ≠ 0 ∧ ∀ c : K, valuation K c ≤ valuation K c₀ →
      ∀ i : ι, i₀ ≤ i → c * seq i ∈ 𝒪[K] := by
    by_cases h0 : seq i₀ = 0
    · refine ⟨1, one_ne_zero, fun c _ i hi ↦ ?_⟩
      have hsi : valuation K (seq i) = 0 :=
        le_antisymm ((hi₀ i hi).trans (by simp [h0])) zero_le
      rw [(Valuation.zero_iff (valuation K)).mp hsi, mul_zero]; exact zero_mem 𝒪[K]
    · refine ⟨(seq i₀)⁻¹, inv_ne_zero h0, fun c hc i hi ↦ ?_⟩
      rw [mem_integer_iff_val_le_one, map_mul]
      calc valuation K c * valuation K (seq i)
          ≤ valuation K (seq i₀)⁻¹ * valuation K (seq i) := mul_le_mul_left hc _
        _ ≤ valuation K (seq i₀)⁻¹ * valuation K (seq i₀) := mul_le_mul_right (hi₀ i hi) _
        _ = valuation K ((seq i₀)⁻¹ * seq i₀) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel₀ h0, map_one]
  obtain ⟨c₀, hc₀_ne, hc₀_mem⟩ := hγ; refine ⟨c₀, hc₀_ne, fun c hc hval ⟨b, hb⟩ ↦ ?_⟩
  obtain ⟨i₁, hi₁⟩ := hcof (c⁻¹ * (b : K)); let i : ι := max i₀ i₁
  have hi_le : valuation K (f.eval (seq i)) ≤ valuation K (f.eval (seq i₁)) :=
    (le_max_right i₀ i₁).eq_or_lt.elim
      (fun h ↦ by rw [show i = i₁ from h.symm]) (fun h ↦ (hdec h).le)
  have hby := hb ⟨c * seq i, hc₀_mem c hval i (le_max_left i₀ i₁)⟩
  simp only [eval_comp, eval_mul, eval_C, eval_X] at hby; rw [inv_mul_cancel_left₀ hc] at hby
  exact not_lt_of_ge hby (hi_le.trans_lt hi₁)

/-- **Kuhlmann, §14.11, Corollary 14.39**: if `(K, v)` is not `K`-extremal with respect to
`f ∈ K[X]`, then there is `γ > 0` in `ValueGroupWithZero K` such that for all `c ≠ 0` with
`valuation K c ≤ γ`, `(K, v)` is not `𝒪`-extremal with respect to `f(c⁻¹ X)`. -/
theorem not_isOExtremalPoly_comp_inv_mul_X {K : Type u} [Field K] [ValuativeRel K]
    {f : Polynomial K} (hf : ¬ IsKExtremalPoly f) :
    ∃ γ : ValueGroupWithZero K, 0 < γ ∧
      ∀ c : K, c ≠ 0 → valuation K c ≤ γ →
        ¬ IsOExtremalPoly (f.comp (Polynomial.C c⁻¹ * Polynomial.X)) := by
  obtain ⟨c₀, hc₀_ne, hc₀⟩ := exists_ne_zero_not_isOExtremalPoly_comp_inv_mul_X hf
  exact ⟨valuation K c₀,
    lt_of_le_of_ne zero_le (Ne.symm ((Valuation.zero_iff (valuation K)).not.mpr hc₀_ne)), hc₀⟩

/-- **Kuhlmann, §14.11, Corollary 14.39**: if `(K, v)` is `𝒪`-extremal with respect to every
univariate polynomial `g ∈ K[X]`, then `(K, v)` is `K`-extremal with respect to every
univariate polynomial `f ∈ K[X]`. -/
theorem isKExtremalPoly_of_forall_isOExtremalPoly {K : Type u} [Field K] [ValuativeRel K]
    (h : ∀ g : Polynomial K, IsOExtremalPoly g) (f : Polynomial K) : IsKExtremalPoly f := by
  by_contra hf; obtain ⟨c₀, hc₀_ne, hc₀⟩ := exists_ne_zero_not_isOExtremalPoly_comp_inv_mul_X hf
  exact hc₀ c₀ hc₀_ne le_rfl (h _)

private lemma separable_comp_inv_mul_X {K : Type u} [Field K] {f : Polynomial K}
    (hf : f.Separable) {c : K} (hc : c ≠ 0) : (f.comp (C c⁻¹ * X)).Separable := by
  obtain ⟨u, v, huv⟩ := hf
  let φ : Polynomial K := C c⁻¹ * X
  have hderiv : derivative (f.comp φ) = (derivative f).comp φ * C c⁻¹ := by
    dsimp only [φ]; rw [derivative_comp, derivative_mul, derivative_C, derivative_X]; ring
  refine ⟨u.comp φ, v.comp φ * C c, ?_⟩
  have hcomp := congrArg (fun p ↦ p.comp φ) huv
  rw [add_comp, mul_comp, mul_comp, one_comp] at hcomp; rw [hderiv]
  calc u.comp φ * f.comp φ + v.comp φ * C c * ((derivative f).comp φ * C c⁻¹)
      = u.comp φ * f.comp φ + v.comp φ * (derivative f).comp φ * (C c * C c⁻¹) := by ring
    _ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, map_one, mul_one]; exact hcomp

/-- **Kuhlmann, §14.11, Corollary 14.39** (separable version): if `(K, v)` is `𝒪`-extremal
with respect to every separable univariate polynomial `g ∈ K[X]`, then `(K, v)` is `K`-extremal
with respect to every separable univariate polynomial `f ∈ K[X]`. -/
theorem isKExtremalPoly_of_forall_separable_isOExtremalPoly {K : Type u} [Field K]
    [ValuativeRel K] (h : ∀ g : Polynomial K, g.Separable → IsOExtremalPoly g)
    (f : Polynomial K) (hf_sep : f.Separable) : IsKExtremalPoly f := by
  by_contra hf; obtain ⟨c₀, hc₀_ne, hc₀⟩ := exists_ne_zero_not_isOExtremalPoly_comp_inv_mul_X hf
  exact hc₀ c₀ hc₀_ne le_rfl (h _ (separable_comp_inv_mul_X hf_sep hc₀_ne))

end ValuativeRel
