/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_44
public import ValuationTheory.Tame.Corollary14_45
public import ValuationTheory.Tame.Section14_11

/-!
# Separable-algebraically maximal fields (Kuhlmann, §14.12)

Formalization of Kuhlmann, *Valuation Theory*, §14.12:
* **Corollary 14.44** lives in `ValuationTheory.Tame.Corollary14_44`.
* **Corollary 14.45** (Delon [D1]) lives in `ValuationTheory.Tame.Corollary14_45`.
* **Theorem ??** (labeled "Theorem ??" in §14.12, matching §14.1) is proved here:
  `isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly`,
  `isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly`, and
  `isSeparableAlgebraicallyMaximal_of_forall_separable_isOExtremalPoly`. The iffs assume
  `[IsHenselian K]` (required by `IsSeparableAlgebraicallyMaximal`); for `𝒪`-extremality,
  `IsHenselian K` is derived via Proposition 14.41, while deriving `IsHenselian K` from
  `K`-extremality alone is deferred with the `K`-extremal half of Proposition 14.41.
* **Deferred**: Corollary 14.46 (elementarity), deriving `IsHenselian K` from `K`-extremality
  alone, and the closing `p`-polynomial remark (which depends on Theorem 13 of [Ku3]).
-/

@[expose] public section

open Polynomial ValuativeExtension IntermediateField
open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

private lemma multiset_prod_eq_pow {M : Type*} [CommMonoid M] {α : Type*} (s : Multiset α)
    (f : α → M) (a : M) (h : ∀ x ∈ s, f x = a) : (s.map f).prod = a ^ s.card := by
  induction s using Multiset.induction_on with | empty => simp | cons x t ih =>
    simp [h x (Multiset.mem_cons_self x t), ih fun y hy ↦ h y (Multiset.mem_cons_of_mem hy),
      pow_succ']
private lemma pow_lt_pow_of_lt {G : Type*} [LinearOrderedCommGroupWithZero G] {a b : G}
    (h : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with | zero => exact (lt_irrefl 0 hn).elim | succ n ih =>
    rcases n with _ | n; · simpa using h
    have hb : 0 < b := lt_of_le_of_lt zero_le h; have hih := ih (Nat.succ_pos n)
    rw [pow_succ' a (n + 1), pow_succ' b (n + 1)]
    exact (mul_le_mul' h.le le_rfl).trans_lt
      (lt_of_le_of_ne (mul_le_mul' le_rfl hih.le) fun e ↦ hih.ne (mul_left_cancel₀ hb.ne' e))
private lemma valuation_algEquiv_eq {K : Type u} [Field K] [wK : ValuativeRel K] [IsHenselian K]
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (z : AlgebraicClosure K) :
    letI := absoluteValuativeRel K
    valuation (AlgebraicClosure K) (σ z) = valuation (AlgebraicClosure K) z := by
  classical
  let Kbar := AlgebraicClosure K
  let := absoluteValuativeRel K
  have : ValuativeExtension K Kbar := absoluteValuativeExtension K
  have hφ : ValuativeRel.comap (σ.toRingHom.comp (algebraMap K Kbar)) = wK := by
    ext x y
    rw [ValuativeRel.comap_vle_iff, RingHom.comp_apply, RingHom.comp_apply]
    change σ (algebraMap K Kbar x) ≤ᵥ σ (algebraMap K Kbar y) ↔ x ≤ᵥ y
    rw [σ.commutes, σ.commutes, ValuativeExtension.vle_iff_vle]
  have hcomap : ValuativeRel.comap σ.toRingHom = absoluteValuativeRel K :=
    (HasUniqueExtensions.of_isHenselian K).comap_eq_of_ringHom σ.toRingHom hφ
  have hσ_vle (u v : Kbar) : σ u ≤ᵥ σ v ↔ u ≤ᵥ v := by
    have h := congrArg (fun w : ValuativeRel Kbar ↦ w.vle u v) hcomap
    exact (ValuativeRel.comap_vle_iff σ.toRingHom).symm.trans (iff_of_eq h)
  have hσ_lt (u v : Kbar) :
      valuation Kbar (σ u) < valuation Kbar (σ v) ↔ valuation Kbar u < valuation Kbar v := by
    rw [← not_le, ← not_le, ← (valuation Kbar).vle_iff_le, ← (valuation Kbar).vle_iff_le]
    exact not_congr (hσ_vle v u)
  let S : Finset Kbar := ((minpoly K z).map (algebraMap K Kbar)).roots.toFinset
  have hmem (k : ℕ) : σ^[k] z ∈ S := by
    rw [Multiset.mem_toFinset, mem_roots (map_ne_zero (minpoly.ne_zero
      (Algebra.IsAlgebraic.isAlgebraic z).isIntegral)), IsRoot.def, ← eval₂_eq_eval_map,
      ← aeval_def]
    induction k with
    | zero => exact minpoly.aeval K z
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h1 := congrArg (fun φ : K[X] →ₐ[K] Kbar ↦ φ (minpoly K z))
        (Polynomial.aeval_algEquiv σ (σ^[k] z))
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
      rw [h1, ih, map_zero]
  have hnot_inj : ¬ Function.Injective (fun k : ℕ ↦ σ^[k] z) := fun hinj ↦ by
    have hsub : (Finset.range (S.card + 1)).image (fun k : ℕ ↦ σ^[k] z) ⊆ S := fun y hy ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard; omega
  rcases lt_trichotomy (valuation Kbar (σ z)) (valuation Kbar z) with hlt | heq | hgt
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hanti : StrictAnti (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictAnti_nat_of_succ_lt fun k ↦ by
        induction k with
        | zero => exact hlt
        | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_rhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hanti.injective (congrArg (valuation Kbar) hij)
  · exact heq
  · refine (hnot_inj fun i j hij ↦ ?_).elim
    have hmono : StrictMono (fun k : ℕ ↦ valuation Kbar (σ^[k] z)) :=
      strictMono_nat_of_lt_succ fun k ↦ by
        induction k with
        | zero => exact hgt
        | succ k ih =>
          rw [Function.iterate_succ_apply' σ (k + 1)]
          conv_lhs => rw [Function.iterate_succ_apply' σ k]
          exact (hσ_lt _ _).mpr ih
    exact hmono.injective (congrArg (valuation Kbar) hij)
private theorem not_isPseudoLimit_of_separable_root {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] (hmax : IsSeparableAlgebraicallyMaximal K) {ι : Type*} [LinearOrder ι]
    [Nonempty ι] [NoMaxOrder ι] {c : ι → K} (hc : IsPseudoCauchy c) (halg : IsAlgebraicType c)
    (hno : ∀ x : K, ¬ IsPseudoLimitIn c x) {f : Polynomial K} (hf_sep : f.Separable)
    {a : AlgebraicClosure K}
    (hlim : letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
      IsPseudoLimit c a) (hroot : aeval a f = 0) : False := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  obtain ⟨_, hpi'⟩ := (hmax.existsUnique_isPseudoLimit_and_isPurelyInseparable hc halg hno).2 a hlim
  obtain ⟨x, hx⟩ := hpi' (⟨a, mem_adjoin_simple_self K a⟩ : K⟮a⟯) (by
    change (minpoly K (⟨a, mem_adjoin_simple_self K a⟩ : K⟮a⟯)).Separable
    rw [← minpoly.algHom_eq K⟮a⟯.val K⟮a⟯.val.injective]
    exact hf_sep.of_dvd (minpoly.dvd K a hroot))
  refine hno x fun i j hij ↦ (mapValueGroupWithZero_strictMono (A := K)
    (B := AlgebraicClosure K)).lt_iff_lt.mp ?_
  rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation, RingHom.map_sub,
    RingHom.map_sub, show algebraMap K (AlgebraicClosure K) x = a from congrArg Subtype.val hx]
  exact hlim hij
/-- **Kuhlmann, §14.12, "Theorem ??"** (matching §14.1; `K`-extremal characterization): a
henselian valued field `(K, v)` is separable-algebraically maximal iff it is `K`-extremal with
respect to every separable `f ∈ K[X]`. Assumes `[IsHenselian K]` (required by
`IsSeparableAlgebraicallyMaximal`); deriving `IsHenselian K` from `K`-extremality alone is
deferred with the `K`-extremal half of Proposition 14.41. -/
theorem isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] :
    IsSeparableAlgebraicallyMaximal K ↔ ∀ f : Polynomial K, f.Separable → IsKExtremalPoly f := by
  let Kbar := AlgebraicClosure K
  refine ⟨fun hmax f hf_sep ↦ Classical.byContradiction fun hf ↦ ?_,
    fun hext L hsep hL ↦ Classical.byContradiction fun hne ↦ ?_⟩
  · let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    obtain ⟨ι, _, _, _, c, a, hpc, halg, hno, hlim, hroot, _, _⟩ := lemma14_38_K hf
    exact not_isPseudoLimit_of_separable_root hmax hpc halg hno hf_sep hlim hroot
  · let := absoluteValuativeRel K; have : ValuativeExtension K Kbar := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap L Kbar)
    have : ValuativeExtension K L := valuativeExtension_of_intermediateField L
    let ιK := algebraMap K Kbar
    obtain ⟨a, ha_not_bot⟩ : ∃ a : L, (a : Kbar) ∉ (⊥ : IntermediateField K Kbar) := by
      by_contra h; apply hne; refine le_antisymm (fun x hx ↦ ?_) bot_le
      by_contra hx'; exact h ⟨⟨x, hx⟩, hx'⟩
    let f : Polynomial K := minpoly K (a : Kbar)
    obtain ⟨c₀, hc₀⟩ := hext f (mem_separableClosure_iff.mp (hsep a.2))
    obtain ⟨d, hd⟩ := isImmediate_iff_forall_exists_valuation_sub_lt.mp hL (a - algebraMap K L c₀)
      fun h0 ↦ ha_not_bot <|
        IntermediateField.mem_bot.mpr ⟨c₀, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩
    let c : K := c₀ + d
    have hc_lt : valuation Kbar (ιK c - (a : Kbar)) < valuation Kbar (ιK c₀ - (a : Kbar)) := by
      have hd' : valuation Kbar (((a - algebraMap K L c₀) - algebraMap K L d : L) : Kbar) <
          valuation Kbar ((a - algebraMap K L c₀ : L) : Kbar) := by
        rwa [← not_le, ← (valuation L).vle_iff_le, ValuativeRel.comap_vle_iff,
          (valuation Kbar).vle_iff_le, not_le] at hd
      rw [show (((a - algebraMap K L c₀) - algebraMap K L d : L) : Kbar) = (a : Kbar) - ιK c by
        simp only [c, map_add]; change (a : Kbar) - ιK c₀ - ιK d = _; ring] at hd'
      change valuation Kbar ((a : Kbar) - ιK c) < valuation Kbar ((a : Kbar) - ιK c₀) at hd'
      rwa [← neg_sub (a : Kbar) (ιK c), Valuation.map_neg,
        ← neg_sub (a : Kbar) (ιK c₀), Valuation.map_neg]
    let fKbar : Polynomial Kbar := f.map ιK
    have hfKbar_monic : fKbar.Monic :=
      (minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)).isIntegral).map _
    have hcard_pos : 0 < fKbar.roots.card := Multiset.card_pos_iff_exists_mem.mpr
      ⟨(a : Kbar), by rw [mem_roots hfKbar_monic.ne_zero, IsRoot.def, ← eval₂_eq_eval_map,
        ← aeval_def]; exact minpoly.aeval K (a : Kbar)⟩
    have : Normal K Kbar := IsAlgClosure.normal K Kbar
    have hval_eval (x : K) : valuation Kbar (ιK (f.eval x)) =
        (valuation Kbar (ιK x - (a : Kbar))) ^ fKbar.roots.card := by
      rw [show ιK (f.eval x) = (fKbar.roots.map fun r ↦ ιK x - r).prod by
        rw [← eval_map_apply (f := ιK) (p := f) (x := x)]
        exact (IsAlgClosed.splits fKbar).eval_eq_prod_roots_of_monic hfKbar_monic _,
        map_multiset_prod, Multiset.map_map]
      refine multiset_prod_eq_pow fKbar.roots _ _ fun r hr ↦ ?_
      have hr_aeval : aeval r f = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hfKbar_monic.ne_zero).mp hr
      obtain ⟨σ, hσa⟩ :=
        minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (a : Kbar)) hr_aeval
      change valuation Kbar (ιK x - r) = _
      rw [show ιK x - r = σ (ιK x - (a : Kbar)) by rw [map_sub, σ.commutes, hσa]]
      exact valuation_algEquiv_eq σ _
    refine not_lt_of_ge (hc₀ c)
      ((mapValueGroupWithZero_strictMono (A := K) (B := Kbar)).lt_iff_lt.mp ?_)
    rw [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
    change valuation Kbar (ιK (f.eval c)) < valuation Kbar (ιK (f.eval c₀))
    rw [hval_eval c, hval_eval c₀]; exact pow_lt_pow_of_lt hc_lt hcard_pos
/-- **Kuhlmann, §14.12, "Theorem ??"** (matching §14.1; `𝒪`-extremal characterization): a
henselian valued field `(K, v)` is separable-algebraically maximal iff it is `𝒪`-extremal with
respect to every separable `f ∈ K[X]`. Assumes `[IsHenselian K]` (required by
`IsSeparableAlgebraicallyMaximal`); see
`isSeparableAlgebraicallyMaximal_of_forall_separable_isOExtremalPoly` for the unassumed version. -/
theorem isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] :
    IsSeparableAlgebraicallyMaximal K ↔ ∀ f : Polynomial K, f.Separable → IsOExtremalPoly f :=
  ⟨fun hmax f hf_sep ↦ Classical.byContradiction fun hf ↦ by
      let := absoluteValuativeRel K; have := absoluteValuativeExtension K
      obtain ⟨ι, _, _, _, c, a, _, hpc, halg, hno, hlim, hroot, _, _⟩ := lemma14_38_O hf
      exact not_isPseudoLimit_of_separable_root hmax hpc halg hno hf_sep hlim hroot,
    fun h ↦ isSeparableAlgebraicallyMaximal_iff_forall_separable_isKExtremalPoly.mpr
      (isKExtremalPoly_of_forall_separable_isOExtremalPoly h)⟩
/-- **Kuhlmann, §14.12, "Theorem ??"** (matching §14.1; `𝒪`-extremal sufficiency without assuming
henselianity): if `(K, v)` is `𝒪`-extremal with respect to every separable `f ∈ K[X]`, then
`(K, v)` is henselian (Proposition 14.41) and separable-algebraically maximal. -/
theorem isSeparableAlgebraicallyMaximal_of_forall_separable_isOExtremalPoly
    {K : Type u} [Field K] [ValuativeRel K]
    (h : ∀ f : Polynomial K, f.Separable → IsOExtremalPoly f) :
    haveI := isHenselian_of_forall_separable_isOExtremalPoly h
    IsSeparableAlgebraicallyMaximal K := by
  have := isHenselian_of_forall_separable_isOExtremalPoly h
  exact isSeparableAlgebraicallyMaximal_iff_forall_separable_isOExtremalPoly.mpr h
end ValuativeRel
