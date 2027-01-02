/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxMaximal
public import ValuationTheory.Tame.MaximalDefectless
public import ValuationTheory.Tame.MaximalSphericallyComplete
public import ValuationTheory.Tame.Theorem14_51
public import ValuationTheory.Henselian.HenselianPart
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Helpers for Kuhlmann Examples 14.50 (§14.14)

* Every henselian valuation on `ℝ` is trivial (Corollary 10.17 / Examples 14.50).
* A maximal immediate extension of an algebraically closed valued field is algebraically
  closed (Corollary 6.45, maximal case).
* A maximal immediate extension of a countable nontrivially valued field has cardinality `𝔠`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.4 (Corollary 6.45),
  §8.5 (Lemma 8.21, Theorem 8.22), §10.2 (Corollary 10.17), §14.14 (Examples 14.50).
-/

@[expose] public section

open scoped ValuativeRel Cardinal
open ValuativeExtension

universe u

namespace ValuativeRel

private lemma exists_val_lt_one_ne_zero {K : Type*} [Field K] [ValuativeRel K]
    (hnt : ¬ IsTrivial (inferInstance : ValuativeRel K)) :
    ∃ π : K, π ≠ 0 ∧ valuation K π < 1 := by
  have hex : ∃ a : K, a ∉ 𝒪[K] := by
    by_contra hall; push Not at hall
    exact hnt ((isTrivial_iff_integer_eq_top _).mpr (eq_top_iff.mpr fun a _ ↦ hall a))
  obtain ⟨a, ha⟩ := hex
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ 𝒪[K].zero_mem)
  have hle : valuation K a⁻¹ ≤ 1 :=
    (Valuation.val_le_one_or_val_inv_le_one (valuation K) a).resolve_left
      (fun h ↦ ha (mem_integer_iff_valuation_le_one.mpr h))
  refine ⟨a⁻¹, inv_ne_zero ha0, lt_of_le_of_ne hle fun h1 ↦ ha ?_⟩
  rw [map_inv₀, inv_eq_one] at h1; exact mem_integer_iff_valuation_le_one.mpr h1.le

/-! ### 1. Every henselian valuation on `ℝ` is trivial -/

/-- Every henselian valuation on `ℝ` is trivial (Kuhlmann, Corollary 10.17 / §14.14,
Examples 14.50). -/
theorem isTrivial_of_isHenselian_real (v : ValuativeRel ℝ) [@IsHenselian ℝ _ v] :
    IsTrivial v := by
  let := v
  have : CharZero 𝓀[ℝ] := charZero_residueField_of_isSemireal
  have h2_unit : IsUnit (2 : 𝒪[ℝ]) := by
    by_contra hnu
    have hres : IsLocalRing.residue 𝒪[ℝ] ((2 : ℕ) : 𝒪[ℝ]) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (by
        rw [Nat.cast_ofNat, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; exact hnu)
    rw [map_natCast, Nat.cast_eq_zero] at hres; exact absurd hres (by decide)
  have hge_neg_one : ∀ m ∈ IsLocalRing.maximalIdeal 𝒪[ℝ], (-1 : ℝ) ≤ (m : ℝ) := by
    intro m hm
    let f : Polynomial 𝒪[ℝ] := Polynomial.X ^ 2 - Polynomial.C (1 + m)
    have hf : f.Monic := by
      have hdeg : (Polynomial.C (-(1 + m))).degree <
          (Polynomial.X ^ 2 : Polynomial 𝒪[ℝ]).degree := by
        rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      rw [show f = Polynomial.X ^ 2 + Polynomial.C (-(1 + m)) by rw [map_neg, ← sub_eq_add_neg]]
      exact (Polynomial.monic_X_pow 2).add_of_left hdeg
    have hf1 : f.eval 1 ∈ IsLocalRing.maximalIdeal 𝒪[ℝ] := by
      rw [show f.eval 1 = -m by
        dsimp only [f]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, one_pow, sub_add_cancel_left]]
      exact (IsLocalRing.maximalIdeal 𝒪[ℝ]).neg_mem hm
    have hf'1 : IsUnit (f.derivative.eval 1) := by
      rw [show f.derivative.eval 1 = 2 by
        dsimp only [f]
        rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C]; simp]
      exact h2_unit
    obtain ⟨y, hy, -⟩ := HenselianLocalRing.is_henselian f hf 1 hf1 hf'1
    have hy_O : y ^ 2 = 1 + m := sub_eq_zero.mp (by
      dsimp only [f] at hy
      simpa [Polynomial.IsRoot] using hy)
    have hy_R : (y : ℝ) ^ 2 = 1 + (m : ℝ) := by exact_mod_cast hy_O
    linarith [sq_nonneg (y : ℝ)]
  by_contra hnt
  obtain ⟨π, hπ0, hπ_lt⟩ := exists_val_lt_one_ne_zero (K := ℝ) hnt
  let x₀ : 𝒪[ℝ] := ⟨π, mem_integer_iff_valuation_le_one.mpr hπ_lt.le⟩
  have hx₀_max : x₀ ∈ IsLocalRing.maximalIdeal 𝒪[ℝ] :=
    (mem_maximalIdeal_iff_valuation_lt_one x₀).mpr hπ_lt
  let x : 𝒪[ℝ] := if (0 : ℝ) < (x₀ : ℝ) then -x₀ else x₀
  have hx_max : x ∈ IsLocalRing.maximalIdeal 𝒪[ℝ] := by
    dsimp only [x]; split_ifs
    · exact (IsLocalRing.maximalIdeal 𝒪[ℝ]).neg_mem hx₀_max
    · exact hx₀_max
  have hx_neg : (x : ℝ) < 0 := by
    dsimp only [x]; split_ifs with hpos
    · exact neg_lt_zero.mpr hpos
    · exact lt_of_le_of_ne (not_lt.mp hpos) hπ0
  obtain ⟨n, hn⟩ := Archimedean.arch (2 : ℝ) (neg_pos.mpr hx_neg)
  rw [nsmul_eq_mul, mul_neg] at hn
  have hbd := hge_neg_one ((n : 𝒪[ℝ]) * x)
    ((IsLocalRing.maximalIdeal 𝒪[ℝ]).mul_mem_left (n : 𝒪[ℝ]) hx_max)
  have hcoe : (((n : 𝒪[ℝ]) * x : 𝒪[ℝ]) : ℝ) = (n : ℝ) * (x : ℝ) := by
    change algebraMap 𝒪[ℝ] ℝ ((n : 𝒪[ℝ]) * x) = _; rw [map_mul, map_natCast]; rfl
  rw [hcoe] at hbd; linarith

/-- No non-trivial valuation on `ℝ` is henselian (Kuhlmann, §14.14, Examples 14.50). -/
theorem not_isHenselian_real_of_not_isTrivial (v : ValuativeRel ℝ) (hv : ¬ IsTrivial v) :
    ¬ @IsHenselian ℝ _ v :=
  fun h ↦ hv (@isTrivial_of_isHenselian_real v h)

/-- The henselian part of any valuation on `ℝ` is trivial (Kuhlmann, §14.14, Examples 14.50). -/
theorem isTrivial_henselianPart_real (v : ValuativeRel ℝ) : IsTrivial (henselianPart v) :=
  @isTrivial_of_isHenselian_real (henselianPart v) (isHenselian_henselianPart v)

/-! ### 2. Kuhlmann Corollary 6.45 (maximal immediate extension of an algebraically closed field) -/

private lemma pow_lt_pow_of_lt_val {K : Type*} [Field K] [ValuativeRel K]
    {a b : ValueGroupWithZero K} {n : ℕ} (hab : a < b) (hn : n ≠ 0) : a ^ n < b ^ n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ k =>
    induction k with
    | zero => simpa using hab
    | succ m ih =>
      have hb0 : 0 < b := lt_of_le_of_lt zero_le hab
      have hbm : 0 < b ^ (m + 1) := lt_of_le_of_ne zero_le (pow_ne_zero _ hb0.ne').symm
      rcases eq_or_lt_of_le (zero_le : (0 : ValueGroupWithZero K) ≤ a) with ha0 | ha0
      · rw [← ha0, zero_pow (Nat.succ_ne_zero _)]
        exact lt_of_le_of_ne zero_le (pow_ne_zero _ hb0.ne').symm
      · calc a ^ (m + 1 + 1) = a ^ (m + 1) * a := pow_succ a (m + 1)
          _ < b ^ (m + 1) * a := mul_lt_mul_of_pos_right (ih (Nat.succ_ne_zero m)) ha0
          _ < b ^ (m + 1) * b := mul_lt_mul_of_pos_left hab hbm
          _ = b ^ (m + 1 + 1) := (pow_succ b (m + 1)).symm

/-- **Kuhlmann, Corollary 6.45** (maximal case): a maximal immediate extension of an
algebraically closed valued field is algebraically closed. -/
theorem isAlgClosed_of_isMaximalField_of_isImmediate
    {F M : Type u} [Field F] [Field M] [Algebra F M]
    [ValuativeRel F] [ValuativeRel M] [ValuativeExtension F M]
    [IsAlgClosed F] (himm : IsImmediate F M) (hmax : IsMaximalField M) :
    IsAlgClosed M := by
  have hdiv : ∀ (n : ℕ), 0 < n → ∀ γ : ValueGroupWithZero M,
      ∃ δ : ValueGroupWithZero M, δ ^ n = γ := fun n hn γ ↦ by
    obtain ⟨γF, hγF⟩ := himm.1 γ; obtain ⟨x, hx⟩ := valuation_surjective (K := F) γF
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq x hn
    exact ⟨valuation M (algebraMap F M z), by
      rw [← map_pow, ← map_pow, hz, ← mapValueGroupWithZero_valuation, hx, hγF]⟩
  have : IsAlgClosed 𝓀[F] := isAlgClosed_residueField
  have : IsAlgClosed 𝓀[M] := IsAlgClosed.of_ringEquiv 𝓀[F] 𝓀[M]
    (RingEquiv.ofBijective (algebraMap 𝓀[F] 𝓀[M]) ⟨(algebraMap 𝓀[F] 𝓀[M]).injective, himm.2⟩)
  have : IsHenselian M := hmax.isHenselian
  let := absoluteValuativeRel M; have := absoluteValuativeExtension M
  have hsurj : Function.Surjective (algebraMap M (AlgebraicClosure M)) := by
    intro α
    let E : IntermediateField M (AlgebraicClosure M) := IntermediateField.adjoin M {α}
    have : Finite ({α} : Set (AlgebraicClosure M)) := Set.finite_singleton α
    have : FiniteDimensional M E := IntermediateField.finiteDimensional_adjoin fun x _ ↦
      (Algebra.IsAlgebraic.isAlgebraic (R := M) x).isIntegral
    let := ValuativeRel.comap (algebraMap E (AlgebraicClosure M))
    have : ValuativeExtension M E := ⟨fun x y ↦ by
      rw [ValuativeRel.comap_vle_iff,
        ← IsScalarTower.algebraMap_apply M E (AlgebraicClosure M),
        ← IsScalarTower.algebraMap_apply M E (AlgebraicClosure M)]
      exact ValuativeExtension.vle_iff_vle (A := M) (B := AlgebraicClosure M) x y⟩
    have hsurj_v : Function.Surjective (mapValueGroupWithZero M E) := by
      intro γ; by_cases hγ : γ = 0
      · exact ⟨0, by rw [hγ, map_zero]⟩
      let g : (ValueGroupWithZero E)ˣ := Units.mk0 γ hγ
      have : Finite (valueGroupQuotient M E) := finite_valueGroup_quotient (K := M) (L := E)
      have : Fintype (valueGroupQuotient M E) := Fintype.ofFinite _
      let n := Fintype.card (valueGroupQuotient M E)
      have hn : 0 < n := Fintype.card_pos
      have hpow1 : (QuotientGroup.mk g : valueGroupQuotient M E) ^ n = 1 := pow_card_eq_one
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow1
      obtain ⟨γM, hγM⟩ := hpow1
      obtain ⟨δ, hδ⟩ := hdiv n hn (γM : ValueGroupWithZero M)
      refine ⟨δ, ?_⟩
      have hpow_eq : (mapValueGroupWithZero M E δ) ^ n = γ ^ n := by
        rw [← map_pow, hδ]; simpa [g] using congrArg Units.val hγM
      rcases lt_trichotomy (mapValueGroupWithZero M E δ) γ with hlt | heq | hgt
      · exact absurd hpow_eq (pow_lt_pow_of_lt_val hlt hn.ne').ne
      · exact heq
      · exact absurd hpow_eq.symm (pow_lt_pow_of_lt_val hgt hn.ne').ne
    have hsurj_k : Function.Surjective (algebraMap 𝓀[M] 𝓀[E]) := by
      intro r
      have : Module.Finite 𝓀[M] 𝓀[E] := finite_residueField_extension (K := M) (L := E)
      have : Algebra.IsAlgebraic 𝓀[M] 𝓀[E] := Algebra.IsAlgebraic.of_finite 𝓀[M] 𝓀[E]
      have hmp_irr : Irreducible (minpoly 𝓀[M] r) :=
        minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (R := 𝓀[M]) r).isIntegral
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly 𝓀[M] r)
        (ne_of_gt (Polynomial.degree_pos_of_irreducible hmp_irr))
      obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr ha
      have hnot_u : ¬ IsUnit (Polynomial.X - Polynomial.C a) := fun hu ↦ by
        obtain ⟨u, _, hcu⟩ := Polynomial.isUnit_iff.mp hu
        have hdeg := congrArg Polynomial.degree hcu; rw [Polynomial.degree_X_sub_C] at hdeg
        exact not_le_of_gt (by decide : (0 : WithBot ℕ) < 1) (hdeg ▸ Polynomial.degree_C_le)
      obtain ⟨u, hu, rfl⟩ := Polynomial.isUnit_iff.mp
        ((hmp_irr.isUnit_or_isUnit hg).resolve_left hnot_u)
      have h0 := congrArg (Polynomial.aeval r) hg
      rw [minpoly.aeval, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C] at h0
      exact ⟨a, (sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_right
        ((map_ne_zero _).mpr hu.ne_zero))).symm⟩
    obtain ⟨c, hc⟩ := hmax E ⟨hsurj_v, hsurj_k⟩
      ⟨α, IntermediateField.subset_adjoin M {α} (Set.mem_singleton α)⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  exact IsAlgClosed.of_ringEquiv (AlgebraicClosure M) M (RingEquiv.ofBijective
    (algebraMap M (AlgebraicClosure M))
    ⟨(algebraMap M (AlgebraicClosure M)).injective, hsurj⟩).symm

/-! ### 3. Continuum cardinality of maximal immediate extensions -/

/-- Any nontrivially valued maximal field has cardinality at least `𝔠 = 2^ℵ₀`. -/
theorem continuum_le_mk_of_isMaximalField
    {M : Type u} [Field M] [ValuativeRel M]
    (hmax : IsMaximalField M) (hnt : ¬ IsTrivial (inferInstance : ValuativeRel M)) :
    Cardinal.continuum ≤ Cardinal.mk M := by
  classical
  obtain ⟨π, hπ0, hπ_lt⟩ := exists_val_lt_one_ne_zero (K := M) hnt
  have hpow_anti : ∀ {m n : ℕ}, m < n → valuation M (π ^ n) < valuation M (π ^ m) :=
    fun {m n} hmn ↦ by
      have hmul := mul_lt_mul_of_pos_left
        (show (valuation M π) ^ (n - m) < 1 by
          simpa using pow_lt_pow_of_lt_val hπ_lt (Nat.sub_pos_of_lt hmn).ne')
        (lt_of_le_of_ne zero_le ((valuation M).ne_zero_iff.mpr (pow_ne_zero m hπ0)).symm)
      rwa [mul_one, ← map_pow, ← map_mul, ← pow_add, Nat.add_sub_of_le hmn.le] at hmul
  have hpow_inj : Function.Injective (fun n : ℕ ↦ π ^ n) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exact absurd (congrArg (valuation M) hmn) (hpow_anti hlt).ne'
    · exact heq
    · exact absurd (congrArg (valuation M) hmn) (hpow_anti hgt).ne
  let c : Set ℕ → ℕ → M := fun f n ↦ ∑ k ∈ Finset.range n, (if k ∈ f then (1 : M) else 0) * π ^ k
  have hmono : ∀ (f : Set ℕ) {m n : ℕ}, m ≤ n →
      closedBall (c f n) (π ^ n) ⊆ closedBall (c f m) (π ^ m) := fun f {m n} hmn ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    induction d with
    | zero => simp
    | succ d ih =>
      refine Set.Subset.trans (fun y hy ↦ ?_) (ih (Nat.le_add_right m d))
      rw [mem_closedBall, (valuation M).vle_iff_le] at hy ⊢
      have h2 : valuation M (c f (m + d + 1) - c f (m + d)) ≤ valuation M (π ^ (m + d)) := by
        rw [show c f (m + d + 1) - c f (m + d) =
            (if m + d ∈ f then (1 : M) else 0) * π ^ (m + d) by
          dsimp only [c]; rw [Finset.sum_range_succ, add_sub_cancel_left]]
        split_ifs
        · rw [one_mul]
        · rw [zero_mul, map_zero]; exact zero_le
      rw [show y - c f (m + d) =
          (y - c f (m + d + 1)) + (c f (m + d + 1) - c f (m + d)) by ring]
      exact le_trans ((valuation M).map_add _ _)
        (max_le (le_trans hy (hpow_anti (Nat.lt_succ_self (m + d))).le) h2)
  let idx : M → ℕ := fun i ↦ if h : ∃ n : ℕ, π ^ n = i then h.choose else 0
  have hidx : ∀ n : ℕ, idx (π ^ n) = n := fun n ↦ by
    have hex_n : ∃ m : ℕ, π ^ m = π ^ n := ⟨n, rfl⟩
    dsimp only [idx]; simp only [hex_n, ↓reduceDIte]; exact hpow_inj hex_n.choose_spec
  have hex_pt : ∀ f : Set ℕ, ∃ x : M, ∀ n : ℕ, x ∈ closedBall (c f n) (π ^ n) := fun f ↦ by
    obtain ⟨x, hx⟩ := hmax.isSphericallyComplete (fun i ↦ c f (idx i)) (fun i ↦ π ^ (idx i))
      (fun i ↦ ⟨c f (idx i), by rw [mem_closedBall, sub_self]; exact zero_vle _⟩)
      (fun i j ↦ (le_total (idx i) (idx j)).elim (fun h ↦ Or.inr (hmono f h))
        (fun h ↦ Or.inl (hmono f h)))
    exact ⟨x, fun n ↦ by have hx' := Set.mem_iInter.mp hx (π ^ n); rwa [hidx n] at hx'⟩
  choose x hx using hex_pt
  have hx_inj : Function.Injective x := fun f g hfg ↦ by
    by_contra hne
    have hex_diff : ∃ n : ℕ, ¬ (n ∈ f ↔ n ∈ g) := by
      by_contra hall; push Not at hall; exact hne (Set.ext hall)
    let m := Nat.find hex_diff
    have hm : ¬ (m ∈ f ↔ m ∈ g) := Nat.find_spec hex_diff
    have hcm : c f m = c g m := Finset.sum_congr rfl fun k hk ↦ by
      have hiff : k ∈ f ↔ k ∈ g := not_not.mp (Nat.find_min hex_diff (Finset.mem_range.mp hk))
      simp [hiff]
    have hdiff_val : valuation M (c f (m + 1) - c g (m + 1)) = valuation M (π ^ m) := by
      rw [show c f (m + 1) - c g (m + 1) =
          ((if m ∈ f then (1 : M) else 0) - (if m ∈ g then (1 : M) else 0)) * π ^ m by
        have h1 : c f (m + 1) = c f m + (if m ∈ f then (1 : M) else 0) * π ^ m :=
          Finset.sum_range_succ _ m
        have h2 : c g (m + 1) = c g m + (if m ∈ g then (1 : M) else 0) * π ^ m :=
          Finset.sum_range_succ _ m
        rw [h1, h2, hcm]; ring]
      by_cases hf : m ∈ f
      · have hg : m ∉ g := fun hg ↦ hm ⟨fun _ ↦ hg, fun _ ↦ hf⟩; simp [hf, hg]
      · have hg : m ∈ g := by_contra fun hg ↦ hm ⟨fun h ↦ absurd h hf, fun h ↦ absurd h hg⟩
        simp [hf, hg]
    have hle : valuation M (c f (m + 1) - c g (m + 1)) ≤ valuation M (π ^ (m + 1)) := by
      rw [show c f (m + 1) - c g (m + 1) = (x g - c g (m + 1)) + (-(x f - c f (m + 1))) by
        rw [hfg]; ring]
      refine le_trans ((valuation M).map_add _ _) (max_le
        ((valuation M).vle_iff_le.mp (hx g (m + 1))) ?_)
      rw [Valuation.map_neg]; exact (valuation M).vle_iff_le.mp (hx f (m + 1))
    rw [hdiff_val] at hle; exact not_lt_of_ge hle (hpow_anti (Nat.lt_succ_self m))
  rw [← show Cardinal.mk (ULift.{u} (Set ℕ)) = Cardinal.continuum by
    rw [Cardinal.mk_uLift, Cardinal.mk_set_nat, Cardinal.lift_continuum]]
  exact Cardinal.mk_le_of_injective (hx_inj.comp ULift.down_injective)

/-- A maximal immediate extension of a countable nontrivially valued field has cardinality `𝔠`. -/
theorem mk_eq_continuum_of_countable_of_isMaximalField
    {F M : Type} [Field F] [Field M] [Algebra F M]
    [ValuativeRel F] [ValuativeRel M] [ValuativeExtension F M]
    [Countable F] (hnt : ¬ IsTrivial (inferInstance : ValuativeRel F))
    (himm : IsImmediate F M) (hmax : IsMaximalField M) :
    Cardinal.mk M = Cardinal.continuum := by
  have hntM : ¬ IsTrivial (inferInstance : ValuativeRel M) := fun hM ↦ hnt <|
    (isTrivial_iff_integer_eq_top _).mpr (eq_top_iff.mpr fun a _ ↦ by
      have haM : algebraMap F M a ∈ 𝒪[M] := (isTrivial_iff_integer_eq_top _).mp hM ▸ trivial
      rw [mem_integer_iff_vle_one (inferInstance : ValuativeRel M),
        ← map_one (algebraMap F M)] at haM
      rw [mem_integer_iff_vle_one (inferInstance : ValuativeRel F)]
      exact (ValuativeExtension.vle_iff_vle (A := F) (B := M) a 1).mp haM)
  have hle_res : Cardinal.mk 𝓀[F] ≤ ℵ₀ :=
    (Cardinal.mk_le_of_surjective (IsLocalRing.residue_surjective (R := 𝒪[F]))).trans
      ((Cardinal.mk_le_of_injective (Subtype.val_injective (p := fun x : F ↦ x ∈ 𝒪[F]))).trans
        Cardinal.mk_le_aleph0)
  have hle_val : Cardinal.mk (ValueGroupWithZero F)ˣ ≤ ℵ₀ :=
    (Cardinal.mk_le_of_injective Units.val_injective).trans
      ((Cardinal.mk_le_of_surjective (valuation_surjective (K := F))).trans
        Cardinal.mk_le_aleph0)
  exact le_antisymm
    ((card_le_of_isImmediate himm).trans ((Cardinal.power_le_power_right hle_res).trans
      ((Cardinal.power_le_power_left Cardinal.aleph0_ne_zero hle_val).trans
        Cardinal.aleph0_power_aleph0.le)))
    (continuum_le_mk_of_isMaximalField hmax hntM)

end ValuativeRel
