/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_33Field
public import ValuationTheory.Tame.Example14_30Approx
public import ValuationTheory.Tame.InseparablyDefectless
public import ValuationTheory.Defect.Basic

/-!
# Example 14.33: Purely inseparable defect extension `K(η) / K` (Kuhlmann, §14.9)

Formalizes the purely inseparable extension `η^p = 1/t` over `K = k(a_i | i ∈ ℕ)` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.33** (p. 378): partial sums
`c_n = ∑_{i < n} a_i`, `dist(η, K) = 0⁻` (unattained infimum `1 < v(η - b)`), immediate
degree-`p` purely inseparable defect extension with unique valuation extension and `defect = p`,
and `¬ IsInseparablyDefectless K`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.33 (p. 378).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Eta

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

/-! ### Partial sums `c_n = ∑_{i < n} a_i` -/

/-- The `n`-th partial sum `c_n = ∑_{i < n} a_i` in `example14_33Field k p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
noncomputable def example14_33PartialSum (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ) : example14_33Field k p :=
  ∑ i ∈ Finset.range n, example14_33SeqInField k p i

/-- The `n`-th partial sum `c_n` lies in the `n`-th level `K_n`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33PartialSum_mem_level (n : ℕ) :
    (example14_33PartialSum k p n).1 ∈ example14_33Level k p n := by
  induction n with
  | zero =>
    rw [example14_33PartialSum, Finset.sum_range_zero]
    exact zero_mem (example14_33Level k p 0)
  | succ n ih =>
    rw [example14_33PartialSum, Finset.sum_range_succ]
    exact add_mem (example14_33Level_mono k p (Nat.le_succ n) ih) (example14_33Seq_mem_level k p n)

/-- For every `n`, `c_{n+1} ^ p = 1 / t + a_n` in `example14_33Field k p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem example14_33PartialSum_succ_pow (n : ℕ) :
    (example14_33PartialSum k p (n + 1)) ^ p =
      algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ + example14_33SeqInField k p n := by
  have := charP_example14_33Field k p
  induction n with
  | zero =>
    have h0 : example14_33SeqInField k p 0 ^ p - example14_33SeqInField k p 0 =
        algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ :=
      Subtype.ext (example14_33Seq_zero k p)
    rw [example14_33PartialSum, zero_add, Finset.sum_range_one]
    exact eq_add_of_sub_eq h0
  | succ n ih =>
    have hs : example14_33SeqInField k p (n + 1) ^ p - example14_33SeqInField k p (n + 1) =
        -(example14_33SeqInField k p n) :=
      Subtype.ext (example14_33Seq_succ k p n)
    rw [example14_33PartialSum, Finset.sum_range_succ, add_pow_char, ← example14_33PartialSum,
      ih, eq_add_of_sub_eq hs]
    ring

/-! ### Purely inseparable extension `K₀(η) / K₀` with `η ^ p = 1 / t` -/

/-- Any `p`-th root `η` of `1 / t` in `AlgebraicClosure K₀` does not lie in `K₀`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem not_mem_example14_33Field_of_pow_eq_inv_X {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    η ∉ (⊥ : IntermediateField K₀ Kbar) := by
  have := charP_ratFunc k p
  have : ExpChar (RatFunc k) p := .prime hp.out
  have := charP_example14_33Field k p
  have := isSeparable_example14_33Field k p
  intro hmem
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp hmem
  have hxp : x ^ p = algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ :=
    (algebraMap K₀ Kbar).injective
      ((map_pow (algebraMap K₀ Kbar) x p).trans ((congrArg (· ^ p) hx).trans hη))
  have : IsPurelyInseparable (RatFunc k) (RatFunc k)⟮x⟯ := by
    let S : IntermediateField (RatFunc k) K₀ :=
      { carrier := { z | z ^ p ∈ (⊥ : IntermediateField (RatFunc k) K₀) }
        mul_mem' := fun hx' hy' ↦ by simp only [Set.mem_ofPred_eq, mul_pow]; exact mul_mem hx' hy'
        one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
        add_mem' := fun hx' hy' ↦ by
          simp only [Set.mem_ofPred_eq, add_pow_char]; exact add_mem hx' hy'
        zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.out.ne_zero]; exact zero_mem _
        algebraMap_mem' := fun r ↦ by
          simp only [Set.mem_ofPred_eq, ← map_pow]; exact IntermediateField.algebraMap_mem _ _
        inv_mem' := fun _ hx' ↦ by simp only [Set.mem_ofPred_eq, inv_pow]; exact inv_mem hx' }
    have hle : (RatFunc k)⟮x⟯ ≤ S :=
      adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨RatFunc.X⁻¹, hxp.symm⟩)
    rw [isPurelyInseparable_iff_pow_mem (RatFunc k) p]
    intro y
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hle y.2)
    exact ⟨1, c, Subtype.ext (by rw [pow_one]; exact hc)⟩
  have : Algebra.IsSeparable (RatFunc k) (RatFunc k)⟮x⟯ :=
    (isSeparable_adjoin_iff_isSeparable (F := RatFunc k) (E := K₀)).mpr
      fun y _ ↦ Algebra.IsSeparable.isSeparable (RatFunc k) y
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
    (IntermediateField.eq_bot_of_isPurelyInseparable_of_isSeparable (RatFunc k)⟮x⟯ ▸
      mem_adjoin_simple_self (RatFunc k) x)
  have hcp : c ^ p = RatFunc.X⁻¹ :=
    (algebraMap (RatFunc k) K₀).injective (by rw [map_pow, hc, hxp])
  let := ratFuncValuativeRel k
  exact (ratFunc_inv_X_val_props k (p := p)).2 c (by rw [← map_pow, hcp])

/-- `K₀(η) / K₀` is purely inseparable (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem isPurelyInseparable_example14_33Field_eta {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    IsPurelyInseparable K₀ K₀⟮η⟯ := by
  have := charP_example14_33Field k p
  have : ExpChar K₀ p := .prime hp.out
  have hle : K₀⟮η⟯ ≤ pthRootField K₀ :=
    adjoin_simple_le_iff.mpr (mem_pthRootField.mpr (IntermediateField.mem_bot.mpr ⟨_, hη.symm⟩))
  rw [isPurelyInseparable_iff_pow_mem K₀ p]
  intro z
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp (hle z.2))
  exact ⟨1, c, Subtype.ext (by rw [pow_one]; exact hc)⟩

/-- `[K₀(η) : K₀] = p` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem finrank_example14_33Field_eta {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    Module.finrank K₀ K₀⟮η⟯ = p := by
  have := charP_example14_33Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  let a : K₀ := algebraMap (RatFunc k) K₀ RatFunc.X⁻¹
  let q : K₀[X] := minpoly K₀ η
  have hint : IsIntegral K₀ η := Algebra.IsIntegral.isIntegral η
  have hdvd : q ∣ X ^ p - C a := minpoly.dvd K₀ η (by simp [a, hη])
  have hpow_eq : (X ^ p - C a).map (algebraMap K₀ Kbar) = (X - C η) ^ p := by
    have hadd : (X - C η) ^ p + (C η) ^ p = X ^ p := by
      rw [← add_pow_char, sub_add_cancel]
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hη, map_pow,
      eq_sub_of_add_eq hadd]
  have hpow_dvd : ∀ (n : ℕ) (r : Kbar[X]), r.Monic → r ∣ (X - C η) ^ n →
      ∃ d ≤ n, r = (X - C η) ^ d := by
    intro n
    induction n with
    | zero =>
      intro r hr hd
      have h0 : r.natDegree = 0 := by simpa using natDegree_le_of_dvd hd one_ne_zero
      refine ⟨0, le_rfl, ?_⟩
      rw [eq_C_of_natDegree_eq_zero h0, show r.coeff 0 = r.leadingCoeff by rw [leadingCoeff, h0],
        hr.leadingCoeff, map_one, pow_zero]
    | succ n ih =>
      intro r hr hd
      by_cases hdeg : r.degree = 0
      · have h0 : r.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.le
        refine ⟨0, Nat.zero_le _, ?_⟩
        rw [eq_C_of_natDegree_eq_zero h0, show r.coeff 0 = r.leadingCoeff by rw [leadingCoeff, h0],
          hr.leadingCoeff, map_one, pow_zero]
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root r hdeg
        have hz' : ((X - C η) ^ (n + 1)).IsRoot z := by
          obtain ⟨t, ht⟩ := hd
          simp [IsRoot, ht, hz.eq_zero]
        have hzeq : z = η := by
          by_contra hne
          exact pow_ne_zero (n + 1) (sub_ne_zero.mpr hne) (by simpa [IsRoot] using hz')
        obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr (hzeq ▸ hz)
        have hs_monic : s.Monic := by
          have := congrArg leadingCoeff hs
          rw [hr.leadingCoeff, leadingCoeff_mul, (monic_X_sub_C η).leadingCoeff, one_mul] at this
          exact this.symm
        have hsd : s ∣ (X - C η) ^ n := by
          rw [hs, pow_succ'] at hd
          exact (mul_dvd_mul_iff_left (monic_X_sub_C η).ne_zero).mp hd
        obtain ⟨d, hdn, rfl⟩ := ih s hs_monic hsd
        exact ⟨d + 1, Nat.succ_le_succ hdn, by rw [hs, pow_succ']⟩
  obtain ⟨d, hd_le, hmap⟩ := hpow_dvd p (q.map (algebraMap K₀ Kbar))
    ((minpoly.monic hint).map _) (hpow_eq ▸ Polynomial.map_dvd (algebraMap K₀ Kbar) hdvd)
  have hd_eq : q.natDegree = d := by
    rw [← natDegree_map_eq_of_injective (algebraMap K₀ Kbar).injective, hmap, natDegree_pow,
      natDegree_X_sub_C, mul_one]
  rw [IntermediateField.adjoin.finrank hint, hd_eq]
  refine le_antisymm hd_le (not_lt.mp fun hd_lt ↦ ?_)
  have hd_pos : 0 < d := hd_eq ▸ minpoly.natDegree_pos hint
  have hηd : η ^ d = algebraMap K₀ Kbar ((-1) ^ d * q.coeff 0) := by
    have h0 : (-η) ^ d = algebraMap K₀ Kbar (q.coeff 0) := by
      have hev := congrArg (eval 0) hmap
      simp only [eval_map, eval₂_at_zero, eval_pow, eval_sub, eval_X, eval_C, zero_sub] at hev
      exact hev.symm
    rw [map_mul, map_pow, map_neg, map_one, ← h0, ← mul_pow, neg_one_mul, neg_neg]
  have hcop : Nat.Coprime d p :=
    (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd_pos hd_lt)).symm
  have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d p + (p : ℤ) * Nat.gcdB d p := by
    have h := Nat.gcd_eq_gcd_ab d p
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hη0 : η ≠ 0 := fun h0 ↦
    not_mem_example14_33Field_of_pow_eq_inv_X hη (h0 ▸ zero_mem _)
  let b : K₀ := (-1) ^ d * q.coeff 0
  have hη_eq : η = algebraMap K₀ Kbar (b ^ Nat.gcdA d p * a ^ Nat.gcdB d p) := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← hηd, ← hη, ← zpow_natCast η d, ← zpow_natCast η p,
      ← zpow_mul, ← zpow_mul, ← zpow_add₀ hη0, ← hbez, zpow_one]
  exact not_mem_example14_33Field_of_pow_eq_inv_X hη
    (IntermediateField.mem_bot.mpr ⟨_, hη_eq.symm⟩)

/-- The valuation on `K₀` extends uniquely to `K₀(η)`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem subsingleton_extensions_example14_33Field_eta {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := example14_33FieldValuativeRel k p; Subsingleton (extensions K₀ K₀⟮η⟯) := by
  let := example14_33FieldValuativeRel k p
  have := charP_example14_33Field k p
  have hle : K₀⟮η⟯ ≤ pthRootField K₀ :=
    adjoin_simple_le_iff.mpr (mem_pthRootField.mpr (IntermediateField.mem_bot.mpr ⟨_, hη.symm⟩))
  refine ⟨fun w₁ w₂ ↦ Subtype.ext (ValuativeRel.ext (funext₂ fun x y ↦ propext ?_))⟩
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp (hle x.2))
  obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp (hle y.2))
  have hxp : x ^ p = algebraMap K₀ K₀⟮η⟯ a := Subtype.ext ha.symm
  have hyp : y ^ p = algebraMap K₀ K₀⟮η⟯ b := Subtype.ext hb.symm
  have hiff (w : extensions K₀ K₀⟮η⟯) : w.1.vle x y ↔ a ≤ᵥ b := by
    let := w.1; have : ValuativeExtension K₀ K₀⟮η⟯ := w.2
    rw [← ValuativeExtension.vle_iff_vle (A := K₀) (B := K₀⟮η⟯), ← hxp, ← hyp,
      show w.1.vle x y ↔ x ≤ᵥ y from Iff.rfl, (valuation K₀⟮η⟯).vle_iff_le,
      (valuation K₀⟮η⟯).vle_iff_le, map_pow, map_pow]
    exact ⟨fun h ↦ pow_le_pow_left₀ zero_le h p, fun h ↦ le_of_not_gt fun hlt ↦
      not_lt_of_ge h (lt_of_le_of_ne (pow_le_pow_left₀ zero_le hlt.le p) fun heq ↦
        hlt.ne' ((pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp heq.symm))⟩
  exact (hiff w₁).trans (hiff w₂).symm

/-- When `k` is algebraically closed, `K₀(η) / K₀` is an immediate extension
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem isImmediate_example14_33Field_eta [IsAlgClosed k] {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (v : letI := example14_33FieldValuativeRel k p; extensions K₀ K₀⟮η⟯) :
    letI := example14_33FieldValuativeRel k p; letI := v.1
    haveI : ValuativeExtension K₀ K₀⟮η⟯ := v.2; ValuativeExtension.IsImmediate K₀ K₀⟮η⟯ := by
  let := example14_33FieldValuativeRel k p; let := v.1; have : ValuativeExtension K₀ K₀⟮η⟯ := v.2
  have := charP_example14_33Field k p
  have : FiniteDimensional K₀ K₀⟮η⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K₀) η)
  have := isAlgClosed_residueField_example14_33Field k p
  have hle : K₀⟮η⟯ ≤ pthRootField K₀ :=
    adjoin_simple_le_iff.mpr (mem_pthRootField.mpr (IntermediateField.mem_bot.mpr ⟨_, hη.symm⟩))
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := K₀⟮η⟯) γ
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (mem_pthRootField.mp (hle x.2))
    have hxp : x ^ p = algebraMap K₀ K₀⟮η⟯ c := Subtype.ext hc.symm
    have hc0 : valuation K₀ c ≠ 0 := fun h0 ↦
      pow_ne_zero p hγ0 (by
        rw [← map_pow, hxp, ← mapValueGroupWithZero_valuation (A := K₀), h0, map_zero])
    obtain ⟨δ, hδ⟩ :=
      valueGroup_example14_33Field_p_divisible k p (Units.mk0 (valuation K₀ c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp ?_⟩
    have h1 : mapValueGroupWithZero K₀ K₀⟮η⟯ δ.1 ^ p = valuation K₀⟮η⟯ x ^ p := by
      rw [← map_pow, show δ.1 ^ p = valuation K₀ c from congrArg Units.val hδ,
        mapValueGroupWithZero_valuation, ← hxp, map_pow]
    exact h1, fun y ↦ by
    have := finite_residueField_extension (K := K₀) (L := K₀⟮η⟯)
    have hint : IsIntegral 𝓀[K₀] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[K₀] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[K₀] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp (dvd_iff_isRoot.mpr hc)).resolve_left
          (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[K₀] y; rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩⟩

/-- When `k` is algebraically closed, `defect K₀⟮η⟯ v = p`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem defect_example14_33Field_eta [IsAlgClosed k] {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹))
    (v : letI := example14_33FieldValuativeRel k p; extensions K₀ K₀⟮η⟯) :
    letI := example14_33FieldValuativeRel k p; defect K₀⟮η⟯ v = (p : ℚ) := by
  let := example14_33FieldValuativeRel k p
  have := subsingleton_extensions_example14_33Field_eta hη
  have : FiniteDimensional K₀ K₀⟮η⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K₀) η)
  let := v.1; have : ValuativeExtension K₀ K₀⟮η⟯ := v.2
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
    (isImmediate_example14_33Field_eta hη v)
  rw [defect_eq_finrank_div_of_subsingleton K₀⟮η⟯ v, finrank_example14_33Field_eta hη]
  change (p : ℚ) / ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

/-! ### Distance `dist(η, K₀) = 0⁻` (unattained infimum) -/

private theorem valuation_seqInField_pow (n : ℕ) :
    letI := example14_33FieldValuativeRel k p
    1 < valuation K₀ (example14_33SeqInField k p n) ∧
      valuation K₀ (example14_33SeqInField k p n) ^ (p ^ (n + 1)) =
        valuation K₀ (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) := by
  let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p
  induction n with
  | zero =>
    have h0 : example14_33SeqInField k p 0 ^ p - example14_33SeqInField k p 0 =
        algebraMap (RatFunc k) K₀ RatFunc.X⁻¹ := Subtype.ext (example14_33Seq_zero k p)
    simpa [h0] using one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_33SeqInField k p 0) (p := p) (by
        rw [h0, ← mapValueGroupWithZero_valuation (A := RatFunc k) (B := K₀),
          ← map_one (mapValueGroupWithZero (RatFunc k) K₀)]
        exact mapValueGroupWithZero_strictMono (ratFunc_inv_X_val_props k (p := p)).1)
  | succ n ih =>
    have hs : example14_33SeqInField k p (n + 1) ^ p - example14_33SeqInField k p (n + 1) =
        -(example14_33SeqInField k p n) := Subtype.ext (example14_33Seq_succ k p n)
    have h := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier
      (x := example14_33SeqInField k p (n + 1)) (p := p) (by rw [hs, Valuation.map_neg]; exact ih.1)
    rw [hs, Valuation.map_neg] at h; exact ⟨h.1, by rw [pow_succ', pow_mul, h.2, ih.2]⟩

private theorem glb_one_of_approx
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {ϑ : Kbar}
    (happrox : letI := w.1; ∀ n : ℕ, ∃ b : K₀,
      valuation Kbar (ϑ - algebraMap K₀ Kbar b) ^ (p ^ (n + 2)) =
        valuation Kbar (algebraMap (RatFunc k) Kbar RatFunc.X⁻¹))
    {γ : letI := w.1; ValueGroupWithZero Kbar}
    (hγ : letI := w.1
      γ ∈ lowerBounds (Set.range fun b : K₀ ↦ valuation Kbar (ϑ - algebraMap K₀ Kbar b))) :
    letI := w.1; γ ≤ 1 := by
  let F := RatFunc k; let := ratFuncValuativeRel k; let := example14_33FieldValuativeRel k p
  have := valuativeExtension_example14_33Field k p; let := w.1
  have : ValuativeExtension K₀ Kbar := w.2
  have : Algebra.IsAlgebraic F K₀ := ⟨fun x ↦ by
    obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) x.1
    let g : K₀ →ₐ[F] AlgebraicClosure F := (⨆ m, example14_33Level k p m).val
    exact ⟨q, hq0, Subtype.ext (by
      change g (aeval x q) = 0; rw [← Polynomial.aeval_algHom_apply g x]; exact hq)⟩⟩
  have : Algebra.IsAlgebraic F Kbar := Algebra.IsAlgebraic.trans F K₀ Kbar
  have : ValuativeExtension F Kbar := ⟨fun x y ↦ by
    rw [IsScalarTower.algebraMap_apply F K₀ Kbar, IsScalarTower.algebraMap_apply F K₀ Kbar,
      vle_iff_vle (A := K₀), vle_iff_vle (A := F)]⟩
  by_contra hlt; push Not at hlt; obtain ⟨z, rfl⟩ := valuation_surjective (K := Kbar) γ
  let E : IntermediateField F Kbar := F⟮z⟯
  have : FiniteDimensional F E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) z).isIntegral
  let := ValuativeRel.comap (algebraMap E Kbar); have : ValuativeExtension E Kbar := of_comap E _
  have : ValuativeExtension F E := valuativeExtension_of_intermediateField E
  let zE : E := ⟨z, mem_adjoin_simple_self F z⟩
  have hzE0 : zE ≠ 0 := fun h0 ↦ not_lt_of_ge zero_le
    (by rw [show z = 0 from congrArg Subtype.val h0, map_zero] at hlt; exact hlt)
  let q : valueGroupQuotient F E :=
    QuotientGroup.mk (Units.mk0 (valuation E zE) ((Valuation.ne_zero_iff _).mpr hzE0))
  have : Finite (valueGroupQuotient F E) := finite_valueGroup_quotient (K := F) (L := E)
  let r : ℕ := orderOf q; have hqr : q ^ r = 1 := pow_orderOf_eq_one q
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqr
  obtain ⟨δ, hδ⟩ := hqr; obtain ⟨x, hx⟩ := valuation_surjective (K := F) δ.1
  have hxr : valuation Kbar (algebraMap F Kbar x) = valuation Kbar z ^ r := by
    have h2 := congrArg (mapValueGroupWithZero E Kbar)
      (show valuation E (algebraMap F E x) = valuation E zE ^ r by
        rw [← mapValueGroupWithZero_valuation (A := F) (B := E), hx]
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hδ)
    rwa [mapValueGroupWithZero_valuation (A := E) (B := Kbar),
      ← IsScalarTower.algebraMap_apply F E Kbar, map_pow,
      mapValueGroupWithZero_valuation (A := E) (B := Kbar)] at h2
  have hx_gt1 : 1 < valuation F x :=
    (mapValueGroupWithZero_strictMono (A := F) (B := Kbar)).lt_iff_lt.mp (by
      rw [map_one, mapValueGroupWithZero_valuation, hxr]; exact one_lt_pow₀ hlt (orderOf_pos q).ne')
  have ha_le : valuation Kbar (algebraMap F Kbar RatFunc.X⁻¹) ≤ valuation Kbar z ^ r := by
    have := ratFuncValuation_compatible k; let v : Valuation F ℤᵐ⁰ := Valued.v
    have hx1 : (1 : ℤᵐ⁰) < v x := by
      rwa [← map_one v, ← not_le, ← v.vle_iff_le, (valuation F).vle_iff_le, map_one, not_le]
    have hx0 : v x ≠ 0 := (lt_trans zero_lt_one hx1).ne'
    have h0 : (0 : ℤ) < WithZero.log (v x) := by
      rwa [← WithZero.exp_lt_exp, WithZero.exp_zero, WithZero.exp_log hx0]
    have hmin : valuation F RatFunc.X⁻¹ ≤ valuation F x := by
      rw [← (valuation F).vle_iff_le, v.vle_iff_le, valued_ratFunc_X_inv k, ← WithZero.exp_log hx0]
      exact WithZero.exp_le_exp.mpr (by omega)
    rw [← hxr]; have hle := (mapValueGroupWithZero_strictMono (A := F) (B := Kbar)).monotone hmin
    rwa [mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation] at hle
  obtain ⟨b, hb⟩ := happrox r
  exact not_lt_of_ge ((pow_le_pow_left₀ zero_le (hγ ⟨b, rfl⟩) _).trans (hb.le.trans ha_le))
    (pow_lt_pow_right₀ hlt
      ((Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.out.two_le r)).trans
        (Nat.pow_lt_pow_right hp.out.one_lt (by omega : r < r + 2))))

/-- For every `n`, `(η - c_{n+1}) ^ p = -a_n` in `AlgebraicClosure K₀`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem eta_sub_partialSum_succ_pow {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (n : ℕ) :
    (η - algebraMap K₀ Kbar (example14_33PartialSum k p (n + 1))) ^ p =
      -algebraMap K₀ Kbar (example14_33SeqInField k p n) := by
  have := charP_example14_33Field k p
  have := charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
  rw [sub_pow_char, hη, ← map_pow, example14_33PartialSum_succ_pow, map_add]; ring

/-- For every `n`, `v(η - c_{n+1}) ^ (p ^ (n + 2)) = v(1 / t)`
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem valuation_eta_sub_partialSum_succ_pow
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (n : ℕ) :
    letI := w.1
    valuation Kbar (η - algebraMap K₀ Kbar (example14_33PartialSum k p (n + 1))) ^ (p ^ (n + 2)) =
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := example14_33FieldValuativeRel k p; let := w.1; have : ValuativeExtension K₀ Kbar := w.2
  rw [show p ^ (n + 2) = p * p ^ (n + 1) from pow_succ' p (n + 1), pow_mul, ← map_pow,
    eta_sub_partialSum_succ_pow hη n, Valuation.map_neg, ← mapValueGroupWithZero_valuation
    (A := K₀), ← map_pow, (valuation_seqInField_pow n).2, mapValueGroupWithZero_valuation]

/-- Unattained infimum: `1 < v(η - b)` for all `b ∈ K₀` (Kuhlmann, §14.9, Example 14.33). -/
theorem one_lt_valuation_sub_example14_33Eta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) (b : K₀) :
    letI := w.1; 1 < valuation Kbar (η - algebraMap K₀ Kbar b) := by
  let := example14_33FieldValuativeRel k p; let := w.1; have : ValuativeExtension K₀ Kbar := w.2
  obtain ⟨n, hb⟩ := exists_mem_example14_33Level k p b
  let d : K₀ := example14_33PartialSum k p n - b
  have hle : valuation Kbar (algebraMap K₀ Kbar (example14_33SeqInField k p n)) ≤
      valuation Kbar (algebraMap K₀ Kbar (example14_33SeqInField k p n + d)) := by
    rw [← mapValueGroupWithZero_valuation (A := K₀), ← mapValueGroupWithZero_valuation (A := K₀)]
    refine (mapValueGroupWithZero_strictMono (A := K₀) (B := Kbar)).monotone ?_
    rcases lt_or_gt_of_ne (valuation_seq_not_mem_level k p n (x := d)
      (sub_mem (example14_33PartialSum_mem_level n) hb)) with hlt | hgt
    · rw [add_comm, Valuation.map_add_eq_of_lt_right (valuation K₀) hlt]
    · rw [Valuation.map_add_eq_of_lt_right (valuation K₀) hgt]; exact hgt.le
  have ha1 : 1 < valuation Kbar (algebraMap K₀ Kbar (example14_33SeqInField k p n)) := by
    rw [← mapValueGroupWithZero_valuation (A := K₀), ← map_one (mapValueGroupWithZero K₀ Kbar)]
    exact mapValueGroupWithZero_strictMono (valuation_seqInField_pow n).1
  have hη_lt : valuation Kbar (η - algebraMap K₀ Kbar (example14_33PartialSum k p (n + 1))) <
      valuation Kbar (algebraMap K₀ Kbar (example14_33SeqInField k p n)) := by
    by_contra hge; push Not at hge
    have h2 := pow_lt_pow_right₀ (lt_of_lt_of_le ha1 hge) hp.out.one_lt
    rw [pow_one, ← map_pow, eta_sub_partialSum_succ_pow hη n, Valuation.map_neg] at h2
    exact not_lt_of_ge hge h2
  have hsplit : η - algebraMap K₀ Kbar b =
      (η - algebraMap K₀ Kbar (example14_33PartialSum k p (n + 1))) +
        algebraMap K₀ Kbar (example14_33SeqInField k p n + d) := by
    simp only [d, example14_33PartialSum, Finset.sum_range_succ, map_add, map_sub]; ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar) (lt_of_lt_of_le hη_lt hle)]
  exact lt_of_lt_of_le ha1 hle

/-- `distance η = LowerSet.Iic 1` over `K₀`, expressing `dist(η, K₀) = 0⁻` together with
`one_lt_valuation_sub_example14_33Eta` (Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem distance_example14_33Eta
    (w : letI := example14_33FieldValuativeRel k p; extensions K₀ Kbar) {η : Kbar}
    (hη : η ^ p = algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) :
    letI := w.1; distance (K := K₀) η = LowerSet.Iic 1 := by
  let := w.1
  refine (Iic_eq_distance_iff_isGLB.mpr ⟨fun _ ⟨b, hb⟩ ↦ hb ▸
    (one_lt_valuation_sub_example14_33Eta w hη b).le, fun γ hγ ↦ ?_⟩).symm
  exact glb_one_of_approx w (fun n ↦ ⟨example14_33PartialSum k p (n + 1), by
    rw [IsScalarTower.algebraMap_apply (RatFunc k) K₀]
    exact valuation_eta_sub_partialSum_succ_pow w hη n⟩) hγ

end Eta

/-- When `k` is algebraically closed, `example14_33Field k p` is not inseparably defectless
(Kuhlmann, §14.9, Example 14.33, p. 378). -/
theorem not_isInseparablyDefectless_example14_33Field (k : Type u) [Field k] [IsAlgClosed k]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] :
    letI := example14_33FieldValuativeRel k p
    ¬ IsInseparablyDefectless (example14_33Field k p) := by
  let := example14_33FieldValuativeRel k p; intro h
  let K₀ := example14_33Field k p; let Kbar := AlgebraicClosure K₀
  let a : Kbar := algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)
  obtain ⟨η, hη_root⟩ := IsAlgClosed.exists_root (X ^ p - C a) (by
    rw [degree_eq_natDegree (monic_X_pow_sub_C a hp.out.ne_zero).ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast hp.out.ne_zero)
  have hη : η ^ p = a := sub_eq_zero.mp (by simpa [IsRoot] using hη_root)
  have : FiniteDimensional K₀ K₀⟮η⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K₀) η)
  let v : extensions K₀ K₀⟮η⟯ := Classical.choice (instNonemptyExtensions K₀ K₀⟮η⟯)
  have hp_eq : (p : ℚ) = 1 := (defect_example14_33Field_eta hη v).symm.trans
    ((isDefectlessIn_iff_forall_defect_eq_one K₀⟮η⟯).mp
      (h K₀⟮η⟯ (isPurelyInseparable_example14_33Field_eta hη)) v)
  exact hp.out.ne_one (by exact_mod_cast hp_eq)

end ValuativeRel
