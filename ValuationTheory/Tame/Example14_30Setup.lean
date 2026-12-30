/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.RatFuncTAdic
public import ValuationTheory.PurelyInseparable

/-!
# Example 14.30: perfect hull `k(t)^{1/p^∞}`, value group, and residue field (Kuhlmann, §14.9)

Formalizes the base field setup of **Kuhlmann, *Valuation Theory*, §14.9, Example 14.30**
(pp. 375–377): the perfect hull `K = k(t)^{1/p^∞}` with its unique `t`-adic valuation,
`p`-divisibility of its value group `vK`, and algebraic closedness of its residue field `𝓀[K]`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.30 (pp. 375–377).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension IsDedekindDomain.HeightOneSpectrum
open scoped ValuativeRel WithZero Pointwise RatFunc

universe u

namespace ValuativeRel

/-! ### Generic perfect hull `K = k(t)^{1/p^∞}` with unique `t`-adic valuation -/

/-- `k(t)` has characteristic `p` when `k` does. (Kuhlmann, Example 14.30) -/
theorem charP_ratFunc (k : Type u) [Field k] (p : ℕ) [CharP k p] : CharP (RatFunc k) p :=
  charP_of_injective_algebraMap (algebraMap k (RatFunc k)).injective p

/-- The perfect hull `k(t)^{1/p^∞}` (Kuhlmann, §14.9, Example 14.30). -/
noncomputable def ratFuncPerfectHull (k : Type u) [Field k] : Type u :=
  ↥(perfectClosure (RatFunc k) (AlgebraicClosure (RatFunc k)))

noncomputable instance instFieldRatFuncPerfectHull (k : Type u) [Field k] :
    Field (ratFuncPerfectHull k) := IntermediateField.toField _

noncomputable instance instAlgebraRatFuncPerfectHull (k : Type u) [Field k] :
    Algebra (RatFunc k) (ratFuncPerfectHull k) :=
  (perfectClosure (RatFunc k) (AlgebraicClosure (RatFunc k))).algebra'

private theorem isPurelyInseparable_perfectClosure {F : Type u} [Field F] :
    IsPurelyInseparable F (perfectClosure F (AlgebraicClosure F)) := inferInstance

private theorem perfectField_perfectClosure {F : Type u} [Field F] :
    PerfectField (perfectClosure F (AlgebraicClosure F)) := inferInstance

instance instIsPurelyInseparableRatFuncPerfectHull (k : Type u) [Field k] :
    IsPurelyInseparable (RatFunc k) (ratFuncPerfectHull k) :=
  isPurelyInseparable_perfectClosure (F := RatFunc k)

instance instPerfectFieldRatFuncPerfectHull (k : Type u) [Field k] :
    PerfectField (ratFuncPerfectHull k) := perfectField_perfectClosure (F := RatFunc k)

/-- The `t`-adic valuation extends uniquely to `k(t)^{1/p^∞}` (Kuhlmann, §14.9, Example 14.30). -/
theorem subsingleton_extensions_ratFuncPerfectHull (k : Type u) [Field k] {p : ℕ}
    [Fact p.Prime] [CharP k p] :
    letI := ratFuncValuativeRel k; Subsingleton (extensions (RatFunc k) (ratFuncPerfectHull k)) :=
  letI := ratFuncValuativeRel k; instSubsingletonExtensions (RatFunc k) (ratFuncPerfectHull k)

/-- Unique `t`-adic valuative relation on `k(t)^{1/p^∞}` (Kuhlmann, §14.9, Example 14.30). -/
@[instance_reducible] noncomputable def ratFuncPerfectHullValuativeRel (k : Type u) [Field k] :
    ValuativeRel (ratFuncPerfectHull k) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (ratFuncPerfectHull k))).1

/-- `k(t)^{1/p^∞}` is a valuative extension of `k(t)` (Kuhlmann, §14.9, Example 14.30). -/
theorem valuativeExtension_ratFuncPerfectHull (k : Type u) [Field k] :
    letI := ratFuncValuativeRel k; letI := ratFuncPerfectHullValuativeRel k
    ValuativeExtension (RatFunc k) (ratFuncPerfectHull k) :=
  letI := ratFuncValuativeRel k
  (Classical.choice (instNonemptyExtensions (RatFunc k) (ratFuncPerfectHull k))).2

/-- `k(t)^{1/p^∞}` has characteristic `p` when `k` does. (Kuhlmann, Example 14.30) -/
theorem charP_ratFuncPerfectHull (k : Type u) [Field k] (p : ℕ) [CharP k p] :
    CharP (ratFuncPerfectHull k) p :=
  have := charP_ratFunc k p
  charP_of_injective_algebraMap (algebraMap (RatFunc k) (ratFuncPerfectHull k)).injective p

/-- `k(t)^{1/p^∞}` is a perfect field (Kuhlmann, §14.9, Example 14.30). -/
theorem perfectField_ratFuncPerfectHull (k : Type u) [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    PerfectField (ratFuncPerfectHull k) := inferInstance

/-! ### Value group `p`-divisibility and algebraically closed residue field -/

/-- The value group of a perfect valued field of characteristic `p` is `p`-divisible.
(Kuhlmann, Example 14.30) -/
theorem valueGroup_p_divisible_of_perfectField {F : Type*} [Field F] [ValuativeRel F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [PerfectField F] (γ : (ValueGroupWithZero F)ˣ) :
    ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ p = γ := by
  have : PerfectRing F p := PerfectField.toPerfectRing p
  obtain ⟨x, hx⟩ := valuation_surjective (K := F) (γ : ValueGroupWithZero F)
  obtain ⟨y, hy⟩ := surjective_frobenius F p x
  have hy0 : y ≠ 0 := fun h0 ↦ γ.ne_zero
    (by rw [← hx, ← hy, frobenius_def, h0, zero_pow (Fact.out : p.Prime).ne_zero, map_zero])
  refine ⟨Units.mk0 (valuation F y) ((valuation F).ne_zero_iff.mpr hy0), Units.ext ?_⟩
  change valuation F y ^ p = (γ : ValueGroupWithZero F); rw [← map_pow, ← frobenius_def, hy, hx]

/-- The value group of `k(t)^{1/p^∞}` is `p`-divisible (Kuhlmann, §14.9, Example 14.30). -/
theorem valueGroup_ratFuncPerfectHull_p_divisible (k : Type u) [Field k] {p : ℕ}
    [Fact p.Prime] [CharP k p] :
    letI := ratFuncPerfectHullValuativeRel k
    ∀ γ : (ValueGroupWithZero (ratFuncPerfectHull k))ˣ,
      ∃ δ : (ValueGroupWithZero (ratFuncPerfectHull k))ˣ, δ ^ p = γ := by
  let := ratFuncPerfectHullValuativeRel k; have := charP_ratFuncPerfectHull k p
  exact valueGroup_p_divisible_of_perfectField

private theorem isAlgClosed_of_ringEquiv {k E : Type*} [Field k] [Field E] [IsAlgClosed k]
    (e : k ≃+* E) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root E fun q _ hq ↦ ?_
  have hdeg : q.degree ≠ 0 := by
    intro h0
    apply hq.1
    rw [eq_C_of_degree_eq_zero h0]
    refine isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun hc ↦ hq.ne_zero ?_)
    rw [eq_C_of_degree_eq_zero h0, hc, map_zero]
  let r := q.map e.symm.toRingHom
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root r (by rwa [degree_map_eq_of_injective e.symm.injective])
  have hmap : r.map e.toRingHom = q := by
    rw [Polynomial.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id E from
      RingHom.ext fun y ↦ e.apply_symm_apply y, Polynomial.map_id]
  have heval : (r.map e.toRingHom).eval (e x) = e (r.eval x) := by
    rw [eval_eq_sum_range, natDegree_map_eq_of_injective e.injective, eval_eq_sum_range, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_map, map_mul, map_pow]; rfl
  refine ⟨e x, by rw [← hmap, heval, hx.eq_zero, map_zero]⟩

private theorem intVal_idealX_eq_one {k : Type u} [Field k] (P : k[X]) :
    (idealX k).intValuation P = 1 ↔ P.eval 0 ≠ 0 := by
  rw [intValuation_eq_one_iff, idealX_span, Ideal.mem_span_singleton, X_dvd_iff,
    coeff_zero_eq_eval_zero]

private theorem intVal_idealX_lt_one {k : Type u} [Field k] {P : k[X]} (h : P.eval 0 = 0) :
    (idealX k).intValuation P < 1 :=
  lt_of_le_of_ne ((idealX k).intValuation_le_one P) fun h1 ↦ (intVal_idealX_eq_one P).mp h1 h

private theorem ratFunc_exists_eval_zero_ne_aux {k : Type u} [Field k] {x : RatFunc k}
    (hx : (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) x ≤ 1) :
    ∀ n (P Q : k[X]), Q ≠ 0 → Q.natDegree = n →
      x = algebraMap k[X] (RatFunc k) P / algebraMap k[X] (RatFunc k) Q →
      ∃ P' Q' : k[X], Q'.eval 0 ≠ 0 ∧
        x = algebraMap k[X] (RatFunc k) P' / algebraMap k[X] (RatFunc k) Q' := fun n ↦
  Nat.strong_induction_on n fun n ih P Q hQ0 hdeg hxeq ↦ by
    by_cases hQe : Q.eval 0 = 0
    · have hXdQ : (X : k[X]) ∣ Q := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
      obtain ⟨Q₁, rfl⟩ := hXdQ; have hQ₁0 : Q₁ ≠ 0 := right_ne_zero_of_mul hQ0
      have hXdP : X ∣ P := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]; by_contra hP0
        exact not_lt_of_ge hx (by
          rw [hxeq, map_div₀, RatFunc.v_def, RatFunc.v_def, (idealX k).valuation_of_algebraMap,
            (idealX k).valuation_of_algebraMap, (intVal_idealX_eq_one P).mpr hP0,
            lt_div_iff₀ (zero_lt_iff.mpr ((idealX k).intValuation_ne_zero (X * Q₁) hQ0)), one_mul]
          exact intVal_idealX_lt_one (by simp))
      obtain ⟨P₁, rfl⟩ := hXdP
      exact ih Q₁.natDegree (by rw [← hdeg, natDegree_mul X_ne_zero hQ₁0, natDegree_X]; omega)
        P₁ Q₁ hQ₁0 rfl (by rw [hxeq, map_mul, map_mul, mul_div_mul_left _ _
          ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr X_ne_zero)])
    · exact ⟨P, Q, hQe, hxeq⟩

/-- The residue field of `k(t)` is algebraically closed when `k` is (Kuhlmann, §14.9, Ex. 14.30). -/
theorem isAlgClosed_residueField_ratFunc (k : Type u) [Field k] [IsAlgClosed k] :
    letI := ratFuncValuativeRel k; IsAlgClosed 𝓀[RatFunc k] := by
  let := ratFuncValuativeRel k; have := ratFuncValuation_compatible k
  let v : Valuation (RatFunc k) ℤᵐ⁰ := Valued.v
  have hv_le (x : RatFunc k) : valuation (RatFunc k) x ≤ 1 ↔ v x ≤ 1 := by
    rw [← map_one (valuation (RatFunc k)), ← (valuation (RatFunc k)).vle_iff_le, v.vle_iff_le,
      map_one]
  have hC_mem (c : k) : algebraMap k (RatFunc k) c ∈ 𝒪[RatFunc k] := by
    rw [mem_integer_iff_valuation_le_one, hv_le, RatFunc.algebraMap_eq_C]
    rcases eq_or_ne c 0 with rfl | hc; exacts [by simp, by rw [valued_ratFunc_C k hc]]
  let f : k →+* 𝓀[RatFunc k] := (IsLocalRing.residue 𝒪[RatFunc k]).comp
    ((algebraMap k (RatFunc k)).codRestrict 𝒪[RatFunc k] hC_mem)
  refine isAlgClosed_of_ringEquiv (RingEquiv.ofBijective f ⟨f.injective, fun r ↦ ?_⟩)
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[RatFunc k]) r
  obtain ⟨⟨P₀, Q₀, hQ₀⟩, hPQ₀⟩ := IsLocalization.surj (nonZeroDivisors k[X]) x.1
  have hQ₀0 : Q₀ ≠ 0 := nonZeroDivisors.ne_zero hQ₀
  obtain ⟨P, Q, hQe, hxeq⟩ := ratFunc_exists_eval_zero_ne_aux ((hv_le x.1).mp x.2) Q₀.natDegree
    P₀ Q₀ hQ₀0 rfl ((eq_div_iff ((map_ne_zero_iff _
      (IsFractionRing.injective k[X] (RatFunc k))).mpr hQ₀0)).mpr hPQ₀)
  let c : k := P.eval 0 / Q.eval 0; refine ⟨c, ?_⟩; rw [← sub_eq_zero]
  change IsLocalRing.residue 𝒪[RatFunc k] ⟨algebraMap k (RatFunc k) c, hC_mem c⟩ -
    IsLocalRing.residue 𝒪[RatFunc k] x = 0
  rw [← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one,
    lt_iff_le_and_ne, hv_le, ne_eq, valuation_ratFunc_eq_one_iff, ← lt_iff_le_and_ne]
  change v (algebraMap k (RatFunc k) c - x.1) < 1
  let aF := algebraMap k[X] (RatFunc k)
  rw [← neg_sub, Valuation.map_neg, hxeq,
    show algebraMap k (RatFunc k) c = aF (C c) from
      IsScalarTower.algebraMap_apply k k[X] (RatFunc k) c,
    show aF P / aF Q - aF (C c) = aF (P - C c * Q) / aF Q by
      rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ ((map_ne_zero_iff _
        (IsFractionRing.injective k[X] (RatFunc k))).mpr fun h0 ↦ hQe (by simp [h0]))],
    map_div₀, show v = (Valued.v : Valuation (RatFunc k) ℤᵐ⁰) from rfl,
    RatFunc.v_def, RatFunc.v_def, (idealX k).valuation_of_algebraMap,
    (idealX k).valuation_of_algebraMap, (intVal_idealX_eq_one Q).mpr hQe, div_one]
  exact intVal_idealX_lt_one (by rw [eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hQe, sub_self])

private theorem isAlgClosed_residueField_of_isPurelyInseparable {F L : Type*}
    [Field F] [Field L] [Algebra F L] [ValuativeRel F] [ValuativeRel L] [ValuativeExtension F L]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p] [IsPurelyInseparable F L] [IsAlgClosed 𝓀[F]] :
    IsAlgClosed 𝓀[L] := by
  have : ExpChar F p := .prime hp.out
  have := charP_of_injective_algebraMap (algebraMap F L).injective p
  have := charP_residueField_of_charP (K := L) (p := p)
  refine isAlgClosed_of_ringEquiv (RingEquiv.ofBijective (algebraMap 𝓀[F] 𝓀[L])
    ⟨(algebraMap 𝓀[F] 𝓀[L]).injective, fun r ↦ ?_⟩)
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[L]) r
  obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem F p (y : L)
  have haO : a ∈ 𝒪[F] := by
    rw [mem_integer_iff_valuation_le_one]
    refine (mapValueGroupWithZero_strictMono (A := F) (B := L)).le_iff_le.mp ?_
    rw [map_one, mapValueGroupWithZero_valuation (A := F) (B := L), ha, map_pow]
    exact pow_le_one₀ zero_le (mem_integer_iff_valuation_le_one.mp y.2)
  have hpn : 0 < p ^ n := pow_pos hp.out.pos n
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ p ^ n - C (IsLocalRing.residue 𝒪[F] ⟨a, haO⟩)) (by
    rw [degree_eq_natDegree (monic_X_pow_sub_C _ hpn.ne').ne_zero, natDegree_X_pow_sub_C]
    exact_mod_cast hpn.ne')
  refine ⟨s, iterateFrobenius_inj 𝓀[L] p n ?_⟩; simp only [iterateFrobenius_def]
  have hs' : s ^ p ^ n = IsLocalRing.residue 𝒪[F] ⟨a, haO⟩ :=
    sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hs)
  rw [← map_pow, hs', IsLocalRing.ResidueField.algebraMap_residue,
    ← map_pow (IsLocalRing.residue 𝒪[L])]
  exact congrArg (IsLocalRing.residue 𝒪[L]) (Subtype.ext ha)

/-- `𝓀[k(t)^{1/p^∞}]` is algebraically closed when `k` is (Kuhlmann, §14.9, Example 14.30). -/
theorem isAlgClosed_residueField_ratFuncPerfectHull (k : Type u) [Field k] [IsAlgClosed k]
    {p : ℕ} [Fact p.Prime] [CharP k p] :
    letI := ratFuncPerfectHullValuativeRel k; IsAlgClosed 𝓀[ratFuncPerfectHull k] := by
  let := ratFuncValuativeRel k; let := ratFuncPerfectHullValuativeRel k
  have := valuativeExtension_ratFuncPerfectHull k; have := charP_ratFunc k p
  have := isAlgClosed_residueField_ratFunc k
  exact isAlgClosed_residueField_of_isPurelyInseparable
    (F := RatFunc k) (L := ratFuncPerfectHull k) (p := p)

end ValuativeRel
