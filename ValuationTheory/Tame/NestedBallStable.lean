/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AlgClosureBall
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Polynomials on nested balls with empty intersection

Let `B` be a nested family of closed balls of a henselian valued field
`(K, v)` with empty intersection. When no element of the algebraic closure
lies in every ball of `B` (extended to the algebraic closure), the valuation
`v (f x)` of a nonzero polynomial is eventually constant along `B`. This
file defines that eventual value, `stableVal B f`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- `i` is below `j` when the ball of `i` is contained in the ball of `j`.
(Kuhlmann, Theorem 8.28) -/
def NestedBalls.le (B : NestedBalls K) (i j : K) : Prop :=
  closedBall (B.centre i) (B.radius i) ⊆ closedBall (B.centre j) (B.radius j)

/-- The ball of `i`, extended to the algebraic closure, avoids all roots of `f`.
(Kuhlmann, Theorem 8.28) -/
def NestedBalls.Avoids (B : NestedBalls K) (i : K) (f : K[X]) : Prop :=
  ∀ r ∈ (f.map (algebraMap K K̃)).roots, r ∉ algClosedBall (B.centre i) (B.radius i)

/-- No element of the algebraic closure lies in every extended ball of `B`.
(Kuhlmann, Theorem 8.28) -/
def NestedBalls.NoAlgLimit (B : NestedBalls K) : Prop :=
  ∀ α : K̃, ∃ i, α ∉ algClosedBall (B.centre i) (B.radius i)

omit [IsHenselian K] in
/-- A common smaller ball for two indices. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_le_both (B : NestedBalls K) (i j : K) :
    ∃ k, B.le k i ∧ B.le k j := by
  rcases B.nested i j with h | h
  · exact ⟨i, subset_rfl, h⟩
  · exact ⟨j, h, subset_rfl⟩

omit [IsHenselian K] in
/-- A common smaller ball for finitely many indices. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_le_finset (B : NestedBalls K) (t : Finset K) :
    ∃ k, ∀ j ∈ t, B.le k j := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun j hj ↦ by simp at hj⟩
  | insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨m, hmk, hma⟩ := B.exists_le_both k a
    refine ⟨m, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hma
    · exact hmk.trans (hk j hj)

/-- Distances between points of a ball are bounded by its radius. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.valuation_sub_centre_le (B : NestedBalls K) {i : K} {x : K}
    (hx : x ∈ closedBall (B.centre i) (B.radius i)) :
    letI := absoluteValuativeRel K
    valuation K̃ (algebraMap K K̃ x - algebraMap K K̃ (B.centre i)) ≤
      valuation K̃ (algebraMap K K̃ (B.radius i)) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have := (mem_algClosedBall_algebraMap (c := B.centre i) (γ := B.radius i) (x := x)).mpr hx
  exact (valuation K̃).vle_iff_le.mp this

/-- If the extended ball of `i` avoids the roots of `f`, then `v (f x)` is
constant on every ball contained in the ball of `i`. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.valuation_eval_eq_of_le_of_avoids (B : NestedBalls K) {i k : K}
    {f : K[X]} (hf : f ≠ 0) (hki : B.le k i) (hi : B.Avoids i f) {x : K}
    (hx : x ∈ closedBall (B.centre k) (B.radius k)) :
    valuation K (f.eval x) = valuation K (f.eval (B.centre i)) :=
  valuation_eval_eq_of_avoids_alg_roots hf (hki hx) hi

/-- Under `NoAlgLimit`, some ball avoids the roots of a nonzero polynomial.
(Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_avoids (B : NestedBalls K) (hB : B.NoAlgLimit)
    {f : K[X]} (_hf : f ≠ 0) : ∃ i, B.Avoids i f := by
  classical
  let := absoluteValuativeRel K
  let s := (f.map (algebraMap K K̃)).roots.toFinset
  have hmiss : ∀ r ∈ s, ∃ i, r ∉ algClosedBall (B.centre i) (B.radius i) :=
    fun r _ ↦ hB r
  let idx : K̃ → K := fun r ↦ if hr : r ∈ s then Classical.choose (hmiss r hr) else 0
  obtain ⟨k, hk⟩ := B.exists_le_finset (s.image idx)
  refine ⟨k, fun r hr hrk ↦ ?_⟩
  have hrs : r ∈ s := Multiset.mem_toFinset.mpr hr
  have hidx : r ∉ algClosedBall (B.centre (idx r)) (B.radius (idx r)) := by
    have := Classical.choose_spec (hmiss r hrs)
    simpa [idx, hrs] using this
  have hle : B.le k (idx r) := hk _ (Finset.mem_image.mpr ⟨r, hrs, rfl⟩)
  refine hidx ?_
  -- radii are attained (`centre + radius`), hence monotone along nested balls
  have hrad : valuation K (B.radius k) ≤ valuation K (B.radius (idx r)) := by
    have hpt : B.centre k + B.radius k ∈ closedBall (B.centre k) (B.radius k) := by
      change (B.centre k + B.radius k - B.centre k) ≤ᵥ B.radius k
      simp
    have h1 := hle hpt
    have h2 : B.centre k ∈ closedBall (B.centre (idx r)) (B.radius (idx r)) :=
      hle (B.centre_mem k)
    have h1' : valuation K (B.centre k + B.radius k - B.centre (idx r)) ≤
        valuation K (B.radius (idx r)) := (valuation K).vle_iff_le.mp h1
    have h2' : valuation K (B.centre k - B.centre (idx r)) ≤
        valuation K (B.radius (idx r)) := (valuation K).vle_iff_le.mp h2
    have : B.radius k = (B.centre k + B.radius k - B.centre (idx r)) -
        (B.centre k - B.centre (idx r)) := by ring
    rw [this]
    exact Valuation.map_sub_le (valuation K) h1' h2'
  have := absoluteValuativeExtension K
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := K̃)
  have h1 : valuation K̃ (r - algebraMap K K̃ (B.centre k)) ≤
      valuation K̃ (algebraMap K K̃ (B.radius k)) := (valuation K̃).vle_iff_le.mp hrk
  have hck : valuation K̃ (algebraMap K K̃ (B.centre k) -
      algebraMap K K̃ (B.centre (idx r))) ≤
      valuation K̃ (algebraMap K K̃ (B.radius (idx r))) := by
    have := (mem_algClosedBall_algebraMap (c := B.centre (idx r))
      (γ := B.radius (idx r)) (x := B.centre k)).mpr
      (hle (B.centre_mem k))
    exact (valuation K̃).vle_iff_le.mp this
  have hrad' : valuation K̃ (algebraMap K K̃ (B.radius k)) ≤
      valuation K̃ (algebraMap K K̃ (B.radius (idx r))) := by
    rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
    exact hm.monotone hrad
  change (r - algebraMap K K̃ (B.centre (idx r))) ≤ᵥ
    algebraMap K K̃ (B.radius (idx r))
  rw [(valuation K̃).vle_iff_le]
  have hrw : r - algebraMap K K̃ (B.centre (idx r)) =
      (r - algebraMap K K̃ (B.centre k)) +
        (algebraMap K K̃ (B.centre k) - algebraMap K K̃ (B.centre (idx r))) := by
    ring
  rw [hrw]
  exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans
    (max_le (h1.trans hrad') hck)

/-- The eventual valuation of a polynomial along the nested family. (Kuhlmann, Theorem 8.28) -/
noncomputable def NestedBalls.stableVal (B : NestedBalls K) (f : K[X]) :
    ValueGroupWithZero K :=
  open Classical in
  if h : ∃ i, B.Avoids i f then valuation K (f.eval (B.centre h.choose)) else 0

/-- A ball below an avoiding ball computes the stable value at its centre.
(Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.stableVal_eq_of_le (B : NestedBalls K) (_hB : B.NoAlgLimit)
    {f : K[X]} (hf : f ≠ 0) {i k : K} (hi : B.Avoids i f) (hki : B.le k i) :
    B.stableVal f = valuation K (f.eval (B.centre k)) := by
  have hex : ∃ i, B.Avoids i f := ⟨i, hi⟩
  have hch : B.Avoids hex.choose f := hex.choose_spec
  have hs : B.stableVal f = valuation K (f.eval (B.centre hex.choose)) := by
    unfold NestedBalls.stableVal
    rw [dite_eq_left hex]
  rw [hs]
  obtain ⟨m, hmi, hmc⟩ := B.exists_le_both i hex.choose
  have h1 := B.valuation_eval_eq_of_le_of_avoids hf hmi hi (B.centre_mem m)
  have h2 := B.valuation_eval_eq_of_le_of_avoids hf hmc hch (B.centre_mem m)
  have h3 := B.valuation_eval_eq_of_le_of_avoids hf hki hi (B.centre_mem k)
  rw [← h2, h1, h3]

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.stableVal_ne_zero (B : NestedBalls K) (hB : B.NoAlgLimit)
    {f : K[X]} (hf : f ≠ 0) : B.stableVal f ≠ 0 := by
  obtain ⟨i, hi⟩ := B.exists_avoids hB hf
  rw [B.stableVal_eq_of_le hB hf hi (subset_rfl : B.le i i)]
  rw [ne_eq, Valuation.zero_iff]
  intro h0
  have hroot : f.IsRoot (B.centre i) := h0
  apply hi (algebraMap K K̃ (B.centre i)) ?_ ?_
  · rw [mem_roots (map_ne_zero hf), IsRoot.def, eval_map_algebraMap,
      aeval_algebraMap_apply]
    change algebraMap K K̃ (f.eval (B.centre i)) = 0
    rw [hroot, map_zero]
  · exact (mem_algClosedBall_algebraMap).mpr (B.centre_mem i)

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.stableVal_eq_zero (B : NestedBalls K) : B.stableVal 0 = 0 := by
  have hex : ∃ i, B.Avoids i 0 := ⟨0, fun r hr ↦ by simp [roots_zero] at hr⟩
  unfold NestedBalls.stableVal
  rw [dite_eq_left hex, eval_zero, map_zero]

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.stableVal_mul (B : NestedBalls K) (hB : B.NoAlgLimit)
    (f g : K[X]) : B.stableVal (f * g) = B.stableVal f * B.stableVal g := by
  by_cases hf : f = 0
  · rw [hf, zero_mul, B.stableVal_eq_zero, zero_mul]
  by_cases hg : g = 0
  · rw [hg, mul_zero, B.stableVal_eq_zero, mul_zero]
  obtain ⟨i, hi⟩ := B.exists_avoids hB hf
  obtain ⟨j, hj⟩ := B.exists_avoids hB hg
  obtain ⟨l, hl⟩ := B.exists_avoids hB (mul_ne_zero hf hg)
  obtain ⟨k₁, hk₁i, hk₁j⟩ := B.exists_le_both i j
  obtain ⟨k, hk₁, hkl⟩ := B.exists_le_both k₁ l
  have hfi := B.stableVal_eq_of_le hB hf hi (hk₁.trans hk₁i)
  have hgj := B.stableVal_eq_of_le hB hg hj (hk₁.trans hk₁j)
  have hfg := B.stableVal_eq_of_le hB (mul_ne_zero hf hg) hl hkl
  rw [hfi, hgj, hfg, eval_mul, map_mul]

/-- The stable value is computed at the centre of any ball below avoiding balls
of each nonzero polynomial among `f`, `g`, `f + g`. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.stableVal_add_le_max (B : NestedBalls K) (hB : B.NoAlgLimit)
    (f g : K[X]) : B.stableVal (f + g) ≤ max (B.stableVal f) (B.stableVal g) := by
  by_cases hfg : f + g = 0
  · rw [hfg, B.stableVal_eq_zero]
    exact zero_le
  by_cases hf : f = 0
  · subst hf
    rw [zero_add, B.stableVal_eq_zero]
    exact le_max_right _ _
  by_cases hg : g = 0
  · subst hg
    rw [add_zero, B.stableVal_eq_zero]
    exact le_max_left _ _
  obtain ⟨i, hi⟩ := B.exists_avoids hB hf
  obtain ⟨j, hj⟩ := B.exists_avoids hB hg
  obtain ⟨l, hl⟩ := B.exists_avoids hB hfg
  obtain ⟨k₁, hk₁i, hk₁j⟩ := B.exists_le_both i j
  obtain ⟨k, hk₁, hkl⟩ := B.exists_le_both k₁ l
  rw [B.stableVal_eq_of_le hB hf hi (hk₁.trans hk₁i),
    B.stableVal_eq_of_le hB hg hj (hk₁.trans hk₁j),
    B.stableVal_eq_of_le hB hfg hl hkl, eval_add]
  exact Valuation.map_add_le_max' (valuation K) _ _

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.stableVal_C (B : NestedBalls K) (hB : B.NoAlgLimit) (c : K) :
    B.stableVal (Polynomial.C c) = valuation K c := by
  by_cases hc : c = 0
  · rw [hc, Polynomial.C_0, B.stableVal_eq_zero, map_zero]
  obtain ⟨i, hi⟩ := B.exists_avoids hB (Polynomial.C_ne_zero.mpr hc)
  rw [B.stableVal_eq_of_le hB (Polynomial.C_ne_zero.mpr hc) hi
    (subset_rfl : B.le i i), eval_C]

/-- The eventual valuation, as a valuation on `K[X]`. (Kuhlmann, Theorem 8.28) -/
noncomputable def NestedBalls.polyValuation (B : NestedBalls K) (hB : B.NoAlgLimit) :
    Valuation K[X] (ValueGroupWithZero K) where
  toFun := B.stableVal
  map_one' := by simpa using B.stableVal_C hB 1
  map_mul' := B.stableVal_mul hB
  map_zero' := B.stableVal_eq_zero
  map_add_le_max' := B.stableVal_add_le_max hB

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.nonZeroDivisors_le_polyValuation (B : NestedBalls K)
    (hB : B.NoAlgLimit) :
    nonZeroDivisors K[X] ≤ (B.polyValuation hB).supp.primeCompl := by
  intro f hf
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  change B.stableVal f ≠ 0
  exact B.stableVal_ne_zero hB hf0

/-- The eventual valuation on `K(X)` induced by the nested family. (Kuhlmann, Theorem 8.28) -/
noncomputable def NestedBalls.ratFuncValuation (B : NestedBalls K)
    (hB : B.NoAlgLimit) : Valuation (RatFunc K) (ValueGroupWithZero K) :=
  (B.polyValuation hB).extendToLocalization
    (B.nonZeroDivisors_le_polyValuation hB) (RatFunc K)

/-- The valuative relation on `K(X)` induced by the nested family. (Kuhlmann, Theorem 8.28) -/
@[instance_reducible]
noncomputable def NestedBalls.ratFuncValuativeRel (B : NestedBalls K)
    (hB : B.NoAlgLimit) : ValuativeRel (RatFunc K) :=
  ValuativeRel.ofValuation (B.ratFuncValuation hB)

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.ratFuncValuation_algebraMap_polynomial (B : NestedBalls K)
    (hB : B.NoAlgLimit) (f : K[X]) :
    B.ratFuncValuation hB (algebraMap K[X] (RatFunc K) f) = B.stableVal f :=
  by
  unfold NestedBalls.ratFuncValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.ratFuncValuation_C (B : NestedBalls K) (hB : B.NoAlgLimit)
    (c : K) : B.ratFuncValuation hB (RatFunc.C c) = valuation K c := by
  rw [← RatFunc.algebraMap_C, B.ratFuncValuation_algebraMap_polynomial hB,
    B.stableVal_C hB]

/-- `K(X)` with the eventual valuation is a valuative extension of `K`. (Kuhlmann, Theorem 8.28) -/
theorem NestedBalls.ratFuncValuativeExtension (B : NestedBalls K)
    (hB : B.NoAlgLimit) :
    letI := B.ratFuncValuativeRel hB
    ValuativeExtension K (RatFunc K) := by
  let := B.ratFuncValuativeRel hB
  have := Valuation.Compatible.ofValuation (B.ratFuncValuation hB)
  refine ⟨fun a b ↦ ?_⟩
  rw [Valuation.Compatible.vle_iff_le (v := B.ratFuncValuation hB)]
  change B.ratFuncValuation hB (algebraMap K (RatFunc K) a) ≤
    B.ratFuncValuation hB (algebraMap K (RatFunc K) b) ↔ a ≤ᵥ b
  rw [RatFunc.algebraMap_eq_C, B.ratFuncValuation_C, B.ratFuncValuation_C]
  exact (valuation K).vle_iff_le.symm

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.ratFuncValuation_eq_div (B : NestedBalls K) (hB : B.NoAlgLimit)
    (φ : RatFunc K) :
    B.ratFuncValuation hB φ =
      B.stableVal φ.num / B.stableVal φ.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom φ]
  rw [map_div₀, B.ratFuncValuation_algebraMap_polynomial,
    B.ratFuncValuation_algebraMap_polynomial]

private lemma NestedBalls.valuation_eval_sub_lt_of_avoids (B : NestedBalls K) {i : K}
    {f : K[X]} (hf : f ≠ 0) (hi : B.Avoids i f) {x y : K}
    (hx : x ∈ closedBall (B.centre i) (B.radius i))
    (hy : y ∈ closedBall (B.centre i) (B.radius i)) :
    valuation K (f.eval x - f.eval y) < valuation K (f.eval y) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hx' := (valuation K̃).vle_iff_le.mp (mem_algClosedBall_algebraMap.mpr hx)
  have hy' := (valuation K̃).vle_iff_le.mp (mem_algClosedBall_algebraMap.mpr hy)
  set x' := algebraMap K K̃ x; set y' := algebraMap K K̃ y
  set c := algebraMap K K̃ (B.centre i); set ρ := algebraMap K K̃ (B.radius i)
  have hxy : valuation K̃ (x' - y') ≤ valuation K̃ ρ := by
    rw [show x' - y' = (x' - c) - (y' - c) by ring]; exact Valuation.map_sub_le _ hx' hy'
  have hmul : ∀ (a b d : ValueGroupWithZero K̃), a < b → 0 < d → a * d < b * d :=
    fun _ _ d h hd ↦
      lt_of_le_of_ne (mul_le_mul_left h.le d) fun e ↦
        h.ne (mul_right_cancel₀ (ne_of_gt hd) e)
  have hmain : ∀ n (g : K̃[X]), g ≠ 0 →
      (∀ r ∈ g.roots, r ∉ algClosedBall (B.centre i) (B.radius i)) → g.natDegree = n →
      valuation K̃ (g.eval x' - g.eval y') < valuation K̃ (g.eval y') := by
    intro n; induction n with
    | zero =>
      intro g hg _ hn; have hC := eq_C_of_natDegree_eq_zero hn
      rw [hC, eval_C, eval_C, sub_self, map_zero]
      exact lt_of_le_of_ne zero_le fun h0 ↦
        hg (by rw [hC, (Valuation.zero_iff (valuation K̃)).mp h0.symm, map_zero])
    | succ n ih =>
      intro g hg hav hn
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g
        (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr hr; have hh := right_ne_zero_of_mul hg
      have hih := ih h hh (fun r' hr' ↦ hav r' <| by
        rw [mem_roots hg, IsRoot.def, eval_mul, IsRoot.def.mp ((mem_roots hh).mp hr'), mul_zero])
        (by rw [natDegree_mul (X_sub_C_ne_zero r) hh, natDegree_X_sub_C] at hn; omega)
      have hxy_lt : valuation K̃ (x' - y') < valuation K̃ (y' - r) := hxy.trans_lt <|
        lt_of_not_ge fun hle ↦ hav r ((mem_roots hg).mpr hr) <| (valuation K̃).vle_iff_le.mpr <|
          show valuation K̃ (r - c) ≤ valuation K̃ ρ by
            rw [show r - c = (y' - c) - (y' - r) by ring]; exact Valuation.map_sub_le _ hy' hle
      have hle_hx : valuation K̃ (h.eval x') ≤ valuation K̃ (h.eval y') := by
        rw [show h.eval x' = (h.eval x' - h.eval y') + h.eval y' by ring]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hih.le le_rfl)
      have hdiff : ((X - C r) * h).eval x' - ((X - C r) * h).eval y' =
          (x' - y') * h.eval x' + (y' - r) * (h.eval x' - h.eval y') := by
        simp only [eval_mul, eval_sub, eval_X, eval_C]; ring
      rw [hdiff]
      conv_rhs => rw [eval_mul, eval_sub, eval_X, eval_C]
      rw [map_mul]
      refine (Valuation.map_add_le_max' (valuation K̃) _ _).trans_lt (max_lt ?_ ?_)
      · change valuation K̃ ((x' - y') * h.eval x') < _
        rw [Valuation.map_mul]
        exact (mul_le_mul_right hle_hx _).trans_lt (hmul _ _ _ hxy_lt (lt_of_le_of_lt zero_le hih))
      · change valuation K̃ ((y' - r) * (h.eval x' - h.eval y')) < _
        rw [Valuation.map_mul, mul_comm, mul_comm ((valuation K̃) (y' - r))]
        exact hmul _ _ _ hih (lt_of_le_of_lt zero_le hxy_lt)
  have hev : ∀ z : K, (f.map (algebraMap K K̃)).eval (algebraMap K K̃ z) =
      algebraMap K K̃ (f.eval z) := fun z ↦ by
    rw [eval_map_algebraMap, aeval_algebraMap_apply]
    rfl
  have hlt : valuation K̃ (algebraMap K K̃ (f.eval x - f.eval y)) <
      valuation K̃ (algebraMap K K̃ (f.eval y)) := by
    simpa only [x', y', hev, map_sub] using
      hmain _ (f.map (algebraMap K K̃)) (map_ne_zero hf) hi rfl
  rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation] at hlt
  exact (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt.mp hlt

/-- **Kuhlmann, Theorem 8.28** (converse, transcendental case): if no element of
the algebraic closure lies in every extended ball, then `K(X)` is an immediate
extension of `K`. -/
theorem NestedBalls.isImmediate_ratFunc (B : NestedBalls K) (hB : B.NoAlgLimit) :
    letI := B.ratFuncValuativeRel hB
    haveI := B.ratFuncValuativeExtension hB
    IsImmediate K (RatFunc K) := by
  let := B.ratFuncValuativeRel hB; have := B.ratFuncValuativeExtension hB
  have := Valuation.Compatible.ofValuation (B.ratFuncValuation hB)
  rw [isImmediate_iff_forall_exists_valuation_sub_lt]
  intro φ hφ
  have hp : φ.num ≠ 0 := fun h0 ↦
    hφ (by rw [← RatFunc.num_div_denom φ, h0, map_zero, zero_div])
  have hq : φ.denom ≠ 0 := RatFunc.denom_ne_zero φ
  obtain ⟨i, hi⟩ := B.exists_avoids hB hp
  obtain ⟨j, hj⟩ := B.exists_avoids hB hq
  obtain ⟨k, hki, hkj⟩ := B.exists_le_both i j
  have hp_val := B.stableVal_eq_of_le hB hp hi hki
  have hq_val := B.stableVal_eq_of_le hB hq hj hkj
  have hpa : φ.num.eval (B.centre k) ≠ 0 :=
    fun h0 ↦ B.stableVal_ne_zero hB hp (by rw [hp_val, h0, map_zero])
  have hqa : φ.denom.eval (B.centre k) ≠ 0 :=
    fun h0 ↦ B.stableVal_ne_zero hB hq (by rw [hq_val, h0, map_zero])
  set c := φ.num.eval (B.centre k) / φ.denom.eval (B.centre k)
  have hc : B.stableVal (φ.num - C c * φ.denom) < B.stableVal φ.num := by
    by_cases hr : φ.num - C c * φ.denom = 0
    · rw [hr, B.stableVal_eq_zero]
      exact lt_of_le_of_ne zero_le (B.stableVal_ne_zero hB hp).symm
    obtain ⟨l, hl⟩ := B.exists_avoids hB hr
    obtain ⟨m, hmk, hml⟩ := B.exists_le_both k l
    have hp_lt := B.valuation_eval_sub_lt_of_avoids hp hi
      ((hmk.trans hki) (B.centre_mem m)) (hki (B.centre_mem k))
    have hq_lt := B.valuation_eval_sub_lt_of_avoids hq hj
      ((hmk.trans hkj) (B.centre_mem m)) (hkj (B.centre_mem k))
    have hcq : c * φ.denom.eval (B.centre k) = φ.num.eval (B.centre k) := div_mul_cancel₀ _ hqa
    have hc_ne : valuation K c ≠ 0 := by rw [ne_eq, Valuation.zero_iff]; exact div_ne_zero hpa hqa
    have hq_term : valuation K (c * (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k))) <
        valuation K (φ.num.eval (B.centre k)) := by
      have hm : valuation K (c * (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k))) =
          valuation K c * valuation K (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k)) :=
        map_mul _ _ _
      have hm2 : valuation K (c * φ.denom.eval (B.centre k)) =
          valuation K c * valuation K (φ.denom.eval (B.centre k)) := map_mul _ _ _
      rw [hm]
      have hlt := mul_lt_mul_of_pos_left hq_lt
        (lt_of_le_of_ne zero_le (Ne.symm hc_ne))
      rw [← hm2, hcq] at hlt
      exact hlt
    rw [B.stableVal_eq_of_le hB hr hl hml, hp_val,
      show (φ.num - C c * φ.denom).eval (B.centre m) =
        (φ.num.eval (B.centre m) - φ.num.eval (B.centre k)) +
        -(c * (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k))) by
          simp only [eval_sub, eval_mul, eval_C]; rw [mul_sub, hcq]; ring]
    exact (Valuation.map_add_le_max' (valuation K) _ _).trans_lt
      (by
        have hneg : valuation K (-(c * (φ.denom.eval (B.centre m) -
            φ.denom.eval (B.centre k)))) =
            valuation K (c * (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k))) :=
          Valuation.map_neg _ _
        have key : max (valuation K (φ.num.eval (B.centre m) - φ.num.eval (B.centre k)))
            (valuation K (-(c * (φ.denom.eval (B.centre m) - φ.denom.eval (B.centre k))))) <
            valuation K (φ.num.eval (B.centre k)) := by
          rw [hneg]; exact max_lt hp_lt hq_term
        exact key)
  refine ⟨c, ?_⟩
  rw [← not_le, ← (valuation (RatFunc K)).vle_iff_le,
    Valuation.Compatible.vle_iff_le (v := B.ratFuncValuation hB), not_le, RatFunc.algebraMap_eq_C]
  have hd : algebraMap K[X] (RatFunc K) φ.denom ≠ 0 := fun h0 ↦ B.stableVal_ne_zero hB hq <|
    by rw [← B.ratFuncValuation_algebraMap_polynomial hB, h0, map_zero]
  have hsub : φ - RatFunc.C c = algebraMap K[X] (RatFunc K) (φ.num - C c * φ.denom) /
      algebraMap K[X] (RatFunc K) φ.denom := by
    have hnd : algebraMap K[X] (RatFunc K) φ.num =
        φ * algebraMap K[X] (RatFunc K) φ.denom := by
      have h := RatFunc.num_div_denom φ
      rw [div_eq_iff hd] at h
      exact h
    rw [eq_div_iff hd, sub_mul, ← RatFunc.algebraMap_C, map_sub, map_mul, hnd]
  rw [hsub, map_div₀, B.ratFuncValuation_algebraMap_polynomial,
    B.ratFuncValuation_algebraMap_polynomial, B.ratFuncValuation_eq_div,
    div_eq_mul_inv, div_eq_mul_inv]
  exact lt_of_le_of_ne (mul_le_mul_left hc.le _) fun heq ↦
    hc.ne (mul_right_cancel₀ (inv_ne_zero (B.stableVal_ne_zero hB hq)) heq)

end ValuativeRel
