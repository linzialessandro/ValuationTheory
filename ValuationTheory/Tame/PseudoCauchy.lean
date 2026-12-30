/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.NestedBallAlgLimit
public import ValuationTheory.Tame.AlgebraicallyMaximal

/-!
# Pseudo-Cauchy sequences in valued fields

This file defines pseudo-Cauchy sequences, pseudo-limits, and pseudo-Cauchy sequences of algebraic
type in a valued field `(K, v)`, proves their basic properties, and establishes the Kaplansky
Theorem 3 bridge showing that a henselian valued field admitting a pseudo-Cauchy sequence with no
pseudo-limit in `K` but with a pseudo-limit in `AlgebraicClosure K` is not algebraically maximal.

Sequences are indexed by a general linear order `ι` (with `[Nonempty ι]` and `[NoMaxOrder ι]`
where needed), generalizing Kuhlmann's limit-ordinal indexing (every limit ordinal is a nonempty
linear order without maximum).

Throughout we follow Mathlib's multiplicative valuation convention: the additive inequality
`v(x) < v(y)` corresponds to `valuation K y < valuation K x`.

## Main definitions

* `ValuativeRel.IsPseudoCauchy`: `v(c j - c k) < v(c i - c j)` for `i < j < k`.
* `ValuativeRel.IsPseudoLimit`: `v(a - c j) < v(a - c i)` for `i < j` in an extension `L / K`.
* `ValuativeRel.IsPseudoLimitIn`: `v(a - c j) < v(a - c i)` for `i < j` in `K`.
* `ValuativeRel.IsAlgebraicType`: some nonzero `f ∈ K[X]` has strictly decreasing `v(f(c i))`
  eventually along `ι`.

## Main results

* `ValuativeRel.not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit`: Kaplansky [Ka] Theorem 3
  (algebraic case), proved via `NestedBalls` and Kuhlmann, §8.4, Theorem 8.28.

## References

* [I. Kaplansky, *Maximal fields with valuations*][kaplansky1942], Theorem 3.
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4 (Theorem 8.28) and §14.11.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u v

namespace ValuativeRel

/-! ### Definitions -/

/-- A sequence `c : ι → K` indexed by a linear order `ι` is **pseudo-Cauchy** if
`v(c j - c k) < v(c i - c j)` (in Mathlib's multiplicative convention) whenever `i < j < k`
(Kuhlmann, §14.11; Kaplansky [Ka]). -/
def IsPseudoCauchy {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι]
    (c : ι → K) : Prop :=
  ∀ ⦃i j k : ι⦄, i < j → j < k → valuation K (c j - c k) < valuation K (c i - c j)

/-- An element `a` of a valued field extension `L / K` is a **pseudo-limit** of `c : ι → K` if
`v(a - c j) < v(a - c i)` (in Mathlib's multiplicative convention) whenever `i < j`
(Kuhlmann, §14.11; Kaplansky [Ka]). -/
def IsPseudoLimit {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] {ι : Type*} [LinearOrder ι]
    (c : ι → K) (a : L) : Prop :=
  ∀ ⦃i j : ι⦄, i < j →
    valuation L (a - algebraMap K L (c j)) < valuation L (a - algebraMap K L (c i))

/-- An element `a ∈ K` is a **pseudo-limit** of `c : ι → K` in `K` (Kuhlmann, §14.11). -/
def IsPseudoLimitIn {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι]
    (c : ι → K) (a : K) : Prop :=
  ∀ ⦃i j : ι⦄, i < j → valuation K (a - c j) < valuation K (a - c i)

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma isPseudoLimit_self_iff {K : Type u} [Field K] [ValuativeRel K] [ValuativeExtension K K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} {a : K} :
    IsPseudoLimit c a ↔ IsPseudoLimitIn c a :=
  Iff.rfl

/-- A sequence `c : ι → K` is of **algebraic type** if some nonzero polynomial `f ∈ K[X]` has
strictly decreasing valuation `v(f(c i))` (in Mathlib's multiplicative convention) eventually along
`ι` (Kuhlmann, §14.11; Kaplansky [Ka]). -/
def IsAlgebraicType {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι]
    (c : ι → K) : Prop :=
  ∃ f : Polynomial K, f ≠ 0 ∧
    ∃ i₀ : ι, ∀ ⦃i j : ι⦄, i₀ ≤ i → i < j →
      valuation K (f.eval (c j)) < valuation K (f.eval (c i))

/-! ### Basic properties -/

/-- For a pseudo-Cauchy sequence `c`, the valuation `v(c i - c j)` depends only on `i` for `j > i`
(Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.val_sub_eq_of_lt {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} (hc : IsPseudoCauchy c)
    {i j k : ι} (hij : i < j) (hik : i < k) :
    valuation K (c i - c j) = valuation K (c i - c k) := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [show c i - c k = (c j - c k) + (c i - c j) by ring,
      Valuation.map_add_eq_of_lt_right (valuation K) (hc hij hjk)]
  · rfl
  · rw [show c i - c j = (c k - c j) + (c i - c k) by ring,
      Valuation.map_add_eq_of_lt_right (valuation K) (hc hik hkj)]

/-- If `a ∈ L` is a pseudo-limit of `c`, then `v(a - c i) = v(c i - c j)` for every `i < j`
(Kuhlmann, §14.11). -/
lemma IsPseudoLimit.val_sub_eq {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] {ι : Type*} [LinearOrder ι]
    {c : ι → K} {a : L} (ha : IsPseudoLimit c a) {i j : ι} (hij : i < j) :
    valuation L (a - algebraMap K L (c i)) =
      ValuativeExtension.mapValueGroupWithZero K L (valuation K (c i - c j)) := by
  rw [mapValueGroupWithZero_valuation]
  have hsub : algebraMap K L (c i - c j) =
      -((a - algebraMap K L (c i)) - (a - algebraMap K L (c j))) := by
    rw [map_sub]
    ring
  rw [hsub, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left (valuation L) (ha hij)]

/-- Any sequence admitting a pseudo-limit in an extension `L / K` is pseudo-Cauchy
(Kuhlmann, §14.11). -/
lemma IsPseudoLimit.isPseudoCauchy {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] {ι : Type*} [LinearOrder ι]
    {c : ι → K} {a : L} (ha : IsPseudoLimit c a) : IsPseudoCauchy c := by
  intro i j k hij hjk
  rw [← (mapValueGroupWithZero_strictMono (A := K) (B := L)).lt_iff_lt,
    ← ha.val_sub_eq hjk, ← ha.val_sub_eq hij]
  exact ha hij

/-- If `a ∈ K` is a pseudo-limit of `c` in `K`, then `v(a - c i) = v(c i - c j)` for `i < j`.
(Kuhlmann, Theorem 8.28) -/
lemma IsPseudoLimitIn.val_sub_eq {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} {a : K} (ha : IsPseudoLimitIn c a)
    {i j : ι} (hij : i < j) :
    valuation K (a - c i) = valuation K (c i - c j) := by
  have hsub : c i - c j = -((a - c i) - (a - c j)) := by ring
  rw [hsub, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left (valuation K) (ha hij)]

/-- Any sequence admitting a pseudo-limit in `K` is pseudo-Cauchy. (Kuhlmann, Theorem 8.28) -/
lemma IsPseudoLimitIn.isPseudoCauchy {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} {a : K} (ha : IsPseudoLimitIn c a) :
    IsPseudoCauchy c := by
  intro i j k hij hjk
  rw [← ha.val_sub_eq hjk, ← ha.val_sub_eq hij]
  exact ha hij

/-- A pseudo-limit in `K` lies in every closed ball `closedBall (c i) (c j - c i)` with `i < j`
(Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.mem_closedBall_of_isPseudoLimit {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} (_hc : IsPseudoCauchy c)
    {a : K} (ha : IsPseudoLimitIn c a) {i j : ι} (hij : i < j) :
    a ∈ closedBall (c i) (c j - c i) := by
  change (a - c i) ≤ᵥ (c j - c i)
  rw [(valuation K).vle_iff_le]
  exact le_of_eq (by rw [ha.val_sub_eq hij, ← neg_sub (c i) (c j), Valuation.map_neg])

/-- An element of `K` that is not a pseudo-limit of a pseudo-Cauchy sequence `c` (indexed without
maximum) is missed by some closed ball `closedBall (c i) (c j - c i)` with `i < j`
(Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.exists_not_mem_closedBall_of_not_isPseudoLimit
    {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) {a : K} (ha : ¬ IsPseudoLimitIn c a) :
    ∃ i j : ι, i < j ∧ a ∉ closedBall (c i) (c j - c i) := by
  unfold IsPseudoLimitIn at ha
  push Not at ha
  obtain ⟨i, j, hij, hle⟩ := ha
  obtain ⟨k, hjk⟩ := exists_gt j
  refine ⟨j, k, hjk, fun hmem ↦ ?_⟩
  have h1 : valuation K (c i - c j) ≤ valuation K (a - c j) := by
    rw [show c i - c j = (a - c j) - (a - c i) by ring]
    exact Valuation.map_sub_le (valuation K) le_rfl hle
  have h2 : valuation K (c j - c k) < valuation K (a - c j) :=
    (hc hij hjk).trans_le h1
  have h3 : valuation K (a - c j) ≤ valuation K (c k - c j) :=
    (valuation K).vle_iff_le.mp hmem
  rw [← neg_sub (c j) (c k), Valuation.map_neg] at h3
  exact not_lt_of_ge h3 h2

/-- A pseudo-Cauchy sequence indexed by a nonempty linear order without maximum has eventually
bounded valuation (in Mathlib's multiplicative convention, `v(c i) ≤ v(c i₀)` for `i ≥ i₀`)
(Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.eventually_val_le {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c) :
    ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → valuation K (c i) ≤ valuation K (c i₀) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨i₁, h01⟩ := exists_gt i₀
  rcases le_or_gt (valuation K (c i₀)) (valuation K (c i₁)) with hle | hlt
  · refine ⟨i₁, fun i hi ↦ ?_⟩
    rcases hi.eq_or_lt with rfl | h1i
    · exact le_rfl
    · have hsub : valuation K (c i₀ - c i₁) ≤ valuation K (c i₁) :=
        Valuation.map_sub_le (valuation K) hle le_rfl
      have hlt' : valuation K (c i - c i₁) < valuation K (c i₁) := by
        rw [← neg_sub (c i₁) (c i), Valuation.map_neg]
        exact (hc h01 h1i).trans_le hsub
      exact le_of_eq (by
        rw [show c i = (c i - c i₁) + c i₁ by ring,
          Valuation.map_add_eq_of_lt_right (valuation K) hlt'])
  · refine ⟨i₀, fun i hi ↦ ?_⟩
    rcases hi.eq_or_lt with rfl | h0i
    · exact le_rfl
    · have heq : valuation K (c i₀ - c i) = valuation K (c i₀) :=
        (hc.val_sub_eq_of_lt h0i h01).trans
          (Valuation.map_sub_eq_of_lt_left (valuation K) hlt)
      rw [show c i = c i₀ - (c i₀ - c i) by ring]
      exact Valuation.map_sub_le (valuation K) le_rfl heq.le

/-- Any pseudo-limit in `K` of a pseudo-Cauchy sequence inside the valuation ring lies in the
valuation ring (Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.mem_valuationSubring_of_isPseudoLimit {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (_hc : IsPseudoCauchy c) (hval : ∀ i : ι, valuation K (c i) ≤ 1)
    {a : K} (ha : IsPseudoLimitIn c a) :
    valuation K a ≤ 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j, hij⟩ := exists_gt i
  have hsub : valuation K (a - c i) ≤ 1 := by
    rw [ha.val_sub_eq hij]
    exact Valuation.map_sub_le (valuation K) (hval i) (hval j)
  rw [show a = (a - c i) + c i by ring]
  exact (Valuation.map_add_le_max' (valuation K) _ _).trans (max_le hsub (hval i))

/-! ### Kaplansky Theorem 3 bridge -/

/-- The closed balls `closedBall (c i) (c j - c i)` of a pseudo-Cauchy sequence are nested along
`ι` (Kuhlmann, §14.11). -/
lemma IsPseudoCauchy.closedBall_subset_of_le {K : Type u} [Field K] [ValuativeRel K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} (hc : IsPseudoCauchy c)
    {i₁ j₁ i₂ j₂ : ι} (hij₁ : i₁ < j₁) (hij₂ : i₂ < j₂) (h12 : i₁ ≤ i₂) :
    closedBall (c i₂) (c j₂ - c i₂) ⊆ closedBall (c i₁) (c j₁ - c i₁) := by
  intro z hz
  change (z - c i₁) ≤ᵥ (c j₁ - c i₁)
  rw [(valuation K).vle_iff_le]
  have hz' : valuation K (z - c i₂) ≤ valuation K (c j₂ - c i₂) :=
    (valuation K).vle_iff_le.mp hz
  have hval_eq (a b : ι) : valuation K (c b - c a) = valuation K (c a - c b) := by
    rw [← neg_sub (c a) (c b), Valuation.map_neg]
  rcases h12.eq_or_lt with rfl | hlt
  · rw [hval_eq i₁ j₁, ← hc.val_sub_eq_of_lt hij₂ hij₁, ← hval_eq i₁ j₂]
    exact hz'
  · have hrad : valuation K (c j₂ - c i₂) ≤ valuation K (c j₁ - c i₁) := by
      rw [hval_eq i₂ j₂, hval_eq i₁ j₁, ← hc.val_sub_eq_of_lt hlt hij₁]
      exact (hc hlt hij₂).le
    have hcen : valuation K (c i₂ - c i₁) ≤ valuation K (c j₁ - c i₁) :=
      le_of_eq (by rw [hval_eq i₁ i₂, hval_eq i₁ j₁, hc.val_sub_eq_of_lt hlt hij₁])
    rw [show z - c i₁ = (z - c i₂) + (c i₂ - c i₁) by ring]
    exact (Valuation.map_add_le_max' (valuation K) _ _).trans
      (max_le (hz'.trans hrad) hcen)

/-- A pseudo-limit in `AlgebraicClosure K` lies in every extended ball
`algClosedBall (c i) (c j - c i)` with `i < j`. (Kuhlmann, Theorem 8.28) -/
lemma IsPseudoLimit.mem_algClosedBall {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {ι : Type*} [LinearOrder ι] {c : ι → K} {α : AlgebraicClosure K}
    (hα : letI := absoluteValuativeRel K
      haveI := absoluteValuativeExtension K
      IsPseudoLimit c α) {i j : ι} (hij : i < j) :
    α ∈ algClosedBall (c i) (c j - c i) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  change (α - algebraMap K (AlgebraicClosure K) (c i)) ≤ᵥ
    algebraMap K (AlgebraicClosure K) (c j - c i)
  rw [(valuation (AlgebraicClosure K)).vle_iff_le]
  refine le_of_eq ?_
  rw [IsPseudoLimit.val_sub_eq hα hij, mapValueGroupWithZero_valuation,
    ← neg_sub (c i) (c j), map_neg, Valuation.map_neg]

/-- **Kaplansky [Ka] Theorem 3** (algebraic case; Kuhlmann, §14.11 and §8.4 Theorem 8.28): if a
henselian valued field `K` admits a pseudo-Cauchy sequence with no pseudo-limit in `K` that has a
pseudo-limit in `AlgebraicClosure K`, then `K` is not algebraically maximal. -/
theorem not_isAlgebraicallyMaximal_of_isPseudoCauchy_algLimit
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    {ι : Type*} [LinearOrder ι] [Nonempty ι] [NoMaxOrder ι]
    {c : ι → K} (hc : IsPseudoCauchy c)
    (hno : ∀ a : K, ¬ IsPseudoLimitIn c a)
    {α : AlgebraicClosure K}
    (hα : letI := absoluteValuativeRel K
      haveI := absoluteValuativeExtension K
      IsPseudoLimit c α) :
    ¬ IsAlgebraicallyMaximal K := by
  intro hmax
  have hmiss : ∀ x : K, ∃ i j : ι, i < j ∧ x ∉ closedBall (c i) (c j - c i) :=
    fun x ↦ hc.exists_not_mem_closedBall_of_not_isPseudoLimit (hno x)
  let ix : K → ι := fun x ↦ Classical.choose (hmiss x)
  let jx : K → ι := fun x ↦ Classical.choose (Classical.choose_spec (hmiss x))
  have hspec : ∀ x : K, ix x < jx x ∧ x ∉ closedBall (c (ix x)) (c (jx x) - c (ix x)) :=
    fun x ↦ Classical.choose_spec (Classical.choose_spec (hmiss x))
  let B : NestedBalls K :=
    { centre := fun x ↦ c (ix x)
      radius := fun x ↦ c (jx x) - c (ix x)
      nonempty := fun x ↦ ⟨c (ix x), by
        change (c (ix x) - c (ix x)) ≤ᵥ (c (jx x) - c (ix x))
        simp⟩
      nested := fun x y ↦ by
        rcases le_total (ix x) (ix y) with hle | hle
        · exact Or.inr (hc.closedBall_subset_of_le (hspec x).1 (hspec y).1 hle)
        · exact Or.inl (hc.closedBall_subset_of_le (hspec y).1 (hspec x).1 hle) }
  have hempty : (⋂ x, closedBall (B.centre x) (B.radius x)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact (hspec x).2 (hx x)
  have hlim : B.HasAlgLimit :=
    ⟨α, fun x ↦ IsPseudoLimit.mem_algClosedBall hα (hspec x).1⟩
  obtain ⟨α₀, hα₀, hmin⟩ := B.exists_minDegree_algLimit hlim
  have himm := B.isImmediate_adjoin_algLimit hα₀ hmin
  have hbot : K⟮α₀⟯ = ⊥ := hmax K⟮α₀⟯ himm
  apply B.adjoin_algLimit_not_surjective hempty hα₀ hmin
  intro ⟨x, hx⟩
  have hxbot : x ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := hbot ▸ hx
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hxbot
  exact ⟨a, Subtype.ext ha⟩

end ValuativeRel
