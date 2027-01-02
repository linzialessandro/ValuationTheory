/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PseudoCauchy
public import ValuationTheory.Tame.ApproximationTypeAlgebraicBase

/-!
# Pseudo-Cauchy sequences: basic properties and approximation-type bridge (Kuhlmann, §8.2)

Formalizes Kuhlmann Chapter 8 §8.2 (Lemmas 8.5–8.7, Corollary 8.6) and the bridge
`toApproximationType` from pseudo-Cauchy sequences to `ApproximationType K`.
-/

@[expose] public section

open Polynomial ValuativeExtension
open scoped Polynomial ValuativeRel
universe u v

namespace ValuativeRel

section Section8_2
variable {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι] {c : ι → K}

/-- The radius `γ_i = v(c i - c j)` (`j > i`) of a pseudo-Cauchy sequence (Kuhlmann, §8.2). -/
noncomputable def IsPseudoCauchy.radius [NoMaxOrder ι] (_hc : IsPseudoCauchy c) (i : ι) :
    ValueGroupWithZero K :=
  valuation K (c i - c (Classical.choose (exists_gt i)))

/-- For `i < j`, `v(c i - c j) = hc.radius i` (Kuhlmann, §8.2). -/
lemma IsPseudoCauchy.radius_eq [NoMaxOrder ι] (hc : IsPseudoCauchy c) {i j : ι} (hij : i < j) :
    valuation K (c i - c j) = hc.radius i :=
  hc.val_sub_eq_of_lt hij (Classical.choose_spec (exists_gt i))

/-- The radii of a pseudo-Cauchy sequence are strictly decreasing (Kuhlmann, §8.2). -/
lemma IsPseudoCauchy.radius_strictAnti [NoMaxOrder ι] (hc : IsPseudoCauchy c) :
    StrictAnti hc.radius := fun _ j hij ↦ by
  obtain ⟨k, hjk⟩ := exists_gt j
  rw [← hc.radius_eq hjk, ← hc.radius_eq hij]; exact hc hij hjk

/-- Every radius of a pseudo-Cauchy sequence is nonzero (Kuhlmann, §8.2). -/
lemma IsPseudoCauchy.radius_ne_zero [NoMaxOrder ι] (hc : IsPseudoCauchy c) (i : ι) :
    hc.radius i ≠ 0 := by
  obtain ⟨j, hij⟩ := exists_gt i
  exact (lt_of_le_of_lt zero_le (hc.radius_strictAnti hij)).ne'

/-- **Kuhlmann, Lemma 8.5**: `a ∈ L` is a pseudo-limit of `c` iff `v(a - c i) = hc.radius i`. -/
lemma IsPseudoCauchy.isPseudoLimit_iff_val_sub_eq_radius [NoMaxOrder ι]
    {L : Type v} [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]
    (hc : IsPseudoCauchy c) {a : L} :
    IsPseudoLimit c a ↔
      ∀ i : ι, valuation L (a - algebraMap K L (c i)) =
        mapValueGroupWithZero K L (hc.radius i) := by
  refine ⟨fun ha i ↦ ?_, fun h i j hij ↦ ?_⟩
  · obtain ⟨j, hij⟩ := exists_gt i; rw [ha.val_sub_eq hij, hc.radius_eq hij]
  · rw [h i, h j]
    exact (mapValueGroupWithZero_strictMono (A := K) (B := L)) (hc.radius_strictAnti hij)

/-- **Kuhlmann, Lemma 8.5**: `a ∈ L` is a pseudo-limit of `c` iff `v(a - c i) ≤ hc.radius i`. -/
lemma IsPseudoCauchy.isPseudoLimit_iff_val_sub_le_radius [NoMaxOrder ι]
    {L : Type v} [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]
    (hc : IsPseudoCauchy c) {a : L} :
    IsPseudoLimit c a ↔
      ∀ i : ι, valuation L (a - algebraMap K L (c i)) ≤
        mapValueGroupWithZero K L (hc.radius i) := by
  rw [hc.isPseudoLimit_iff_val_sub_eq_radius]
  refine ⟨fun h i ↦ (h i).le, fun h i ↦ ?_⟩
  obtain ⟨j, hij⟩ := exists_gt i
  have hlt : valuation L (a - algebraMap K L (c j)) <
      valuation L (algebraMap K L (c j) - algebraMap K L (c i)) := by
    rw [← map_sub, ← mapValueGroupWithZero_valuation, ← neg_sub (c i) (c j),
      Valuation.map_neg, hc.radius_eq hij]
    exact (h j).trans_lt
      ((mapValueGroupWithZero_strictMono (A := K) (B := L)) (hc.radius_strictAnti hij))
  rw [show a - algebraMap K L (c i) =
      (a - algebraMap K L (c j)) + (algebraMap K L (c j) - algebraMap K L (c i)) by ring,
    Valuation.map_add_eq_of_lt_right (valuation L) hlt, ← map_sub,
    ← mapValueGroupWithZero_valuation, ← neg_sub (c i) (c j),
    Valuation.map_neg, hc.radius_eq hij]

/-- **Kuhlmann, Lemma 8.5 (in an extension)**: `a : L` is a pseudo-limit of `c` or `v(a - c i)`
is eventually constant. -/
lemma IsPseudoCauchy.isPseudoLimit_or_eventually_val_sub_eq [NoMaxOrder ι]
    {L : Type v} [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]
    (hc : IsPseudoCauchy c) (a : L) :
    IsPseudoLimit c a ∨
      ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i →
        valuation L (a - algebraMap K L (c i)) = valuation L (a - algebraMap K L (c i₀)) := by
  by_cases ha : IsPseudoLimit c a
  · exact Or.inl ha
  · right
    rw [hc.isPseudoLimit_iff_val_sub_le_radius] at ha; push Not at ha
    obtain ⟨i₀, hi₀⟩ := ha
    refine ⟨i₀, fun i hi ↦ hi.eq_or_lt.elim (fun h ↦ h ▸ rfl) fun hlt ↦ ?_⟩
    have hsub : valuation L (algebraMap K L (c i₀) - algebraMap K L (c i)) <
        valuation L (a - algebraMap K L (c i₀)) := by
      rw [← map_sub, ← mapValueGroupWithZero_valuation, hc.radius_eq hlt]; exact hi₀
    rw [show a - algebraMap K L (c i) =
        (algebraMap K L (c i₀) - algebraMap K L (c i)) + (a - algebraMap K L (c i₀)) by ring,
      Valuation.map_add_eq_of_lt_right (valuation L) hsub]

/-- **Kuhlmann, Lemma 8.5**: `a : K` is a pseudo-limit of `c` in `K` or `v(a - c i)` is
eventually constant. -/
lemma IsPseudoCauchy.isPseudoLimitIn_or_eventually_val_sub_eq [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) (a : K) :
    IsPseudoLimitIn c a ∨
      ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i →
        valuation K (a - c i) = valuation K (a - c i₀) := by
  have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
  exact hc.isPseudoLimit_or_eventually_val_sub_eq (L := K) a

/-- **Kuhlmann, Corollary 8.6**: `i ↦ v(c i)` is strictly decreasing or eventually constant. -/
lemma IsPseudoCauchy.strictAnti_val_or_eventually_val_eq [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) :
    StrictAnti (fun i ↦ valuation K (c i)) ∨
      ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i → valuation K (c i) = valuation K (c i₀) := by
  rcases hc.isPseudoLimitIn_or_eventually_val_sub_eq 0 with h | ⟨i₀, hi₀⟩
  · exact Or.inl fun i j hij ↦ by
      have h' := h hij; rwa [zero_sub, zero_sub, Valuation.map_neg, Valuation.map_neg] at h'
  · exact Or.inr ⟨i₀, fun i hi ↦ by
      have h' := hi₀ i hi
      rwa [zero_sub, zero_sub, Valuation.map_neg, Valuation.map_neg] at h'⟩

/-- **Kuhlmann, Lemma 8.7**: if `v(c i - c j) = γ i` for `i < j` with `γ` strictly decreasing,
then `c` is pseudo-Cauchy. -/
lemma isPseudoCauchy_of_strictAnti_radius {γ : ι → ValueGroupWithZero K}
    (hγ : StrictAnti γ) (hc : ∀ ⦃i j : ι⦄, i < j → valuation K (c i - c j) = γ i) :
    IsPseudoCauchy c := fun _ _ _ hij hjk ↦ by rw [hc hjk, hc hij]; exact hγ hij

end Section8_2

section ApproxTypeBridge
variable {K : Type u} [Field K] [ValuativeRel K] {ι : Type*} [LinearOrder ι] {c : ι → K}

private lemma isPseudoLimitIn_iff_val_sub_le_radius [NoMaxOrder ι] (hc : IsPseudoCauchy c)
    {a : K} : IsPseudoLimitIn c a ↔ ∀ i : ι, valuation K (a - c i) ≤ hc.radius i := by
  have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
  refine (hc.isPseudoLimit_iff_val_sub_le_radius (a := a)).trans
    ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi := h i; rw [IsPseudoCauchy.radius, mapValueGroupWithZero_valuation] at hi; exact hi
  · rw [IsPseudoCauchy.radius, mapValueGroupWithZero_valuation]; exact h i

private lemma val_sub_le_of_radius_le [NoMaxOrder ι] (hc : IsPseudoCauchy c)
    {i j : ι} {α : ValueGroupWithZero K} (hi : hc.radius i ≤ α) (hj : hc.radius j ≤ α) :
    valuation K (c i - c j) ≤ α := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hc.radius_eq hij]; exact hi
  · rw [sub_self, map_zero]; exact zero_le
  · rw [Valuation.map_sub_swap (valuation K) (c i) (c j), hc.radius_eq hji]; exact hj

private lemma val_sub_lt_of_radius_lt [NoMaxOrder ι] (hc : IsPseudoCauchy c)
    {i j : ι} {α : ValueGroupWithZero K} (hi : hc.radius i < α) (hj : hc.radius j < α) :
    valuation K (c i - c j) < α := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [hc.radius_eq hij]; exact hi
  · rw [sub_self, map_zero]; exact lt_of_le_of_lt zero_le hi
  · rw [Valuation.map_sub_swap (valuation K) (c i) (c j), hc.radius_eq hji]; exact hj

/-- The approximation type of a pseudo-Cauchy sequence without a pseudo-limit in `K`. -/
noncomputable def IsPseudoCauchy.toApproximationTypeOfNoLimit [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) : ApproximationType K where
  ball α := {x : K | (∃ i : ι, hc.radius i ≤ α) ∧
    ∀ i : ι, hc.radius i ≤ α → valuation K (x - c i) ≤ α}
  openBall α := {x : K | ∃ i : ι, hc.radius i < α ∧ valuation K (x - c i) < α}
  openBall_subset_ball α x hx := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_ofPred_eq.mp hx
    refine Set.mem_ofPred_eq.mpr ⟨⟨i, hi.le⟩, fun j hj ↦ ?_⟩
    rw [show x - c j = (x - c i) + (c i - c j) by ring]
    exact (Valuation.map_add_le_max' (valuation K) _ _).trans
      (max_le hxi.le (val_sub_le_of_radius_le hc hi.le hj))
  ball_subset_openBall hβα x hx := by
    obtain ⟨⟨i, hi⟩, hxi⟩ := Set.mem_ofPred_eq.mp hx
    exact Set.mem_ofPred_eq.mpr ⟨i, hi.trans_lt hβα, (hxi i hi).trans_lt hβα⟩
  ball_eq_closedBallV {α x} hx := by
    obtain ⟨⟨i, hi⟩, hxi⟩ := Set.mem_ofPred_eq.mp hx
    ext y; simp only [closedBallV, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, hy⟩ ↦ ?_, fun hyx ↦ ⟨⟨i, hi⟩, fun j hj ↦ ?_⟩⟩
    · rw [show y - x = (y - c i) - (x - c i) by ring]
      exact Valuation.map_sub_le (valuation K) (hy i hi) (hxi i hi)
    · rw [show y - c j = (y - x) + (x - c j) by ring]
      exact (Valuation.map_add_le_max' (valuation K) _ _).trans (max_le hyx (hxi j hj))
  openBall_eq_openBallV {α x} hx := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_ofPred_eq.mp hx
    ext y; simp only [openBallV, Set.mem_ofPred_eq]
    refine ⟨fun ⟨j, hj, hyj⟩ ↦ ?_, fun hyx ↦ ⟨i, hi, ?_⟩⟩
    · rw [show y - x = ((y - c j) + (c j - c i)) - (x - c i) by ring]
      exact (Valuation.map_sub (valuation K) _ _).trans_lt (max_lt
        ((Valuation.map_add_le_max' (valuation K) _ _).trans_lt
          (max_lt hyj (val_sub_lt_of_radius_lt hc hj hi))) hxi)
    · rw [show y - c i = (y - x) + (x - c i) by ring]
      exact (Valuation.map_add_le_max' (valuation K) _ _).trans_lt (max_lt hyx hxi)

open Classical in
/-- The approximation type associated to a pseudo-Cauchy sequence `c` (Kuhlmann, §8.2 / §8.6). -/
noncomputable def IsPseudoCauchy.toApproximationType [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) : ApproximationType K :=
  if h : ∃ a : K, IsPseudoLimitIn c a then
    have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
    approxType K (Classical.choose h)
  else IsPseudoCauchy.toApproximationTypeOfNoLimit hc

private lemma IsPseudoCauchy.toApproximationType_eq_of_noLimit [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ a : K, IsPseudoLimitIn c a) :
    hc.toApproximationType = IsPseudoCauchy.toApproximationTypeOfNoLimit hc := by
  simp [IsPseudoCauchy.toApproximationType, hnl]

private lemma IsPseudoCauchy.mem_toApproximationTypeOfNoLimit_ball [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) {i : ι} {α : ValueGroupWithZero K} (h : hc.radius i ≤ α) :
    c i ∈ hc.toApproximationTypeOfNoLimit.ball α :=
  Set.mem_ofPred_eq.mpr ⟨⟨i, h⟩, fun _ hj ↦ val_sub_le_of_radius_le hc h hj⟩

/-- Support of `hc.toApproximationType` when `c` has no pseudo-limit in `K`. -/
lemma IsPseudoCauchy.toApproximationType_support [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ a : K, IsPseudoLimitIn c a)
    {α : ValueGroupWithZero K} :
    α ∈ hc.toApproximationType.support ↔ ∃ i : ι, hc.radius i ≤ α := by
  rw [hc.toApproximationType_eq_of_noLimit hnl]
  refine ⟨fun h ↦ let ⟨_, hx⟩ := Set.mem_ofPred_eq.mp h; (Set.mem_ofPred_eq.mp hx).1,
    fun ⟨i, hi⟩ ↦ Set.mem_ofPred_eq.mpr
      ⟨c i, hc.mem_toApproximationTypeOfNoLimit_ball hi⟩⟩

/-- The approximation type of any pseudo-Cauchy sequence is immediate. -/
lemma IsPseudoCauchy.toApproximationType_isImmediateType [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) : hc.toApproximationType.IsImmediateType := by
  by_cases h : ∃ a : K, IsPseudoLimitIn c a
  · have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
    rw [show hc.toApproximationType = approxType K (Classical.choose h) by
      simp [IsPseudoCauchy.toApproximationType, h]]
    exact approxType_isImmediateType_algebraMap (L := K) (Classical.choose h)
  · rw [hc.toApproximationType_eq_of_noLimit h]
    refine ⟨fun x ↦ ?_, fun α _ ⟨_, hx⟩ ↦ ?_⟩
    · have hnx : ¬ IsPseudoLimitIn c x := fun hx' ↦ h ⟨x, hx'⟩
      rw [isPseudoLimitIn_iff_val_sub_le_radius hc] at hnx; push Not at hnx
      obtain ⟨i₀, hi₀⟩ := hnx
      have hconst : ∀ i : ι, i₀ ≤ i → valuation K (x - c i) = valuation K (x - c i₀) :=
        fun i hi ↦ hi.eq_or_lt.elim (fun e ↦ e ▸ rfl) fun hlt ↦ by
          have hsub : valuation K (c i₀ - c i) < valuation K (x - c i₀) := by
            rw [hc.radius_eq hlt]; exact hi₀
          rw [show x - c i = (c i₀ - c i) + (x - c i₀) by ring,
            Valuation.map_add_eq_of_lt_right (valuation K) hsub]
      refine ⟨valuation K (x - c i₀),
        Set.mem_ofPred_eq.mpr ⟨⟨i₀, hi₀.le⟩, fun j hj ↦ ?_⟩, ?_⟩
      · rcases le_or_gt i₀ j with hle | hgt
        · exact (hconst j hle).le
        · rw [show x - c j = (x - c i₀) + (c i₀ - c j) by ring]
          refine (Valuation.map_add_le_max' (valuation K) _ _).trans (max_le le_rfl ?_)
          change valuation K (c i₀ - c j) ≤ _
          rw [Valuation.map_sub_swap (valuation K) (c i₀) (c j), hc.radius_eq hgt]; exact hj
      · intro hopen
        obtain ⟨j, hj, hxj⟩ := Set.mem_ofPred_eq.mp hopen
        obtain ⟨k, hk⟩ := exists_gt (max i₀ j)
        have hjk : valuation K (c j - c k) < valuation K (x - c i₀) := by
          rw [hc.radius_eq (lt_of_le_of_lt (le_max_right i₀ j) hk)]; exact hj
        have hlt : valuation K (x - c k) < valuation K (x - c i₀) := by
          rw [show x - c k = (x - c j) + (c j - c k) by ring]
          exact (Valuation.map_add_le_max' (valuation K) _ _).trans_lt (max_lt hxj hjk)
        exact hlt.ne (hconst k ((le_max_left i₀ j).trans hk.le))
    · obtain ⟨i, hi⟩ := (Set.mem_ofPred_eq.mp hx).1; obtain ⟨j, hij⟩ := exists_gt i
      have hj : hc.radius j < α := (hc.radius_strictAnti hij).trans_le hi
      exact ⟨c j, Set.mem_ofPred_eq.mpr ⟨j, hj, by
        rw [sub_self, map_zero]; exact lt_of_le_of_lt zero_le hj⟩⟩

/-- `hc.toApproximationType` is trivial iff `c` admits a pseudo-limit in `K`. -/
lemma IsPseudoCauchy.toApproximationType_isTrivial_iff [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) :
    hc.toApproximationType.IsTrivial ↔ ∃ a : K, IsPseudoLimitIn c a := by
  by_cases h : ∃ a : K, IsPseudoLimitIn c a
  · refine ⟨fun _ ↦ h, fun _ ↦ ?_⟩
    have : ValuativeExtension K K := ⟨fun _ _ ↦ Iff.rfl⟩
    rw [show hc.toApproximationType = approxType K (Classical.choose h) by
      simp [IsPseudoCauchy.toApproximationType, h]]
    exact (approxType_isTrivial_iff (L := K) (Classical.choose h)).mpr
      ⟨Classical.choose h, rfl⟩
  · refine ⟨fun htr ↦ False.elim ?_, fun h' ↦ (h h').elim⟩
    rw [hc.toApproximationType_eq_of_noLimit h] at htr
    obtain ⟨_, hx⟩ := htr; obtain ⟨i, hi⟩ := (Set.mem_ofPred_eq.mp hx).1
    exact hc.radius_ne_zero i (le_antisymm hi zero_le)

/-- When `c` has no pseudo-limit in `K`, `a : L` is a pseudo-limit of `c` iff
`at(a, K) = hc.toApproximationType`. -/
theorem IsPseudoCauchy.isPseudoLimit_iff_approxType_eq [NoMaxOrder ι]
    {L : Type u} [Field L] [Algebra K L] [ValuativeRel L] [ValuativeExtension K L]
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ x : K, IsPseudoLimitIn c x) {a : L} :
    IsPseudoLimit c a ↔ approxType K a = hc.toApproximationType := by
  rw [hc.toApproximationType_eq_of_noLimit hnl]
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
  constructor
  · intro ha
    have ha_eq := hc.isPseudoLimit_iff_val_sub_eq_radius.mp ha
    have hval_x : ∀ x : K, ∃ i : ι, hc.radius i < valuation K (x - c i) ∧
        valuation L (a - algebraMap K L x) =
          mapValueGroupWithZero K L (valuation K (x - c i)) := by
      intro x
      have hnx : ¬ IsPseudoLimitIn c x := fun hx ↦ hnl ⟨x, hx⟩
      rw [isPseudoLimitIn_iff_val_sub_le_radius hc] at hnx; push Not at hnx
      obtain ⟨i, hi⟩ := hnx
      have hlt : valuation L (a - algebraMap K L (c i)) <
          valuation L (algebraMap K L (c i) - algebraMap K L x) := by
        rw [ha_eq i, ← map_sub, ← mapValueGroupWithZero_valuation,
          Valuation.map_sub_swap (valuation K) (c i) x]; exact hm hi
      refine ⟨i, hi, ?_⟩
      rw [show a - algebraMap K L x =
          (a - algebraMap K L (c i)) + (algebraMap K L (c i) - algebraMap K L x) by ring,
        Valuation.map_add_eq_of_lt_right (valuation L) hlt, ← map_sub,
        ← mapValueGroupWithZero_valuation, Valuation.map_sub_swap (valuation K) (c i) x]
    refine ApproximationType.ext (fun α ↦ ?_) (fun α ↦ ?_) <;> ext x
    · rw [mem_approxType_ball]
      refine ⟨fun hx ↦ Set.mem_ofPred_eq.mpr ⟨?_, fun i hi ↦ ?_⟩, fun hx ↦ ?_⟩
      · obtain ⟨i, hi, hax⟩ := hval_x x
        rw [hax, hm.le_iff_le] at hx; exact ⟨i, hi.le.trans hx⟩
      · rw [← hm.le_iff_le, mapValueGroupWithZero_valuation, show algebraMap K L (x - c i) =
            (a - algebraMap K L (c i)) - (a - algebraMap K L x) by rw [map_sub]; ring]
        exact Valuation.map_sub_le (valuation L) ((ha_eq i).le.trans (hm.monotone hi)) hx
      · obtain ⟨⟨i, hi⟩, hxi⟩ := Set.mem_ofPred_eq.mp hx
        rw [show a - algebraMap K L x =
            (a - algebraMap K L (c i)) - algebraMap K L (x - c i) by rw [map_sub]; ring]
        exact Valuation.map_sub_le (valuation L) ((ha_eq i).le.trans (hm.monotone hi))
          (by rw [← mapValueGroupWithZero_valuation]; exact hm.monotone (hxi i hi))
    · rw [mem_approxType_openBall]
      refine ⟨fun hx ↦ Set.mem_ofPred_eq.mpr ?_, fun hx ↦ ?_⟩
      · obtain ⟨i, hi, hax⟩ := hval_x x; rw [hax, hm.lt_iff_lt] at hx
        exact ⟨i, hi.trans hx, hx⟩
      · obtain ⟨i, hi, hxi⟩ := Set.mem_ofPred_eq.mp hx
        rw [show a - algebraMap K L x =
            (a - algebraMap K L (c i)) - algebraMap K L (x - c i) by rw [map_sub]; ring]
        exact (Valuation.map_sub (valuation L) _ _).trans_lt (max_lt
          (by rw [ha_eq i]; exact hm hi)
          (by rw [← mapValueGroupWithZero_valuation]; exact hm hxi))
  · intro hA; rw [hc.isPseudoLimit_iff_val_sub_le_radius]; intro i
    exact mem_approxType_ball.mp (hA.symm ▸ hc.mem_toApproximationTypeOfNoLimit_ball le_rfl)

/-- A pseudo-Cauchy sequence `c` *fixes the value* of `f : K[X]` if `v(f(c i))` is eventually
constant along `ι` (Kuhlmann, §8.3). -/
def IsPseudoCauchy.FixesVal (c : ι → K) (f : K[X]) : Prop :=
  ∃ γ : ValueGroupWithZero K, ∃ i₀ : ι, ∀ i : ι, i₀ ≤ i →
    valuation K (f.eval (c i)) = γ

private lemma exists_ge_finset {α : Type*} (s : Finset α) (i₀ : ι) (f : α → ι) :
    ∃ j : ι, i₀ ≤ j ∧ ∀ x ∈ s, f x ≤ j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i₀, le_rfl, fun _ h ↦ by simp at h⟩
  | insert a t _ ih =>
    obtain ⟨j, hj0, hjt⟩ := ih
    exact ⟨max j (f a), hj0.trans (le_max_left _ _), fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun e ↦ e ▸ le_max_right _ _)
        fun hxt ↦ (hjt x hxt).trans (le_max_left _ _)⟩

private lemma pow_lt_pow_of_lt {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {a b : Γ} (hab : a < b) {n : ℕ} (hn : 0 < n) : a ^ n < b ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa only [zero_add, pow_one] using hab
    | succ m =>
      calc a ^ (m + 1 + 1) = a ^ (m + 1) * a := by rw [pow_succ]
        _ ≤ a ^ (m + 1) * b := mul_le_mul_of_nonneg_left hab.le zero_le
        _ < b ^ (m + 1) * b :=
          mul_lt_mul_of_pos_right (ih (Nat.succ_pos m)) (lt_of_le_of_lt zero_le hab)
        _ = b ^ (m + 1 + 1) := by rw [← pow_succ]

/-- When `c` has no pseudo-limit in `K`, `c` fixes the value of `f` iff `hc.toApproximationType`
fixes the value of `f`. -/
theorem IsPseudoCauchy.fixesVal_iff_toApproximationType_fixesVal [NoMaxOrder ι]
    (hc : IsPseudoCauchy c) (hnl : ¬ ∃ a : K, IsPseudoLimitIn c a) (f : K[X]) :
    IsPseudoCauchy.FixesVal c f ↔ hc.toApproximationType.FixesVal f := by
  classical
  constructor
  · intro ⟨γ, i_f, hi_f⟩; by_contra hnot
    let Ω := AlgebraicClosure K
    obtain ⟨wΩ, hwΩ⟩ := ValuativeExtension.exists_valuativeRel K Ω
    let : ValuativeRel Ω := wΩ; have : ValuativeExtension K Ω := hwΩ
    have himm := hc.toApproximationType_isImmediateType
    have hnt : ¬ hc.toApproximationType.IsTrivial :=
      mt hc.toApproximationType_isTrivial_iff.mp hnl
    obtain ⟨r, hrf, hrA⟩ := exists_root_approxType_eq_of_not_fixesVal (Ω := Ω) himm hnt hnot
    have hr : IsPseudoLimit c r := (hc.isPseudoLimit_iff_approxType_eq hnl).mpr hrA
    have hf0 : f ≠ 0 :=
      fun h0 ↦ hnot (h0 ▸ by simpa using ApproximationType.FixesVal.C himm 0)
    let f' : Polynomial Ω := f.map (algebraMap K Ω); have hf'0 : f' ≠ 0 := map_ne_zero hf0
    have hsp : f'.Splits := IsAlgClosed.splits f'
    let s₁ : Multiset Ω := f'.roots.filter (fun z ↦ IsPseudoLimit c z)
    let s₂ : Multiset Ω := f'.roots.filter (fun z ↦ ¬ IsPseudoLimit c z)
    have hs₁_pos : 0 < s₁.card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨by
        rw [mem_roots hf'0, IsRoot.def, eval_map_algebraMap]; exact hrf, hr⟩⟩
    have hiz_ex : ∀ z : Ω, ∃ j : ι, z ∈ s₂ → ∀ i : ι, j ≤ i →
        valuation Ω (z - algebraMap K Ω (c i)) =
          valuation Ω (z - algebraMap K Ω (c j)) := fun z ↦
      if hz : z ∈ s₂ then (hc.isPseudoLimit_or_eventually_val_sub_eq z).elim
        (fun hlim ↦ ((Multiset.mem_filter.mp hz).2 hlim).elim)
        fun ⟨j, hj⟩ ↦ ⟨j, fun _ ↦ hj⟩
      else ⟨i_f, fun h ↦ (hz h).elim⟩
    choose iz hiz using hiz_ex
    obtain ⟨i₀, hi_f₀, hi₀⟩ := exists_ge_finset s₂.toFinset i_f iz
    let C₀ : ValueGroupWithZero Ω := valuation Ω f'.leadingCoeff *
      (s₂.map (fun z ↦ valuation Ω (z - algebraMap K Ω (c (iz z))))).prod
    have hC₀ : C₀ ≠ 0 :=
      mul_ne_zero ((Valuation.ne_zero_iff _).mpr (leadingCoeff_ne_zero.mpr hf'0))
      (Multiset.prod_ne_zero fun h0 ↦ by
        obtain ⟨z, hz, hv0⟩ := Multiset.mem_map.mp h0; obtain ⟨j, hj⟩ := exists_gt (iz z)
        have h1 : z = algebraMap K Ω (c (iz z)) :=
          sub_eq_zero.mp ((Valuation.zero_iff _).mp hv0)
        have h2 : z = algebraMap K Ω (c j) :=
          sub_eq_zero.mp ((Valuation.zero_iff _).mp ((hiz z hz j hj.le).trans hv0))
        have heq : c (iz z) = c j := (algebraMap K Ω).injective (h1.symm.trans h2)
        exact hc.radius_ne_zero (iz z) (by rw [← hc.radius_eq hj, heq, sub_self, map_zero]))
    have hprod : ∀ i : ι, i₀ ≤ i →
        mapValueGroupWithZero K Ω (valuation K (f.eval (c i))) =
        C₀ * (mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card := fun i hi ↦ by
      rw [mapValueGroupWithZero_valuation]
      have hev := hsp.eval_eq_prod_roots (algebraMap K Ω (c i))
      rw [eval_map_algebraMap, aeval_algebraMap_apply] at hev
      rw [show algebraMap K Ω (f.eval (c i)) =
          f'.leadingCoeff * (f'.roots.map (algebraMap K Ω (c i) - ·)).prod from hev,
        map_mul, map_multiset_prod, Multiset.map_map,
        ← Multiset.filter_add_not (fun z ↦ IsPseudoLimit c z) f'.roots,
        Multiset.map_add, Multiset.prod_add]
      have hs₁ : (s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod =
          (mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card := by
        rw [show s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·)) =
            s₁.map (fun _ ↦ mapValueGroupWithZero K Ω (hc.radius i)) from
          Multiset.map_congr rfl fun z hz ↦
            (Valuation.map_sub_swap (valuation Ω) (algebraMap K Ω (c i)) z).trans
              (hc.isPseudoLimit_iff_val_sub_eq_radius.mp (Multiset.mem_filter.mp hz).2 i),
          Multiset.map_const', Multiset.prod_replicate]
      have hs₂ : (s₂.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod =
          (s₂.map (fun z ↦ valuation Ω (z - algebraMap K Ω (c (iz z))))).prod :=
        congrArg Multiset.prod (Multiset.map_congr rfl fun z hz ↦
          (Valuation.map_sub_swap (valuation Ω) (algebraMap K Ω (c i)) z).trans
            (hiz z hz i ((hi₀ z (Multiset.mem_toFinset.mpr hz)).trans hi)))
      change valuation Ω f'.leadingCoeff *
        ((s₁.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod *
         (s₂.map (valuation Ω ∘ (algebraMap K Ω (c i) - ·))).prod) = _
      rw [hs₁, hs₂,
        mul_comm ((mapValueGroupWithZero K Ω (hc.radius i)) ^ s₁.card), ← mul_assoc]
    obtain ⟨j, hj⟩ := exists_gt i₀
    have hlt : mapValueGroupWithZero K Ω (valuation K (f.eval (c j))) <
        mapValueGroupWithZero K Ω (valuation K (f.eval (c i₀))) := by
      rw [hprod j hj.le, hprod i₀ le_rfl]
      exact mul_lt_mul_of_pos_left
        (pow_lt_pow_of_lt ((mapValueGroupWithZero_strictMono (A := K) (B := Ω))
          (hc.radius_strictAnti hj)) hs₁_pos) (bot_lt_iff_ne_bot.mpr hC₀)
    exact hlt.ne (by rw [hi_f j (hi_f₀.trans hj.le), hi_f i₀ hi_f₀])
  · intro ⟨γ, α, _, hαs, hα⟩
    obtain ⟨i₀, hi₀⟩ := (hc.toApproximationType_support hnl).mp hαs
    refine ⟨γ, i₀, fun i hi ↦ hα (c i) ?_⟩
    rw [hc.toApproximationType_eq_of_noLimit hnl]
    exact hc.mem_toApproximationTypeOfNoLimit_ball
      ((hc.radius_strictAnti.antitone hi).trans hi₀)

end ApproxTypeBridge

end ValuativeRel
