/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.NestedBallRadius
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Algebraic limits of nested balls

If some element of the algebraic closure lies in every extended ball of a
nested family with empty intersection, an element of minimal degree
generates a proper immediate algebraic extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.4,
  Theorem 8.28.
-/

@[expose] public section

open scoped ValuativeRel
open Polynomial IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-- Some element of the algebraic closure lies in every extended ball. (Kuhlmann, Theorem 8.28) -/
def NestedBalls.HasAlgLimit (B : NestedBalls K) : Prop :=
  ∃ α : K̃, ∀ i, α ∈ algClosedBall (B.centre i) (B.radius i)

/-- Helper for Kuhlmann Theorem 8.28. -/
lemma NestedBalls.not_noAlgLimit_iff (B : NestedBalls K) :
    ¬ B.NoAlgLimit ↔ B.HasAlgLimit := by
  unfold NestedBalls.NoAlgLimit NestedBalls.HasAlgLimit
  push Not
  rfl

/-- Evaluation differences on an extended ball avoiding the roots. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.valuation_aeval_sub_lt_of_avoids (B : NestedBalls K) {i : K}
    {f : K[X]} (hf : f ≠ 0) (hi : B.Avoids i f) {x y : K̃}
    (hx : x ∈ algClosedBall (B.centre i) (B.radius i))
    (hy : y ∈ algClosedBall (B.centre i) (B.radius i)) :
    letI := absoluteValuativeRel K
    valuation K̃ (aeval x f - aeval y f) < valuation K̃ (aeval y f) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hx' := (valuation K̃).vle_iff_le.mp hx
  have hy' := (valuation K̃).vle_iff_le.mp hy
  set c := algebraMap K K̃ (B.centre i); set ρ := algebraMap K K̃ (B.radius i)
  have hxy : valuation K̃ (x - y) ≤ valuation K̃ ρ := by
    rw [show x - y = (x - c) - (y - c) by ring]
    exact Valuation.map_sub_le _ hx' hy'
  have hmul : ∀ (a b d : ValueGroupWithZero K̃), a < b → 0 < d → a * d < b * d :=
    fun _ _ d h hd ↦
      lt_of_le_of_ne (mul_le_mul_left h.le d) fun e ↦
        h.ne (mul_right_cancel₀ (ne_of_gt hd) e)
  have hmain : ∀ n (g : K̃[X]), g ≠ 0 →
      (∀ r ∈ g.roots, r ∉ algClosedBall (B.centre i) (B.radius i)) →
      g.natDegree = n →
      valuation K̃ (g.eval x - g.eval y) < valuation K̃ (g.eval y) := by
    intro n
    induction n with
    | zero =>
      intro g hg _ hn
      have hC := eq_C_of_natDegree_eq_zero hn
      rw [hC, eval_C, eval_C, sub_self, map_zero]
      exact lt_of_le_of_ne zero_le fun h0 ↦
        hg (by rw [hC, (Valuation.zero_iff (valuation K̃)).mp h0.symm, map_zero])
    | succ n ih =>
      intro g hg hav hn
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g
        (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
      obtain ⟨h, rfl⟩ := dvd_iff_isRoot.mpr hr
      have hh := right_ne_zero_of_mul hg
      have hih := ih h hh (fun r' hr' ↦ hav r' <| by
        rw [mem_roots hg, IsRoot.def, eval_mul,
          IsRoot.def.mp ((mem_roots hh).mp hr'), mul_zero])
        (by
          rw [natDegree_mul (X_sub_C_ne_zero r) hh, natDegree_X_sub_C] at hn
          omega)
      have hxy_lt : valuation K̃ (x - y) < valuation K̃ (y - r) := hxy.trans_lt <|
        lt_of_not_ge fun hle ↦ hav r ((mem_roots hg).mpr hr) <|
          (valuation K̃).vle_iff_le.mpr <|
          show valuation K̃ (r - c) ≤ valuation K̃ ρ by
            rw [show r - c = (y - c) - (y - r) by ring]
            exact Valuation.map_sub_le _ hy' hle
      have hle_hx : valuation K̃ (h.eval x) ≤ valuation K̃ (h.eval y) := by
        rw [show h.eval x = (h.eval x - h.eval y) + h.eval y by ring]
        exact (Valuation.map_add_le_max' _ _ _).trans (max_le hih.le le_rfl)
      have hdiff : ((X - C r) * h).eval x - ((X - C r) * h).eval y =
          (x - y) * h.eval x + (y - r) * (h.eval x - h.eval y) := by
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        ring
      rw [hdiff]
      conv_rhs => rw [eval_mul, eval_sub, eval_X, eval_C]
      rw [map_mul]
      refine (Valuation.map_add_le_max' (valuation K̃) _ _).trans_lt (max_lt ?_ ?_)
      · change valuation K̃ ((x - y) * h.eval x) < _
        rw [Valuation.map_mul]
        exact (mul_le_mul_right hle_hx _).trans_lt
          (hmul _ _ _ hxy_lt (lt_of_le_of_lt zero_le hih))
      · change valuation K̃ ((y - r) * (h.eval x - h.eval y)) < _
        rw [Valuation.map_mul, mul_comm, mul_comm ((valuation K̃) (y - r))]
        exact hmul _ _ _ hih (lt_of_le_of_lt zero_le hxy_lt)
  have hmap : f.map (algebraMap K K̃) ≠ 0 := map_ne_zero hf
  have := hmain _ (f.map (algebraMap K K̃)) hmap hi rfl
  simpa only [aeval_def, eval_map] using this

/-- On an extended ball avoiding the roots, `v (f x)` is constant, for `x` in
the algebraic closure. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.valuation_aeval_eq_of_avoids (B : NestedBalls K) {i : K}
    {f : K[X]} (hf : f ≠ 0) (hi : B.Avoids i f) {x : K̃}
    (hx : x ∈ algClosedBall (B.centre i) (B.radius i)) :
    letI := absoluteValuativeRel K
    valuation K̃ (aeval x f) =
      valuation K̃ (algebraMap K K̃ (f.eval (B.centre i))) := by
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  have hc : algebraMap K K̃ (B.centre i) ∈
      algClosedBall (B.centre i) (B.radius i) :=
    (mem_algClosedBall_algebraMap).mpr (B.centre_mem i)
  have hlt := B.valuation_aeval_sub_lt_of_avoids hf hi hx hc
  have hne : aeval (algebraMap K K̃ (B.centre i)) f ≠ 0 := by
    rw [aeval_algebraMap_apply]
    intro h0
    have : f.eval (B.centre i) = 0 := (map_eq_zero (algebraMap K K̃)).mp h0
    have hroot : algebraMap K K̃ (B.centre i) ∈ (f.map (algebraMap K K̃)).roots := by
      rw [mem_roots (map_ne_zero hf), IsRoot.def, eval_map_algebraMap,
        aeval_algebraMap_apply]
      change algebraMap K K̃ (f.eval (B.centre i)) = 0
      rw [this, map_zero]
    exact hi _ hroot hc
  have heq : aeval x f =
      (aeval x f - aeval (algebraMap K K̃ (B.centre i)) f) +
        aeval (algebraMap K K̃ (B.centre i)) f := by ring
  rw [heq, Valuation.map_add_eq_of_lt_right _ hlt, aeval_algebraMap_apply]
  rfl

/-- An algebraic limit of minimal degree. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_minDegree_algLimit (B : NestedBalls K) (hB : B.HasAlgLimit) :
    ∃ α : K̃, (∀ i, α ∈ algClosedBall (B.centre i) (B.radius i)) ∧
      ∀ β : K̃, (∀ i, β ∈ algClosedBall (B.centre i) (B.radius i)) →
        (minpoly K α).natDegree ≤ (minpoly K β).natDegree := by
  classical
  let S : Set ℕ := {n | ∃ α : K̃,
    (∀ i, α ∈ algClosedBall (B.centre i) (B.radius i)) ∧
      (minpoly K α).natDegree = n}
  have hS : S.Nonempty := by
    obtain ⟨α, hα⟩ := hB
    exact ⟨_, α, hα, rfl⟩
  obtain ⟨α, hα, hdeg⟩ := Nat.sInf_mem hS
  refine ⟨α, hα, fun β hβ ↦ ?_⟩
  rw [hdeg]
  exact Nat.sInf_le ⟨β, hβ, rfl⟩

/-- A minimal-degree algebraic limit is not in `K` when the balls of `K`
have empty intersection. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.minDegree_algLimit_not_mem (B : NestedBalls K)
    (hempty : (⋂ i, closedBall (B.centre i) (B.radius i)) = ∅)
    {α : K̃} (hα : ∀ i, α ∈ algClosedBall (B.centre i) (B.radius i))
    (_hmin : ∀ β : K̃, (∀ i, β ∈ algClosedBall (B.centre i) (B.radius i)) →
      (minpoly K α).natDegree ≤ (minpoly K β).natDegree) :
    α ∉ (⊥ : IntermediateField K K̃) := by
  intro hbot
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hbot
  have : a ∈ ⋂ i, closedBall (B.centre i) (B.radius i) := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    have := hα i
    rw [← ha] at this
    exact (mem_algClosedBall_algebraMap).mp this
  rw [hempty] at this
  exact this

/-- A nonzero polynomial of degree below the minimal degree has a ball
avoiding its roots. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.exists_avoids_of_natDegree_lt (B : NestedBalls K)
    {α : K̃}
    (hmin : ∀ β : K̃, (∀ i, β ∈ algClosedBall (B.centre i) (B.radius i)) →
      (minpoly K α).natDegree ≤ (minpoly K β).natDegree)
    {g : K[X]} (hg : g ≠ 0)
    (hdeg : g.natDegree < (minpoly K α).natDegree) :
    ∃ i, B.Avoids i g := by
  classical
  let := absoluteValuativeRel K
  let s := (g.map (algebraMap K K̃)).roots.toFinset
  have hmiss : ∀ r ∈ s, ∃ i, r ∉ algClosedBall (B.centre i) (B.radius i) := by
    intro r hr
    by_contra hnone
    push Not at hnone
    have hle := hmin r hnone
    have hrroot : (g.map (algebraMap K K̃)).IsRoot r :=
      (mem_roots (map_ne_zero hg)).mp (Multiset.mem_toFinset.mp hr)
    have haeval : aeval r g = 0 := by
      rw [aeval_def, ← eval_map]
      exact hrroot
    have hdvd : minpoly K r ∣ g := minpoly.dvd K r haeval
    have := Polynomial.natDegree_le_of_dvd hdvd hg
    omega
  let idx : K̃ → K := fun r ↦
    if hr : r ∈ s then Classical.choose (hmiss r hr) else 0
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

omit [ValuativeRel K] [IsHenselian K] in
/-- Every element of `K⟮α⟯`, for `α` algebraic, is a polynomial in `α`. (Kuhlmann, Theorem 8.28) -/
lemma exists_aeval_of_mem_adjoin_simple {α : K̃} (hα : IsAlgebraic K α)
    {x : K̃} (hx : x ∈ K⟮α⟯) : ∃ g : K[X], x = aeval α g := by
  have h := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα
  have hx' : x ∈ Algebra.adjoin K ({α} : Set K̃) := by
    rw [← h]
    exact hx
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx'
  obtain ⟨g, hg⟩ := hx'
  exact ⟨g, hg.symm⟩

omit [ValuativeRel K] [IsHenselian K] in
/-- A nonzero element of `K⟮α⟯` is `aeval α g` for a nonzero `g` of degree
below the degree of `α`. (Kuhlmann, Theorem 8.28) -/
lemma exists_aeval_natDegree_lt_of_mem_adjoin_simple {α : K̃}
    (hα : IsAlgebraic K α) {x : K̃} (hx : x ∈ K⟮α⟯) (hx0 : x ≠ 0) :
    ∃ g : K[X], g ≠ 0 ∧ x = aeval α g ∧
      g.natDegree < (minpoly K α).natDegree := by
  obtain ⟨g, hg⟩ := exists_aeval_of_mem_adjoin_simple hα hx
  have hint : IsIntegral K α := hα.isIntegral
  let r := g %ₘ minpoly K α
  have hr : aeval α r = aeval α g := by
    have := Polynomial.modByMonic_add_div g (minpoly K α)
    have h0 : aeval α (minpoly K α) = 0 := minpoly.aeval K α
    conv_rhs => rw [← this]
    rw [map_add, map_mul, h0, zero_mul, add_zero]
  have hr0 : r ≠ 0 := by
    intro h
    apply hx0
    rw [hg, ← hr, h, map_zero]
  refine ⟨r, hr0, by rw [hg, hr], ?_⟩
  have hlt := Polynomial.degree_modByMonic_lt g (minpoly.monic hint)
  have hdeg : r.degree < (minpoly K α).degree := hlt
  exact (Polynomial.natDegree_lt_natDegree_iff hr0).mpr hdeg

/-- `K⟮α⟯` carries the restriction of the absolute valuation. (Kuhlmann, Theorem 8.28) -/
@[instance_reducible]
noncomputable def adjoinSimpleValuativeRel (α : K̃) : ValuativeRel K⟮α⟯ :=
  letI := absoluteValuativeRel K
  ValuativeRel.comap (algebraMap K⟮α⟯ K̃)

/-- The restricted valuation on `K⟮α⟯` extends the valuation of `K`. (Kuhlmann, Theorem 8.28) -/
lemma adjoinSimpleValuativeExtension (α : K̃) :
    letI := adjoinSimpleValuativeRel (K := K) α
    ValuativeExtension K K⟮α⟯ := by
  let := absoluteValuativeRel K
  let := adjoinSimpleValuativeRel (K := K) α
  have := absoluteValuativeExtension K
  refine ⟨fun a b ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff]
  change algebraMap K K̃ a ≤ᵥ algebraMap K K̃ b ↔ a ≤ᵥ b
  exact ValuativeExtension.vle_iff_vle a b

/-- Strict comparison on `K⟮α⟯` is strict comparison in the algebraic closure.
(Kuhlmann, Theorem 8.28) -/
lemma adjoinSimple_valuation_lt_iff (α : K̃) (x y : K⟮α⟯) :
    letI := absoluteValuativeRel K
    letI := adjoinSimpleValuativeRel (K := K) α
    valuation K⟮α⟯ x < valuation K⟮α⟯ y ↔
      valuation K̃ (x : K̃) < valuation K̃ (y : K̃) := by
  let := absoluteValuativeRel K
  let := adjoinSimpleValuativeRel (K := K) α
  have hcomp : Valuation.Compatible
      ((valuation K̃).comap (algebraMap K⟮α⟯ K̃)) :=
    Valuation.Compatible.ofValuation _
  rw [← not_le, ← not_le]
  rw [← (valuation K⟮α⟯).vle_iff_le, ← (valuation K̃).vle_iff_le]
  rw [Valuation.Compatible.vle_iff_le
    (v := (valuation K̃).comap (algebraMap K⟮α⟯ K̃))]
  simp only [Valuation.comap_apply]
  rw [(valuation K̃).vle_iff_le]
  rfl

/-- **Kuhlmann, Theorem 8.28** (converse, algebraic case): a minimal-degree
algebraic limit generates an immediate extension. -/
lemma NestedBalls.isImmediate_adjoin_algLimit (B : NestedBalls K)
    {α : K̃}
    (hα : ∀ i, α ∈ algClosedBall (B.centre i) (B.radius i))
    (hmin : ∀ β : K̃, (∀ i, β ∈ algClosedBall (B.centre i) (B.radius i)) →
      (minpoly K α).natDegree ≤ (minpoly K β).natDegree) :
    letI := adjoinSimpleValuativeRel (K := K) α
    haveI := adjoinSimpleValuativeExtension (K := K) α
    IsImmediate K K⟮α⟯ := by
  let := absoluteValuativeRel K
  let := adjoinSimpleValuativeRel (K := K) α
  have := adjoinSimpleValuativeExtension (K := K) α
  have := absoluteValuativeExtension K
  rw [isImmediate_iff_forall_exists_valuation_sub_lt]
  intro x hx
  have hαalg : IsAlgebraic K α := Algebra.IsAlgebraic.isAlgebraic α
  have hxK : (x : K̃) ∈ K⟮α⟯ := x.2
  have hx0 : (x : K̃) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  obtain ⟨g, hg0, hxg, hdeg⟩ :=
    exists_aeval_natDegree_lt_of_mem_adjoin_simple hαalg hxK hx0
  obtain ⟨i, hi⟩ := B.exists_avoids_of_natDegree_lt hmin hg0 hdeg
  refine ⟨g.eval (B.centre i), ?_⟩
  rw [adjoinSimple_valuation_lt_iff]
  have hsub : ((x - algebraMap K K⟮α⟯ (g.eval (B.centre i)) : K⟮α⟯) : K̃) =
      aeval α g - algebraMap K K̃ (g.eval (B.centre i)) := by
    simp [hxg]
  have hxval : ((x : K⟮α⟯) : K̃) = aeval α g := hxg
  rw [hsub]
  have hαi := hα i
  have hc : algebraMap K K̃ (B.centre i) ∈
      algClosedBall (B.centre i) (B.radius i) :=
    (mem_algClosedBall_algebraMap).mpr (B.centre_mem i)
  have hlt := B.valuation_aeval_sub_lt_of_avoids hg0 hi hαi hc
  have heq := B.valuation_aeval_eq_of_avoids hg0 hi hαi
  rw [hxval, heq]
  simpa [aeval_algebraMap_apply] using hlt

/-- A minimal-degree algebraic limit generates a proper extension when the
balls of `K` have empty intersection. (Kuhlmann, Theorem 8.28) -/
lemma NestedBalls.adjoin_algLimit_not_surjective (B : NestedBalls K)
    (hempty : (⋂ i, closedBall (B.centre i) (B.radius i)) = ∅)
    {α : K̃}
    (hα : ∀ i, α ∈ algClosedBall (B.centre i) (B.radius i))
    (hmin : ∀ β : K̃, (∀ i, β ∈ algClosedBall (B.centre i) (B.radius i)) →
      (minpoly K α).natDegree ≤ (minpoly K β).natDegree) :
    ¬ Function.Surjective (algebraMap K K⟮α⟯) := by
  intro h
  have hnot := B.minDegree_algLimit_not_mem hempty hα hmin
  obtain ⟨c, hc⟩ := h ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
  apply hnot
  rw [IntermediateField.mem_bot]
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this

end ValuativeRel
