/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ValuationIndependentFamily

/-!
# Best approximation and finite extensions of maximal fields

A maximal valuation-independent family spans a finite extension of a
spherically complete field. Hence finite extensions of spherically complete
fields are spherically complete, and finite extensions of maximal fields
are maximal.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 11.26
  and Theorem 11.27.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Approximation sets in the span are nested. (Kuhlmann, Lemma 11.26) -/
lemma approxSet_nested {x : L} {w₁ w₂ : L} :
    {w : L | (w - w₁) ≤ᵥ (x - w₁)} ⊆ {w : L | (w - w₂) ≤ᵥ (x - w₂)} ∨
    {w : L | (w - w₂) ≤ᵥ (x - w₂)} ⊆ {w : L | (w - w₁) ≤ᵥ (x - w₁)} := by
  rcases le_total (valuation L (x - w₁)) (valuation L (x - w₂)) with h | h
  · left
    intro w hw
    have hw' : valuation L (w - w₁) ≤ valuation L (x - w₁) :=
      (valuation L).vle_iff_le.mp hw
    have hw12 : valuation L (w₁ - w₂) ≤ valuation L (x - w₂) := by
      rw [show w₁ - w₂ = (w₁ - x) + (x - w₂) by ring]
      refine (Valuation.map_add_le_max' (valuation L) _ _).trans (max_le ?_ le_rfl)
      rw [show w₁ - x = -(x - w₁) by ring]
      change valuation L (-(x - w₁)) ≤ _
      rw [Valuation.map_neg]
      exact h
    change (w - w₂) ≤ᵥ (x - w₂)
    rw [(valuation L).vle_iff_le, show w - w₂ = (w - w₁) + (w₁ - w₂) by ring]
    exact (Valuation.map_add_le_max' (valuation L) _ _).trans
      (max_le (hw'.trans h) hw12)
  · right
    intro w hw
    have hw' : valuation L (w - w₂) ≤ valuation L (x - w₂) :=
      (valuation L).vle_iff_le.mp hw
    have hw21 : valuation L (w₂ - w₁) ≤ valuation L (x - w₁) := by
      rw [show w₂ - w₁ = (w₂ - x) + (x - w₁) by ring]
      refine (Valuation.map_add_le_max' (valuation L) _ _).trans (max_le ?_ le_rfl)
      rw [show w₂ - x = -(x - w₂) by ring]
      change valuation L (-(x - w₂)) ≤ _
      rw [Valuation.map_neg]
      exact h
    change (w - w₁) ≤ᵥ (x - w₁)
    rw [(valuation L).vle_iff_le, show w - w₁ = (w - w₂) + (w₂ - w₁) by ring]
    exact (Valuation.map_add_le_max' (valuation L) _ _).trans
      (max_le (hw'.trans h) hw21)



omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Helper for Kuhlmann Lemma 11.26. -/
lemma valuation_sub_eq_sup_coords_of_mem {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    {x z : L}
    (hx : x ∈ Submodule.span K (Set.range b))
    (hz : z ∈ Submodule.span K (Set.range b)) :
    valuation L (x - z) =
      Finset.univ.sup fun i ↦
        valuation L
          (algebraMap K L (spanCoord b x hx i - spanCoord b z hz i) * b i) := by
  have hx' := spanCoord_spec b x hx
  have hz' := spanCoord_spec b z hz
  have hdiff : x - z =
      ∑ i, algebraMap K L (spanCoord b x hx i - spanCoord b z hz i) * b i := by
    nth_rw 1 [hx']
    nth_rw 1 [hz']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, sub_mul]
  rw [hdiff]
  exact hb.2 _

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Helper for Kuhlmann Lemma 11.26. -/
lemma mem_closedBall_iff_forall_coord_of_mem {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    {x z ρ : L}
    (hx : x ∈ Submodule.span K (Set.range b))
    (hz : z ∈ Submodule.span K (Set.range b)) :
    x ∈ closedBall z ρ ↔
      ∀ i, algebraMap K L (spanCoord b x hx i - spanCoord b z hz i) * b i ≤ᵥ ρ := by
  constructor
  · intro hxin i
    have hx' : valuation L (x - z) ≤ valuation L ρ :=
      (valuation L).vle_iff_le.mp hxin
    rw [valuation_sub_eq_sup_coords_of_mem hb hx hz] at hx'
    rw [(valuation L).vle_iff_le]
    exact (Finset.le_sup (f := fun i ↦ valuation L
      (algebraMap K L (spanCoord b x hx i - spanCoord b z hz i) * b i))
      (Finset.mem_univ i)).trans hx'
  · intro h
    change (x - z) ≤ᵥ ρ
    rw [(valuation L).vle_iff_le, valuation_sub_eq_sup_coords_of_mem hb hx hz]
    refine Finset.sup_le fun i _ ↦ ?_
    exact (valuation L).vle_iff_le.mp (h i)

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma coord_approx_nested {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (x : L) (w₁ w₂ : L)
    (hw₁ : w₁ ∈ Submodule.span K (Set.range b))
    (hw₂ : w₂ ∈ Submodule.span K (Set.range b))
    (i : Fin n) :
    genClosedBall (L := L) (spanCoord b w₁ hw₁ i) ((x - w₁) / b i) ⊆
      genClosedBall (L := L) (spanCoord b w₂ hw₂ i) ((x - w₂) / b i) ∨
    genClosedBall (L := L) (spanCoord b w₂ hw₂ i) ((x - w₂) / b i) ⊆
      genClosedBall (L := L) (spanCoord b w₁ hw₁ i) ((x - w₁) / b i) := by
  classical
  have hli := linearIndependent_of_isValuationIndependentFamily hb
  have hproj : ∀ (w : L) (hw : w ∈ Submodule.span K (Set.range b)) (t : K),
      t ∈ genClosedBall (L := L) (spanCoord b w hw i) ((x - w) / b i) ↔
        algebraMap K L (t - spanCoord b w hw i) * b i ≤ᵥ (x - w) := by
    intro w hw t
    rw [← coordBall_eq_genClosedBall hb.1 i]
    rfl
  have hy_in : ∀ (w : L) (hw : w ∈ Submodule.span K (Set.range b)) (t : K),
      t ∈ genClosedBall (L := L) (spanCoord b w hw i) ((x - w) / b i) →
      combo b (fun j ↦ if j = i then t else spanCoord b w hw j) ∈
        {y : L | (y - w) ≤ᵥ (x - w)} := by
    intro w hw t ht
    let c : Fin n → K := fun j ↦ if j = i then t else spanCoord b w hw j
    let y := combo b c
    have hymem : y ∈ Submodule.span K (Set.range b) := combo_mem_span b c
    have hcoord : spanCoord b y hymem = c := spanCoord_combo hli c hymem
    change y ∈ closedBall w (x - w)
    rw [mem_closedBall_iff_forall_coord_of_mem hb hymem hw]
    intro j
    have hyj : spanCoord b y hymem j = c j := congrFun hcoord j
    rw [hyj]
    by_cases hj : j = i
    · subst hj
      have : c j = t := by simp [c]
      rw [this]
      exact (hproj w hw t).mp ht
    · have : c j = spanCoord b w hw j := by simp [c, hj]
      rw [this, sub_self, map_zero, zero_mul]
      change (0 : L) ≤ᵥ (x - w)
      rw [(valuation L).vle_iff_le, map_zero]
      exact bot_le
  rcases approxSet_nested (x := x) (w₁ := w₁) (w₂ := w₂) with h | h
  · left
    intro t ht
    let c : Fin n → K := fun j ↦ if j = i then t else spanCoord b w₁ hw₁ j
    let y := combo b c
    have hymem : y ∈ Submodule.span K (Set.range b) := combo_mem_span b c
    have hcoord : spanCoord b y hymem = c := spanCoord_combo hli c hymem
    have hy1 : (y - w₁) ≤ᵥ (x - w₁) := hy_in w₁ hw₁ t ht
    have hy2 : (y - w₂) ≤ᵥ (x - w₂) := h hy1
    have hy2' : y ∈ closedBall w₂ (x - w₂) := hy2
    rw [mem_closedBall_iff_forall_coord_of_mem hb hymem hw₂] at hy2'
    have := hy2' i
    have hyi : spanCoord b y hymem i = t := by
      have := congrFun hcoord i
      simpa [c] using this
    rw [hyi] at this
    exact (hproj w₂ hw₂ t).mpr this
  · right
    intro t ht
    let c : Fin n → K := fun j ↦ if j = i then t else spanCoord b w₂ hw₂ j
    let y := combo b c
    have hymem : y ∈ Submodule.span K (Set.range b) := combo_mem_span b c
    have hcoord : spanCoord b y hymem = c := spanCoord_combo hli c hymem
    have hy2 : (y - w₂) ≤ᵥ (x - w₂) := hy_in w₂ hw₂ t ht
    have hy1 : (y - w₁) ≤ᵥ (x - w₁) := h hy2
    have hy1' : y ∈ closedBall w₁ (x - w₁) := hy1
    rw [mem_closedBall_iff_forall_coord_of_mem hb hymem hw₁] at hy1'
    have := hy1' i
    have hyi : spanCoord b y hymem i = t := by
      have := congrFun hcoord i
      simpa [c] using this
    rw [hyi] at this
    exact (hproj w₁ hw₁ t).mpr this

/-- A point of the span closest to `x`, when the span has a valuation basis
and `K` is spherically complete. (Kuhlmann, Lemma 11.26) -/
lemma exists_bestApprox_span
    (hK : IsSphericallyComplete (K := K))
    {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (x : L) :
    ∃ a ∈ Submodule.span K (Set.range b),
      ∀ w ∈ Submodule.span K (Set.range b),
        valuation L (x - a) ≤ valuation L (x - w) := by
  classical
  let W := Submodule.span K (Set.range b)
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    intro w hw
    have : w = 0 := by
      obtain ⟨c, hc⟩ := exists_coords_of_mem_span (K := K) hw
      simpa using hc
    rw [this]
  · let memW (w : W) : (w : L) ∈ Submodule.span K (Set.range b) := w.2
    have hcoord : ∀ i : Fin n,
        (⋂ w : W, genClosedBall (L := L)
          (spanCoord b w (memW w) i) ((x - w) / b i)).Nonempty := by
      intro i
      refine nonempty_iInter_genClosedBall hK
        (fun w : W ↦ spanCoord b w (memW w) i)
        (fun w : W ↦ (x - w) / b i) ?_
      intro w₁ w₂
      exact coord_approx_nested hb x w₁ w₂ w₁.2 w₂.2 i
    choose t ht using hcoord
    let a := combo b t
    have hamem : a ∈ Submodule.span K (Set.range b) := combo_mem_span b t
    refine ⟨a, hamem, ?_⟩
    intro w hw
    let hli := linearIndependent_of_isValuationIndependentFamily hb
    have hac : spanCoord b a hamem = t := spanCoord_combo hli t hamem
    have ha_in : (a - w) ≤ᵥ (x - w) := by
      change a ∈ closedBall w (x - w)
      rw [mem_closedBall_iff_forall_coord_of_mem hb hamem hw]
      intro i
      have hai : spanCoord b a hamem i = t i := congrFun hac i
      rw [hai]
      have hti : t i ∈ genClosedBall (L := L)
          (spanCoord b w hw i) ((x - w) / b i) :=
        Set.mem_iInter.mp (ht i) ⟨w, hw⟩
      have heq := coordBall_eq_genClosedBall hb.1 i (spanCoord b w hw i) (x - w)
      rw [← heq] at hti
      exact hti
    have ha' : valuation L (a - w) ≤ valuation L (x - w) :=
      (valuation L).vle_iff_le.mp ha_in
    -- v(x-a) ≤ max(v(x-w), v(w-a))
    rw [show x - a = (x - w) + (w - a) by ring]
    refine (Valuation.map_add_le_max' (valuation L) _ _).trans (max_le le_rfl ?_)
    rw [show w - a = -(a - w) by ring]
    change valuation L (-(a - w)) ≤ _
    rw [Valuation.map_neg]
    exact ha'

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Appending `x - a` to a valuation-independent family, where `a` is a best
approximation of `x` from the span, preserves valuation independence. (Kuhlmann, Lemma 11.26) -/
lemma isValuationIndependentFamily_snoc
    {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    {x a : L}
    (ha : a ∈ Submodule.span K (Set.range b))
    (hbest : ∀ w ∈ Submodule.span K (Set.range b),
      valuation L (x - a) ≤ valuation L (x - w))
    (hx : x ∉ Submodule.span K (Set.range b)) :
    IsValuationIndependentFamily (K := K) (Fin.snoc (α := fun _ ↦ L) b (x - a)) := by
  classical
  have hd : x - a ≠ 0 := by
    intro h
    apply hx
    have : x = a := sub_eq_zero.mp h
    rwa [this]
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hd
    · simpa using hb.1 j
  · intro c
    let c0 : Fin n → K := fun i ↦ c i.castSucc
    let dcoef := c (Fin.last n)
    have hsum : ∑ i, algebraMap K L (c i) * Fin.snoc (α := fun _ ↦ L) b (x - a) i =
        (∑ i, algebraMap K L (c0 i) * b i) +
          algebraMap K L dcoef * (x - a) := by
      rw [Fin.sum_univ_castSucc]
      simp [c0, dcoef, Fin.snoc_castSucc, Fin.snoc_last]
    rw [hsum]
    have hsup : (Finset.univ.sup fun i ↦
        valuation L (algebraMap K L (c i) *
          Fin.snoc (α := fun _ ↦ L) b (x - a) i)) =
        max (Finset.univ.sup fun i ↦
          valuation L (algebraMap K L (c0 i) * b i))
          (valuation L (algebraMap K L dcoef * (x - a))) := by
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_iff]
        by_cases hi : i = Fin.last n
        · exact Or.inl hi
        · exact Or.inr ⟨i.castPred hi, trivial, Fin.castSucc_castPred i hi⟩
      rw [huniv, Finset.sup_insert, Finset.sup_map]
      simp only [c0, dcoef, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc,
        map_mul, Fin.coe_castSuccEmb]
      rw [max_comm]
    rw [hsup]
    let w := ∑ i, algebraMap K L (c0 i) * b i
    have hw : w ∈ Submodule.span K (Set.range b) := by
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hwval : valuation L w =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c0 i) * b i) :=
      hb.2 c0
    by_cases hd0 : dcoef = 0
    · simp only [hd0, dcoef, map_zero, zero_mul, add_zero]
      rw [hwval]
      simp
    · let w' := a - (algebraMap K L dcoef)⁻¹ * w
      have hw' : w' ∈ Submodule.span K (Set.range b) := by
        refine Submodule.sub_mem _ ha ?_
        have : (algebraMap K L dcoef)⁻¹ * w = dcoef⁻¹ • w := by
          rw [Algebra.smul_def, map_inv₀]
        rw [this]
        exact Submodule.smul_mem _ _ hw
      have hdist : valuation L (x - a) ≤ valuation L (x - w') := hbest w' hw'
      have hscale : x - w' = (algebraMap K L dcoef)⁻¹ *
          (w + algebraMap K L dcoef * (x - a)) := by
        simp [w']
        field_simp [hd0]
        ring
      by_cases hlt : valuation L (w + algebraMap K L dcoef * (x - a)) <
          max (valuation L w) (valuation L (algebraMap K L dcoef * (x - a)))
      · have heq : valuation L w =
            valuation L (algebraMap K L dcoef * (x - a)) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have := Valuation.map_add_eq_of_lt_right (valuation L) h
            have hadd := Valuation.map_add_eq_of_lt_right (valuation L) h
            rw [hadd] at hlt
            have hmax : max (valuation L w)
                (valuation L (algebraMap K L dcoef * (x - a))) ≤
                valuation L (algebraMap K L dcoef * (x - a)) := by
              rw [max_eq_right h.le]
            exact (not_lt_of_ge hmax) hlt
          · have := Valuation.map_add_eq_of_lt_left (valuation L) h
            rw [this] at hlt
            have hmax : max (valuation L w)
                (valuation L (algebraMap K L dcoef * (x - a))) ≤
                valuation L w := by
              rw [max_eq_left h.le]
            exact (not_lt_of_ge hmax) hlt
        have hcancel : valuation L (w + algebraMap K L dcoef * (x - a)) <
            valuation L (algebraMap K L dcoef * (x - a)) := by
          rwa [heq, max_self] at hlt
        have hdcoef : algebraMap K L dcoef ≠ 0 := (map_ne_zero _).mpr hd0
        have hlt' : valuation L (x - w') < valuation L (x - a) := by
          have hpos : 0 < (valuation L (algebraMap K L dcoef))⁻¹ :=
            inv_pos.mpr (lt_of_le_of_ne bot_le
              ((Valuation.ne_zero_iff _).mpr hdcoef).symm)
          have hmul := mul_lt_mul_of_pos_left hcancel hpos
          have hright : (valuation L (algebraMap K L dcoef))⁻¹ *
              valuation L (algebraMap K L dcoef * (x - a)) =
              valuation L (x - a) := by
            rw [map_mul, ← mul_assoc, inv_mul_cancel₀
              ((Valuation.ne_zero_iff _).mpr hdcoef), one_mul]
          have hleft : (valuation L (algebraMap K L dcoef))⁻¹ *
              valuation L (w + algebraMap K L dcoef * (x - a)) =
              valuation L (x - w') := by
            rw [hscale, map_mul, map_inv₀]
          rw [hleft, hright] at hmul
          exact hmul
        exact (not_lt_of_ge hdist hlt').elim
      · have hge : max (valuation L w)
            (valuation L (algebraMap K L dcoef * (x - a))) ≤
            valuation L (w + algebraMap K L dcoef * (x - a)) :=
          le_of_not_gt hlt
        have hle : valuation L (w + algebraMap K L dcoef * (x - a)) ≤
            max (valuation L w)
              (valuation L (algebraMap K L dcoef * (x - a))) :=
          Valuation.map_add_le_max' _ _ _
        have hwdef : w = ∑ i, algebraMap K L (c0 i) * b i := rfl
        rw [← hwdef, ← hwval]
        exact le_antisymm hle hge

/-- A maximal-length valuation-independent family spans the extension. (Kuhlmann, Lemma 11.26) -/
lemma span_eq_top_of_maximal_valuationIndependent
    (hK : IsSphericallyComplete (K := K))
    {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (hmax : ∀ (m : ℕ) (b' : Fin m → L),
      IsValuationIndependentFamily (K := K) b' → m ≤ n) :
    Submodule.span K (Set.range b) = ⊤ := by
  by_contra hspan
  have hx0 : ∃ x, x ∉ Submodule.span K (Set.range b) := by
    by_contra hnone
    push Not at hnone
    exact hspan (Submodule.eq_top_iff'.mpr hnone)
  obtain ⟨x, hx⟩ := hx0
  obtain ⟨a, ha, hbest⟩ := exists_bestApprox_span hK hb x
  have hsnoc := isValuationIndependentFamily_snoc hb ha hbest hx
  have := hmax (n + 1) (Fin.snoc (α := fun _ ↦ L) b (x - a)) hsnoc
  omega

/-- **Kuhlmann, Theorem 11.27**: a finite extension of a spherically complete
field is spherically complete. -/
theorem IsSphericallyComplete.of_finiteDimensional
    [FiniteDimensional K L]
    (hK : IsSphericallyComplete (K := K)) :
    IsSphericallyComplete (K := L) := by
  obtain ⟨n, b, hb, hmax⟩ := exists_maximal_valuationIndependentFamily (K := K) (L := L)
  have hspan := span_eq_top_of_maximal_valuationIndependent hK hb hmax
  exact isSphericallyComplete_of_valuationIndependent_span hK hb hspan

/-- Finite extensions of maximal valued fields are maximal.
(Kuhlmann, Theorem 11.27 and Theorem 8.28) -/
theorem IsMaximalField.of_finiteDimensional
    [FiniteDimensional K L]
    (hK : IsMaximalField K) :
    IsMaximalField L := by
  have hsph : IsSphericallyComplete (K := K) := hK.isSphericallyComplete
  have hsphL : IsSphericallyComplete (K := L) :=
    IsSphericallyComplete.of_finiteDimensional hsph
  exact hsphL.isMaximalField

end ValuativeRel
