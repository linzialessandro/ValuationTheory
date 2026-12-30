/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.GeneralizedBall
public import ValuationTheory.Tame.ValuationBasis

/-!
# Valuation-independent families in finite extensions

A finite family is valuation independent when the valuation of every linear
combination is the maximum of the valuations of its terms. A maximal such
family is a valuation basis of a finite extension of a spherically complete
field.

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

/-- A finite family is valuation independent when
`v (∑ cᵢ bᵢ) = maxᵢ v (cᵢ bᵢ)`. (Kuhlmann, Lemma 11.26) -/
def IsValuationIndependentFamily {n : ℕ} (b : Fin n → L) : Prop :=
  (∀ i, b i ≠ 0) ∧
    ∀ c : Fin n → K,
      valuation L (∑ i, algebraMap K L (c i) * b i) =
        Finset.univ.sup fun i ↦ valuation L (algebraMap K L (c i) * b i)

omit [ValuativeRel K] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma linearIndependent_of_isValuationIndependentFamily {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b) : LinearIndependent K b := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hsum : ∑ j, algebraMap K L (c j) * b j = 0 := by
    simpa [Algebra.smul_def] using hc
  have hsup := hb.2 c
  rw [hsum, map_zero] at hsup
  have hle : valuation L (algebraMap K L (c i) * b i) ≤ 0 := by
    rw [hsup]
    exact Finset.le_sup (f := fun j ↦ valuation L (algebraMap K L (c j) * b j))
      (Finset.mem_univ i)
  have hz : algebraMap K L (c i) * b i = 0 :=
    (Valuation.zero_iff _).mp (le_antisymm hle bot_le)
  exact (mul_eq_zero.mp hz).resolve_right (hb.1 i) |> (map_eq_zero _).mp

omit [ValuativeRel K] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma isValuationIndependentFamily_empty :
    IsValuationIndependentFamily (K := K) (L := L) (Fin.elim0 : Fin 0 → L) := by
  refine ⟨fun i ↦ Fin.elim0 i, fun c ↦ ?_⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.sup_empty, map_zero]
  rfl

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- A valuation-independent family of maximal length. (Kuhlmann, Lemma 11.26) -/
lemma exists_maximal_valuationIndependentFamily [FiniteDimensional K L] :
    ∃ (n : ℕ) (b : Fin n → L),
      IsValuationIndependentFamily (K := K) b ∧
        ∀ (m : ℕ) (b' : Fin m → L),
          IsValuationIndependentFamily (K := K) b' → m ≤ n := by
  classical
  let S : Set ℕ := {n | ∃ b : Fin n → L, IsValuationIndependentFamily (K := K) b}
  have hS : S.Nonempty := ⟨0, Fin.elim0, isValuationIndependentFamily_empty⟩
  have hbd : ∀ n ∈ S, n ≤ Module.finrank K L := by
    rintro n ⟨b, hb⟩
    have := linearIndependent_of_isValuationIndependentFamily hb
    simpa using this.fintype_card_le_finrank
  obtain ⟨n, hnS, hmax⟩ := Set.exists_max_image S id (Set.finite_iff_bddAbove.mpr
    ⟨Module.finrank K L, fun n hn ↦ hbd n hn⟩) hS
  obtain ⟨b, hb⟩ := hnS
  refine ⟨n, b, hb, ?_⟩
  intro m b' hb'
  exact hmax m ⟨b', hb'⟩

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma exists_coords_of_mem_span {n : ℕ} {b : Fin n → L} {x : L}
    (hx : x ∈ Submodule.span K (Set.range b)) :
    ∃ c : Fin n → K, x = ∑ i, algebraMap K L (c i) * b i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  refine ⟨c, ?_⟩
  rw [← hc]
  simp [Algebra.smul_def]

/-- Chosen coordinates of an element of the span. (Kuhlmann, Lemma 11.26) -/
noncomputable def spanCoord {n : ℕ} (b : Fin n → L) (x : L)
    (hx : x ∈ Submodule.span K (Set.range b)) : Fin n → K :=
  Classical.choose (exists_coords_of_mem_span (K := K) hx)

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma spanCoord_spec {n : ℕ} (b : Fin n → L) (x : L)
    (hx : x ∈ Submodule.span K (Set.range b)) :
    x = ∑ i, algebraMap K L (spanCoord b x hx i) * b i :=
  Classical.choose_spec (exists_coords_of_mem_span (K := K) hx)

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma coordBall_eq_genClosedBall {n : ℕ} {b : Fin n → L} (hb : ∀ i, b i ≠ 0)
    (i : Fin n) (centre : K) (ρ : L) :
    {t : K | algebraMap K L (t - centre) * b i ≤ᵥ ρ} =
      genClosedBall (L := L) centre (ρ / b i) := by
  ext t
  constructor
  · intro ht
    change algebraMap K L (t - centre) ≤ᵥ ρ / b i
    have ht' : valuation L (algebraMap K L (t - centre) * b i) ≤ valuation L ρ :=
      (valuation L).vle_iff_le.mp ht
    rw [(valuation L).vle_iff_le, map_div₀]
    have hbi : valuation L (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
    rw [le_div_iff₀ (lt_of_le_of_ne bot_le hbi.symm)]
    rwa [← map_mul]
  · intro ht
    change algebraMap K L (t - centre) ≤ᵥ ρ / b i at ht
    have ht' : valuation L (algebraMap K L (t - centre)) ≤
        valuation L (ρ / b i) := (valuation L).vle_iff_le.mp ht
    change algebraMap K L (t - centre) * b i ≤ᵥ ρ
    rw [(valuation L).vle_iff_le, map_mul]
    rw [map_div₀] at ht'
    have hbi : 0 < valuation L (b i) :=
      lt_of_le_of_ne bot_le ((Valuation.ne_zero_iff _).mpr (hb i)).symm
    rwa [le_div_iff₀ hbi] at ht'

omit [ValuativeRel K] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma valuation_sub_eq_sup_coords {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (hspan : Submodule.span K (Set.range b) = ⊤)
    (x z : L) :
    valuation L (x - z) =
      Finset.univ.sup fun i ↦
        valuation L
          (algebraMap K L
            (spanCoord b x (hspan ▸ Submodule.mem_top) i -
              spanCoord b z (hspan ▸ Submodule.mem_top) i) * b i) := by
  let hx : x ∈ Submodule.span K (Set.range b) := hspan ▸ Submodule.mem_top
  let hz : z ∈ Submodule.span K (Set.range b) := hspan ▸ Submodule.mem_top
  have hx' := spanCoord_spec b x hx
  have hz' := spanCoord_spec b z hz
  have hdiff : x - z =
      ∑ i, algebraMap K L
        (spanCoord b x hx i - spanCoord b z hz i) * b i := by
    nth_rw 1 [hx']
    nth_rw 1 [hz']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sub, sub_mul]
  rw [hdiff]
  exact hb.2 _

omit [ValuativeRel K] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma mem_closedBall_iff_forall_coord {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (hspan : Submodule.span K (Set.range b) = ⊤)
    (x z ρ : L) :
    x ∈ closedBall z ρ ↔
      ∀ i, algebraMap K L
        (spanCoord b x (hspan ▸ Submodule.mem_top) i -
          spanCoord b z (hspan ▸ Submodule.mem_top) i) * b i ≤ᵥ ρ := by
  constructor
  · intro hx i
    have hx' : valuation L (x - z) ≤ valuation L ρ :=
      (valuation L).vle_iff_le.mp hx
    rw [valuation_sub_eq_sup_coords hb hspan] at hx'
    rw [(valuation L).vle_iff_le]
    exact (Finset.le_sup (f := fun i ↦ valuation L
      (algebraMap K L
        (spanCoord b x (hspan ▸ Submodule.mem_top) i -
          spanCoord b z (hspan ▸ Submodule.mem_top) i) * b i))
      (Finset.mem_univ i)).trans hx'
  · intro h
    change (x - z) ≤ᵥ ρ
    rw [(valuation L).vle_iff_le, valuation_sub_eq_sup_coords hb hspan]
    refine Finset.sup_le fun i _ ↦ ?_
    exact (valuation L).vle_iff_le.mp (h i)

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in
/-- Linear combination of a family. (Kuhlmann, Lemma 11.26) -/
noncomputable def combo {n : ℕ} (b : Fin n → L) (c : Fin n → K) : L :=
  ∑ i, algebraMap K L (c i) * b i

omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma spanCoord_combo {n : ℕ} {b : Fin n → L}
    (hli : LinearIndependent K b) (c : Fin n → K)
    (hc : combo b c ∈ Submodule.span K (Set.range b)) :
    spanCoord b (combo b c) hc = c := by
  have hspec := spanCoord_spec b (combo b c) hc
  have hsum : ∑ i, (spanCoord b (combo b c) hc i - c i) • b i = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    have h1 : ∑ i, spanCoord b (combo b c) hc i • b i = combo b c := by
      simpa [combo, Algebra.smul_def] using hspec.symm
    have h2 : ∑ i, c i • b i = combo b c := by
      simp [combo, Algebra.smul_def]
    rw [h1, h2, sub_self]
  have := (Fintype.linearIndependent_iff.mp hli)
    (fun i ↦ spanCoord b (combo b c) hc i - c i) hsum
  ext i
  exact sub_eq_zero.mp (this i)


omit [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma combo_mem_span {n : ℕ} (b : Fin n → L) (c : Fin n → K) :
    combo b c ∈ Submodule.span K (Set.range b) := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coordinate projections of nested balls are nested. (Kuhlmann, Lemma 11.26) -/
lemma coord_genClosedBall_nested {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (hspan : Submodule.span K (Set.range b) = ⊤)
    (z ρ : L → L)
    (hnest : IsNestedBallFamily fun l ↦ closedBall (z l) (ρ l))
    (i : Fin n) (l m : L) :
    genClosedBall (L := L)
        (spanCoord b (z l) (hspan ▸ Submodule.mem_top) i) (ρ l / b i) ⊆
      genClosedBall (L := L)
        (spanCoord b (z m) (hspan ▸ Submodule.mem_top) i) (ρ m / b i) ∨
    genClosedBall (L := L)
        (spanCoord b (z m) (hspan ▸ Submodule.mem_top) i) (ρ m / b i) ⊆
      genClosedBall (L := L)
        (spanCoord b (z l) (hspan ▸ Submodule.mem_top) i) (ρ l / b i) := by
  classical
  let mem (x : L) : x ∈ Submodule.span K (Set.range b) :=
    hspan ▸ Submodule.mem_top
  have hli := linearIndependent_of_isValuationIndependentFamily hb
  have hproj : ∀ l t,
      t ∈ genClosedBall (L := L) (spanCoord b (z l) (mem (z l)) i) (ρ l / b i) ↔
        algebraMap K L (t - spanCoord b (z l) (mem (z l)) i) * b i ≤ᵥ ρ l := by
    intro l t
    rw [← coordBall_eq_genClosedBall hb.1 i]
    rfl
  rcases hnest l m with h | h
  · left
    intro t ht
    let c : Fin n → K := fun j ↦
      if j = i then t else spanCoord b (z l) (mem (z l)) j
    let x := combo b c
    have hxmem : x ∈ Submodule.span K (Set.range b) := combo_mem_span b c
    have hcoord : spanCoord b x hxmem = c := spanCoord_combo hli c hxmem
    have hxball : x ∈ closedBall (z l) (ρ l) := by
      rw [mem_closedBall_iff_forall_coord hb hspan]
      intro j
      have hxj : spanCoord b x (hspan ▸ Submodule.mem_top) j = c j :=
        congrFun hcoord j
      rw [hxj]
      by_cases hj : j = i
      · subst hj
        have : c j = t := by simp [c]
        rw [this]
        exact (hproj l t).mp ht
      · have : c j = spanCoord b (z l) (mem (z l)) j := by simp [c, hj]
        rw [this, sub_self, map_zero, zero_mul]
        change (0 : L) ≤ᵥ ρ l
        rw [(valuation L).vle_iff_le, map_zero]
        exact bot_le
    have hxballm : x ∈ closedBall (z m) (ρ m) := h hxball
    rw [mem_closedBall_iff_forall_coord hb hspan] at hxballm
    have := hxballm i
    have hxj : spanCoord b x (hspan ▸ Submodule.mem_top) i = t := by
      have := congrFun hcoord i
      simpa [c] using this
    rw [hxj] at this
    exact (hproj m t).mpr this
  · right
    intro t ht
    let c : Fin n → K := fun j ↦
      if j = i then t else spanCoord b (z m) (mem (z m)) j
    let x := combo b c
    have hxmem : x ∈ Submodule.span K (Set.range b) := combo_mem_span b c
    have hcoord : spanCoord b x hxmem = c := spanCoord_combo hli c hxmem
    have hxball : x ∈ closedBall (z m) (ρ m) := by
      rw [mem_closedBall_iff_forall_coord hb hspan]
      intro j
      have hxj : spanCoord b x (hspan ▸ Submodule.mem_top) j = c j :=
        congrFun hcoord j
      rw [hxj]
      by_cases hj : j = i
      · subst hj
        have : c j = t := by simp [c]
        rw [this]
        exact (hproj m t).mp ht
      · have : c j = spanCoord b (z m) (mem (z m)) j := by simp [c, hj]
        rw [this, sub_self, map_zero, zero_mul]
        change (0 : L) ≤ᵥ ρ m
        rw [(valuation L).vle_iff_le, map_zero]
        exact bot_le
    have hxballl : x ∈ closedBall (z l) (ρ l) := h hxball
    rw [mem_closedBall_iff_forall_coord hb hspan] at hxballl
    have := hxballl i
    have hxj : spanCoord b x (hspan ▸ Submodule.mem_top) i = t := by
      have := congrFun hcoord i
      simpa [c] using this
    rw [hxj] at this
    exact (hproj l t).mpr this

/-- **Kuhlmann, Lemma 11.26**, field case: if a finite extension has a
valuation basis over a spherically complete field, it is spherically complete. -/
theorem isSphericallyComplete_of_valuationIndependent_span
    (hK : IsSphericallyComplete (K := K))
    {n : ℕ} {b : Fin n → L}
    (hb : IsValuationIndependentFamily (K := K) b)
    (hspan : Submodule.span K (Set.range b) = ⊤) :
    IsSphericallyComplete (K := L) := by
  classical
  intro z ρ _hne hnest
  let mem (x : L) : x ∈ Submodule.span K (Set.range b) :=
    hspan ▸ Submodule.mem_top
  have hli := linearIndependent_of_isValuationIndependentFamily hb
  by_cases hn : n = 0
  · subst hn
    have hzero : ∀ x : L, x = 0 := by
      intro x
      have := spanCoord_spec b x (mem x)
      simpa using this
    refine ⟨0, Set.mem_iInter.mpr fun l ↦ ?_⟩
    have hz0 : z l = 0 := hzero _
    rw [hz0]
    exact centre_mem_closedBall _ _
  · have hcoord : ∀ i : Fin n,
        (⋂ l, genClosedBall (L := L)
          (spanCoord b (z l) (mem (z l)) i) (ρ l / b i)).Nonempty := by
      intro i
      exact nonempty_iInter_genClosedBall hK
        (fun l ↦ spanCoord b (z l) (mem (z l)) i)
        (fun l ↦ ρ l / b i)
        (fun l m ↦ coord_genClosedBall_nested hb hspan z ρ hnest i l m)
    choose t ht using hcoord
    let x := combo b t
    refine ⟨x, Set.mem_iInter.mpr fun l ↦ ?_⟩
    rw [mem_closedBall_iff_forall_coord hb hspan]
    intro i
    have hxmem : x ∈ Submodule.span K (Set.range b) := combo_mem_span b t
    have hxc : spanCoord b x hxmem = t := spanCoord_combo hli t hxmem
    have hxj : spanCoord b x (hspan ▸ Submodule.mem_top) i = t i :=
      congrFun hxc i
    rw [hxj]
    have hti : t i ∈ genClosedBall (L := L)
        (spanCoord b (z l) (mem (z l)) i) (ρ l / b i) :=
      Set.mem_iInter.mp (ht i) l
    have heq := coordBall_eq_genClosedBall hb.1 i
      (spanCoord b (z l) (mem (z l)) i) (ρ l)
    rw [← heq] at hti
    exact hti


end ValuativeRel
