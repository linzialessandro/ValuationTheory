/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaximalSphericallyComplete

/-!
# Generalized closed balls

A closed ball whose radius is measured in an extension of the value group.
In a spherically complete field, a nested family of nonempty generalized
closed balls still has nonempty intersection. This is used for coordinate
projections of balls in a finite extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 11.26
  and Theorem 11.27.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Closed ball with centre `c` and radius measured by `ρ` in an extension `L`.
(Kuhlmann, Lemma 11.26) -/
def genClosedBall {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (c : K) (ρ : L) : Set K :=
  {t | algebraMap K L (t - c) ≤ᵥ ρ}

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma mem_genClosedBall {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] {c t : K} {ρ : L} :
    t ∈ genClosedBall (L := L) c ρ ↔ algebraMap K L (t - c) ≤ᵥ ρ :=
  Iff.rfl

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma centre_mem_closedBall (c γ : K) : c ∈ closedBall c γ := by
  change (c - c) ≤ᵥ γ
  simp

/-- Closed balls that meet are nested. (Kuhlmann, Lemma 11.26) -/
lemma closedBall_subset_or_subset_of_mem {c d γ δ x : K}
    (hx1 : x ∈ closedBall c γ) (hx2 : x ∈ closedBall d δ) :
    closedBall c γ ⊆ closedBall d δ ∨ closedBall d δ ⊆ closedBall c γ := by
  have hx1' : valuation K (x - c) ≤ valuation K γ := (valuation K).vle_iff_le.mp hx1
  have hx2' : valuation K (x - d) ≤ valuation K δ := (valuation K).vle_iff_le.mp hx2
  rcases le_total (valuation K γ) (valuation K δ) with h | h
  · left
    intro y hy
    have hy' : valuation K (y - c) ≤ valuation K γ := (valuation K).vle_iff_le.mp hy
    have hcd : valuation K (c - d) ≤ valuation K δ := by
      rw [show c - d = (c - x) + (x - d) by ring]
      refine (Valuation.map_add_le_max' (valuation K) _ _).trans (max_le ?_ hx2')
      rw [show c - x = -(x - c) by ring]
      change valuation K (-(x - c)) ≤ _
      rw [Valuation.map_neg]
      exact hx1'.trans h
    change (y - d) ≤ᵥ δ
    rw [(valuation K).vle_iff_le, show y - d = (y - c) + (c - d) by ring]
    exact (Valuation.map_add_le_max' (valuation K) _ _).trans
      (max_le (hy'.trans h) hcd)
  · right
    intro y hy
    have hy' : valuation K (y - d) ≤ valuation K δ := (valuation K).vle_iff_le.mp hy
    have hdc : valuation K (d - c) ≤ valuation K γ := by
      rw [show d - c = (d - x) + (x - c) by ring]
      refine (Valuation.map_add_le_max' (valuation K) _ _).trans (max_le ?_ hx1')
      rw [show d - x = -(x - d) by ring]
      change valuation K (-(x - d)) ≤ _
      rw [Valuation.map_neg]
      exact hx2'.trans h
    change (y - c) ≤ᵥ γ
    rw [(valuation K).vle_iff_le, show y - c = (y - d) + (d - c) by ring]
    exact (Valuation.map_add_le_max' (valuation K) _ _).trans
      (max_le (hy'.trans h) hdc)

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma centre_mem_genClosedBall {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] (c : K) (ρ : L) :
    c ∈ genClosedBall (L := L) c ρ := by
  change algebraMap K L (c - c) ≤ᵥ ρ
  simp

/-- Intersection of all closed balls containing `S`. (Kuhlmann, Lemma 11.26) -/
def ballHull (S : Set K) : Set K :=
  ⋂₀ {B | ∃ c γ : K, B = closedBall c γ ∧ S ⊆ B}

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma subset_ballHull (S : Set K) : S ⊆ ballHull S := by
  intro x hx
  refine Set.mem_sInter.mpr ?_
  rintro B ⟨c, γ, rfl, hSB⟩
  exact hSB hx

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma ballHull_subset_of_subset_closedBall {S : Set K} {c γ : K}
    (h : S ⊆ closedBall c γ) : ballHull S ⊆ closedBall c γ := by
  intro x hx
  exact Set.mem_sInter.mp hx _ ⟨c, γ, rfl, h⟩

/-- If a generalized ball is properly contained in another, its hull is
contained in the larger ball. (Kuhlmann, Lemma 11.26) -/
lemma ballHull_genClosedBall_subset_of_ssubset
    {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    {c d : K} {ρ σ : L}
    (hsub : genClosedBall (L := L) c ρ ⊆ genClosedBall (L := L) d σ)
    (hne : ¬ genClosedBall (L := L) d σ ⊆ genClosedBall (L := L) c ρ) :
    ballHull (genClosedBall (L := L) c ρ) ⊆
      genClosedBall (L := L) d σ := by
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hne
  have hcA : c ∈ genClosedBall (L := L) c ρ := centre_mem_genClosedBall c ρ
  have hcB : c ∈ genClosedBall (L := L) d σ := hsub hcA
  have hAB : genClosedBall (L := L) c ρ ⊆ closedBall c (y - c) := by
    intro x hx
    have hx' : valuation L (algebraMap K L (x - c)) ≤ valuation L ρ :=
      (valuation L).vle_iff_le.mp hx
    have hy' : ¬ valuation L (algebraMap K L (y - c)) ≤ valuation L ρ := by
      intro h
      exact hyA ((valuation L).vle_iff_le.mpr h)
    have hlt : valuation L ρ < valuation L (algebraMap K L (y - c)) :=
      lt_of_not_ge hy'
    change (x - c) ≤ᵥ (y - c)
    rw [(valuation K).vle_iff_le]
    have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
    rw [← hm.le_iff_le, mapValueGroupWithZero_valuation,
      mapValueGroupWithZero_valuation]
    exact hx'.trans hlt.le
  have hCB : closedBall c (y - c) ⊆ genClosedBall (L := L) d σ := by
    intro x hx
    have hx' : valuation K (x - c) ≤ valuation K (y - c) :=
      (valuation K).vle_iff_le.mp hx
    have hcB' : valuation L (algebraMap K L (c - d)) ≤ valuation L σ :=
      (valuation L).vle_iff_le.mp hcB
    have hyB' : valuation L (algebraMap K L (y - d)) ≤ valuation L σ :=
      (valuation L).vle_iff_le.mp hyB
    have hyc : valuation L (algebraMap K L (y - c)) ≤ valuation L σ := by
      rw [show algebraMap K L (y - c) =
          algebraMap K L (y - d) - algebraMap K L (c - d) by
        rw [← map_sub]; ring_nf]
      exact (Valuation.map_sub_le (valuation L) hyB' hcB')
    have hxc : valuation L (algebraMap K L (x - c)) ≤
        valuation L (algebraMap K L (y - c)) := by
      rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
      exact (mapValueGroupWithZero_strictMono (A := K) (B := L)).monotone hx'
    change algebraMap K L (x - d) ≤ᵥ σ
    rw [(valuation L).vle_iff_le,
      show algebraMap K L (x - d) =
        algebraMap K L (x - c) + algebraMap K L (c - d) by
      rw [← map_add]; ring_nf]
    exact (Valuation.map_add_le_max' (valuation L) _ _).trans
      (max_le (hxc.trans hyc) hcB')
  exact (ballHull_subset_of_subset_closedBall hAB).trans hCB

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma exists_closedBall_superset_genClosedBall
    {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    {c : K} {ρ : L}
    (h : genClosedBall (L := L) c ρ ≠ Set.univ) :
    ∃ γ : K, genClosedBall (L := L) c ρ ⊆ closedBall c γ := by
  have hy0 : ∃ y, y ∉ genClosedBall (L := L) c ρ := by
    by_contra hnone
    push Not at hnone
    exact h (Set.eq_univ_of_forall hnone)
  obtain ⟨y, hy⟩ := hy0
  refine ⟨y - c, ?_⟩
  intro x hx
  have hx' : valuation L (algebraMap K L (x - c)) ≤ valuation L ρ :=
    (valuation L).vle_iff_le.mp hx
  have hy' : ¬ valuation L (algebraMap K L (y - c)) ≤ valuation L ρ := by
    intro hle
    exact hy ((valuation L).vle_iff_le.mpr hle)
  have hlt : valuation L ρ < valuation L (algebraMap K L (y - c)) :=
    lt_of_not_ge hy'
  change (x - c) ≤ᵥ (y - c)
  rw [(valuation K).vle_iff_le, ← (mapValueGroupWithZero_strictMono
    (A := K) (B := L)).le_iff_le, mapValueGroupWithZero_valuation,
    mapValueGroupWithZero_valuation]
  exact hx'.trans hlt.le

/-- A nested nonempty collection of closed balls has nonempty intersection
when `K` is finite. (Kuhlmann, Lemma 11.26) -/
lemma nonempty_sInter_of_nested_closedBalls_of_finite
    [Finite K]
    (ℱ : Set (Set K))
    (hball : ∀ B ∈ ℱ, ∃ c γ : K, B = closedBall c γ)
    (hne : ℱ.Nonempty)
    (hnest : ∀ B ∈ ℱ, ∀ C ∈ ℱ, B ⊆ C ∨ C ⊆ B) :
    (⋂₀ ℱ).Nonempty := by
  classical
  obtain ⟨B0, hB0⟩ := hne
  have hfinF : ℱ.Finite := Set.finite_univ.subset (Set.subset_univ _)
  obtain ⟨B, hBF, hmin⟩ := hfinF.exists_minimal ⟨B0, hB0⟩
  obtain ⟨c, γ, hBeq⟩ := hball B hBF
  subst hBeq
  refine ⟨c, Set.mem_sInter.mpr ?_⟩
  intro C hC
  rcases hnest (closedBall c γ) hBF C hC with h | h
  · exact h (centre_mem_closedBall c γ)
  · have : C = closedBall c γ :=
      Set.Subset.antisymm h (hmin hC h)
    rw [this]
    exact centre_mem_closedBall c γ


omit [Field K] [ValuativeRel K] in

/-- Helper for Kuhlmann Lemma 11.26. -/
lemma exists_equiv_prod_of_infinite [Infinite K] : Nonempty (K ≃ K × K) := by
  have h : Cardinal.mk (K × K) = Cardinal.mk K := by
    rw [Cardinal.mk_prod, Cardinal.lift_id,
      Cardinal.mul_eq_max (Cardinal.aleph0_le_mk K)
        (Cardinal.aleph0_le_mk K), max_self]
  exact Cardinal.eq.mp h.symm

/-- A nested nonempty collection of closed balls has nonempty intersection
in a spherically complete field. (Kuhlmann, Lemma 11.26) -/
lemma nonempty_sInter_of_nested_closedBalls
    (hK : IsSphericallyComplete (K := K))
    (ℱ : Set (Set K))
    (hball : ∀ B ∈ ℱ, ∃ c γ : K, B = closedBall c γ)
    (hne : ℱ.Nonempty)
    (hnest : ∀ B ∈ ℱ, ∀ C ∈ ℱ, B ⊆ C ∨ C ⊆ B) :
    (⋂₀ ℱ).Nonempty := by
  classical
  by_cases hfin : Finite K
  · have := hfin
    exact nonempty_sInter_of_nested_closedBalls_of_finite ℱ hball hne hnest
  · have : Infinite K := not_finite_iff_infinite.mp hfin
    obtain ⟨e⟩ := exists_equiv_prod_of_infinite (K := K)
    obtain ⟨B0, hB0⟩ := hne
    let pairC : K → K := fun a ↦ (e a).1
    let pairγ : K → K := fun a ↦ (e a).2
    let D : K → Set K := fun a ↦
      if closedBall (pairC a) (pairγ a) ∈ ℱ then
        closedBall (pairC a) (pairγ a) else B0
    have hD : ∀ a, D a ∈ ℱ := by
      intro a
      by_cases h : closedBall (pairC a) (pairγ a) ∈ ℱ
      · simp [D, h]
      · simp [D, h, hB0]
    let c : K → K := fun a ↦ Classical.choose (hball (D a) (hD a))
    let γ : K → K := fun a ↦
      Classical.choose (Classical.choose_spec (hball (D a) (hD a)))
    have hDball : ∀ a, D a = closedBall (c a) (γ a) := fun a ↦
      Classical.choose_spec (Classical.choose_spec (hball (D a) (hD a)))
    have hneD : ∀ a, (closedBall (c a) (γ a)).Nonempty := fun a ↦
      ⟨c a, centre_mem_closedBall _ _⟩
    have hnestD : IsNestedBallFamily fun a ↦ closedBall (c a) (γ a) := by
      intro a b
      simpa [← hDball] using hnest (D a) (hD a) (D b) (hD b)
    obtain ⟨z, hz⟩ := hK c γ hneD hnestD
    refine ⟨z, Set.mem_sInter.mpr ?_⟩
    intro B hB
    obtain ⟨cB, γB, hBeq⟩ := hball B hB
    let a := e.symm (cB, γB)
    have hpair : closedBall (pairC a) (pairγ a) = B := by
      simp [pairC, pairγ, a, hBeq]
    have hDa : D a = B := by
      have : closedBall (pairC a) (pairγ a) ∈ ℱ := by rwa [hpair]
      rw [show D a = closedBall (pairC a) (pairγ a) from ite_eq_left this, hpair]
    have hzD : z ∈ closedBall (c a) (γ a) := Set.mem_iInter.mp hz a
    rwa [← hDball, hDa] at hzD


/-- Nested nonempty generalized closed balls have nonempty intersection in a
spherically complete field. (Kuhlmann, Lemma 11.26) -/
lemma nonempty_iInter_genClosedBall
    {L : Type u} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L]
    (hK : IsSphericallyComplete (K := K))
    {ι : Type u} (c : ι → K) (ρ : ι → L)
    (hnest : ∀ i j, genClosedBall (L := L) (c i) (ρ i) ⊆
        genClosedBall (L := L) (c j) (ρ j) ∨
      genClosedBall (L := L) (c j) (ρ j) ⊆
        genClosedBall (L := L) (c i) (ρ i)) :
    (⋂ i, genClosedBall (L := L) (c i) (ρ i)).Nonempty := by
  classical
  by_cases hmin : ∃ i, ∀ j,
      genClosedBall (L := L) (c i) (ρ i) ⊆
        genClosedBall (L := L) (c j) (ρ j)
  · obtain ⟨i, hi⟩ := hmin
    exact ⟨c i, Set.mem_iInter.mpr fun j ↦ hi j (centre_mem_genClosedBall _ _)⟩
  · push Not at hmin
    by_cases huniv : ∀ i, genClosedBall (L := L) (c i) (ρ i) = Set.univ
    · refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
      rw [huniv i]
      exact Set.mem_univ _
    · push Not at huniv
      obtain ⟨i0, hi0⟩ := huniv
      obtain ⟨γ0, hγ0⟩ := exists_closedBall_superset_genClosedBall hi0
      let ℱ : Set (Set K) :=
        {B | (∃ c' γ' : K, B = closedBall c' γ') ∧
          ∃ i, genClosedBall (L := L) (c i) (ρ i) ⊆ B}
      have hB0 : closedBall (c i0) γ0 ∈ ℱ :=
        ⟨⟨c i0, γ0, rfl⟩, i0, hγ0⟩
      have hnestF : ∀ B ∈ ℱ, ∀ C ∈ ℱ, B ⊆ C ∨ C ⊆ B := by
        rintro B ⟨⟨cB, γB, rfl⟩, i, hi⟩ C ⟨⟨cC, γC, rfl⟩, j, hj⟩
        have hci : c i ∈ closedBall cB γB := hi (centre_mem_genClosedBall _ _)
        have hcj : c j ∈ closedBall cC γC := hj (centre_mem_genClosedBall _ _)
        rcases hnest i j with h | h
        · have : c i ∈ closedBall cC γC := hj (h (centre_mem_genClosedBall _ _))
          exact closedBall_subset_or_subset_of_mem hci this
        · have : c j ∈ closedBall cB γB := hi (h (centre_mem_genClosedBall _ _))
          exact closedBall_subset_or_subset_of_mem this hcj
      obtain ⟨z, hz⟩ := nonempty_sInter_of_nested_closedBalls hK ℱ
        (fun B hB ↦ hB.1) ⟨_, hB0⟩ hnestF
      refine ⟨z, Set.mem_iInter.mpr fun i ↦ ?_⟩
      obtain ⟨j, hj⟩ := hmin i
      have hproper : ¬ genClosedBall (L := L) (c i) (ρ i) ⊆
          genClosedBall (L := L) (c j) (ρ j) := hj
      have hsub : genClosedBall (L := L) (c j) (ρ j) ⊆
          genClosedBall (L := L) (c i) (ρ i) :=
        (hnest j i).resolve_right hproper
      have hhull := ballHull_genClosedBall_subset_of_ssubset hsub hproper
      have hzHull : z ∈ ballHull (genClosedBall (L := L) (c j) (ρ j)) := by
        refine Set.mem_sInter.mpr ?_
        rintro B ⟨cB, γB, rfl, hSB⟩
        exact Set.mem_sInter.mp hz _ ⟨⟨cB, γB, rfl⟩, j, hSB⟩
      exact hhull hzHull

end ValuativeRel
