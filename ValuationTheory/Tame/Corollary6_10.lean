/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaximalDefectless
public import ValuationTheory.Tame.ValuationBasis
public import ValuationTheory.Ostrowski.Invariants

/-!
# Defectless form of Kuhlmann, Corollary 6.10

Corollary 6.10 says: if `(L|K, v)` is a vs-defectless extension and `(L, v)` is a maximal
field, then `(K, v)` is a maximal field. This file proves the defectless form for finite
extensions: if `L/K` is finite and defectless (`IsDefectlessIn K L`) and `(L, v)` is maximal,
then `(K, v)` is maximal.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

/-- If a finite extension `L/K` is defectless (`IsDefectlessIn K L`) and the valuation of `L`
is the unique extension of that of `K`, then `L/K` admits a valuation basis
(Kuhlmann, Lemma 6.17).

Note: `[Subsingleton (extensions K L)]` is necessary; without uniqueness of the extension,
a finite defectless extension can have `e(L/K) * f(L/K) < [L : K]` for a given valuation
extension, in which case no valuation basis exists for that valuation. -/
theorem exists_isValuationBasis_of_isDefectlessIn_of_valuativeExtension
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L]
    [Subsingleton (extensions K L)]
    (h : IsDefectlessIn K L) :
    ∃ b : Fin (Module.finrank K L) → L, IsValuationBasis (K := K) b :=
  exists_isValuationBasis_of_isDefectlessIn h

private lemma valuation_le_of_closedBall_subset
    {K : Type u} [Field K] [ValuativeRel K] {c₁ c₂ γ₁ γ₂ : K}
    (hsub : closedBall c₁ γ₁ ⊆ closedBall c₂ γ₂) :
    valuation K (c₁ - c₂) ≤ valuation K γ₂ ∧ valuation K γ₁ ≤ valuation K γ₂ := by
  have hc₁ : valuation K (c₁ - c₂) ≤ valuation K γ₂ :=
    (valuation K).vle_iff_le.mp (hsub (centre_mem_closedBall c₁ γ₁))
  have hγ₁_mem : c₁ + γ₁ ∈ closedBall c₁ γ₁ := by
    change (c₁ + γ₁ - c₁) ≤ᵥ γ₁
    exact (valuation K).vle_iff_le.mpr (by simp)
  have hγ₁' : valuation K (c₁ + γ₁ - c₂) ≤ valuation K γ₂ :=
    (valuation K).vle_iff_le.mp (hsub hγ₁_mem)
  have hγ₁ : valuation K γ₁ ≤ valuation K γ₂ := by
    rw [show γ₁ = (c₁ + γ₁ - c₂) - (c₁ - c₂) by ring]
    exact Valuation.map_sub_le (valuation K) hγ₁' hc₁
  exact ⟨hc₁, hγ₁⟩

private lemma closedBall_mul_subset_of_closedBall_subset
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {b₀ : L} {c₁ c₂ γ₁ γ₂ : K}
    (hsub : closedBall c₁ γ₁ ⊆ closedBall c₂ γ₂) :
    closedBall (algebraMap K L c₁ * b₀) (algebraMap K L γ₁ * b₀) ⊆
      closedBall (algebraMap K L c₂ * b₀) (algebraMap K L γ₂ * b₀) := by
  obtain ⟨hc, hγ⟩ := valuation_le_of_closedBall_subset hsub
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
  have hcL : valuation L (algebraMap K L (c₁ - c₂)) ≤ valuation L (algebraMap K L γ₂) := by
    rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
    exact hm.monotone hc
  have hγL : valuation L (algebraMap K L γ₁) ≤ valuation L (algebraMap K L γ₂) := by
    rw [← mapValueGroupWithZero_valuation, ← mapValueGroupWithZero_valuation]
    exact hm.monotone hγ
  have hcb : valuation L (algebraMap K L c₁ * b₀ - algebraMap K L c₂ * b₀) ≤
      valuation L (algebraMap K L γ₂ * b₀) := by
    rw [← sub_mul, ← map_sub, map_mul, map_mul]
    exact mul_le_mul_left hcL (valuation L b₀)
  have hγb : valuation L (algebraMap K L γ₁ * b₀) ≤
      valuation L (algebraMap K L γ₂ * b₀) := by
    rw [map_mul, map_mul]
    exact mul_le_mul_left hγL (valuation L b₀)
  intro y hy
  have hy' : valuation L (y - algebraMap K L c₁ * b₀) ≤
      valuation L (algebraMap K L γ₁ * b₀) :=
    (valuation L).vle_iff_le.mp hy
  change (y - algebraMap K L c₂ * b₀) ≤ᵥ (algebraMap K L γ₂ * b₀)
  rw [(valuation L).vle_iff_le,
    show y - algebraMap K L c₂ * b₀ =
      (y - algebraMap K L c₁ * b₀) + (algebraMap K L c₁ * b₀ - algebraMap K L c₂ * b₀) by ring]
  exact (Valuation.map_add_le_max' (valuation L) _ _).trans (max_le (hy'.trans hγb) hcb)

/-- If `L/K` has a valuation basis and `(L, v)` is spherically complete, then `(K, v)` is
spherically complete. (Kuhlmann, Corollary 6.10) -/
theorem isSphericallyComplete_of_isValuationBasis_of_isSphericallyComplete
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {n : ℕ} {b : Fin n → L} (hb : IsValuationBasis (K := K) b)
    (hL : IsSphericallyComplete (K := L)) :
    IsSphericallyComplete (K := K) := by
  classical
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have h1mem : (1 : L) ∈ Submodule.span K (Set.range b) := hb.2.1 ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := exists_coords_of_mem_span (K := K) h1mem
    simp at hc
  let i₀ : Fin n := ⟨0, hn⟩
  intro c γ _hne hnest
  let ℱ : Set (Set L) :=
    {B | ∃ j : K, B = closedBall (algebraMap K L (c j) * b i₀) (algebraMap K L (γ j) * b i₀)}
  have hball : ∀ B ∈ ℱ, ∃ c' γ' : L, B = closedBall c' γ' := by
    rintro B ⟨j, rfl⟩
    exact ⟨_, _, rfl⟩
  have hneF : ℱ.Nonempty := ⟨_, 0, rfl⟩
  have hnestF : ∀ B ∈ ℱ, ∀ C ∈ ℱ, B ⊆ C ∨ C ⊆ B := by
    rintro B ⟨j, rfl⟩ C ⟨l, rfl⟩
    rcases hnest j l with h | h
    · exact Or.inl (closedBall_mul_subset_of_closedBall_subset h)
    · exact Or.inr (closedBall_mul_subset_of_closedBall_subset h)
  obtain ⟨x, hx⟩ := nonempty_sInter_of_nested_closedBalls hL ℱ hball hneF hnestF
  have hxmem : x ∈ Submodule.span K (Set.range b) := hb.2.1 ▸ Submodule.mem_top
  let a : K := spanCoord b x hxmem i₀
  refine ⟨a, Set.mem_iInter.mpr fun j ↦ ?_⟩
  have hxj : x ∈ closedBall (algebraMap K L (c j) * b i₀) (algebraMap K L (γ j) * b i₀) :=
    Set.mem_sInter.mp hx _ ⟨j, rfl⟩
  have hxj' : valuation L (x - algebraMap K L (c j) * b i₀) ≤
      valuation L (algebraMap K L (γ j) * b i₀) :=
    (valuation L).vle_iff_le.mp hxj
  let d : Fin n → K := fun i ↦ spanCoord b x hxmem i - if i = i₀ then c j else 0
  have hdiff : x - algebraMap K L (c j) * b i₀ = ∑ i, algebraMap K L (d i) * b i := by
    have hspec := spanCoord_spec b x hxmem
    have hsingle : algebraMap K L (c j) * b i₀ =
        ∑ i : Fin n, algebraMap K L (if i = i₀ then c j else 0) * b i := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro i _ hi
        simp [hi]
      · intro h
        exact (h (Finset.mem_univ i₀)).elim
    nth_rw 1 [hspec]
    rw [hsingle, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [d, map_sub, sub_mul]
  have hval : valuation L (algebraMap K L (a - c j)) * valuation L (b i₀) ≤
      valuation L (algebraMap K L (γ j)) * valuation L (b i₀) := by
    have hsup := hb.2.2 d
    rw [← hdiff] at hsup
    have hle_sup : valuation L (algebraMap K L (d i₀) * b i₀) ≤
        valuation L (x - algebraMap K L (c j) * b i₀) := by
      rw [hsup]
      exact Finset.le_sup (f := fun i ↦ valuation L (algebraMap K L (d i) * b i))
        (Finset.mem_univ i₀)
    have hdi₀ : d i₀ = a - c j := by simp [d, a]
    rw [hdi₀] at hle_sup
    have htot := hle_sup.trans hxj'
    rwa [map_mul, map_mul] at htot
  have hbi₀_ne : valuation L (b i₀) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb.1 i₀)
  have hleL : valuation L (algebraMap K L (a - c j)) ≤ valuation L (algebraMap K L (γ j)) := by
    have hmul := mul_le_mul_left hval (valuation L (b i₀))⁻¹
    rwa [mul_assoc, mul_inv_cancel₀ hbi₀_ne, mul_one,
      mul_assoc, mul_inv_cancel₀ hbi₀_ne, mul_one] at hmul
  change (a - c j) ≤ᵥ γ j
  rw [(valuation K).vle_iff_le]
  have hm := mapValueGroupWithZero_strictMono (A := K) (B := L)
  rw [← hm.le_iff_le, mapValueGroupWithZero_valuation, mapValueGroupWithZero_valuation]
  exact hleL

/-- **Kuhlmann, Corollary 6.10** (valuation-basis form): if `L/K` admits a valuation basis and
`(L, v)` is maximal, then `(K, v)` is maximal. -/
theorem isMaximalField_of_isValuationBasis_of_isMaximalField
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {n : ℕ} {b : Fin n → L} (hb : IsValuationBasis (K := K) b)
    (hL : IsMaximalField L) : IsMaximalField K :=
  (isSphericallyComplete_of_isValuationBasis_of_isSphericallyComplete hb
    hL.isSphericallyComplete).isMaximalField

/-- **Kuhlmann, Corollary 6.10** (`e * f = [L : K]` / vs-defectless finite form): if
`e(L/K) * f(L/K) = [L : K]` and `(L, v)` is a maximal field, then `(K, v)` is a maximal
field. -/
theorem corollary6_10_of_mul_eq_finrank
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L]
    (h : ramificationIdx K L * inertiaDeg K L = Module.finrank K L)
    (hL : IsMaximalField L) : IsMaximalField K := by
  obtain ⟨b, hb⟩ := exists_isValuationBasis_of_mul_eq_finrank h
  exact isMaximalField_of_isValuationBasis_of_isMaximalField hb hL

/-- **Kuhlmann, Corollary 6.10** (defectless form, finite extensions with unique valuation
extension): if `(L|K, v)` is a finite defectless extension with a unique extension of the
valuation from `K` to `L`, and `(L, v)` is a maximal field, then `(K, v)` is a maximal
field.

Note: `[Subsingleton (extensions K L)]` is mathematically necessary. For example,
`L = ℂ((t^ℚ))` is maximal and algebraically closed of characteristic `0`; taking a real
closed subfield `K ⊂ L` with `[L : K] = 2` containing `a = i + t` gives `a^2 + 1 ∈ 𝔪_K`,
so `v|_K` has two extensions to `L`, `IsDefectlessIn K L` holds (`1 + 1 = 2`), and
`(L, v)` is maximal, yet `(K, v)` is not henselian and hence not maximal. -/
theorem corollary6_10_of_isDefectlessIn
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L]
    [Subsingleton (extensions K L)]
    (h : IsDefectlessIn K L) (hL : IsMaximalField L) : IsMaximalField K := by
  obtain ⟨b, hb⟩ :=
    exists_isValuationBasis_of_isDefectlessIn_of_valuativeExtension h
  exact isMaximalField_of_isValuationBasis_of_isMaximalField hb hL

end ValuativeRel
