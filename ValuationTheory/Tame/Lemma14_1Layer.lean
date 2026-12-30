/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FrobeniusLayerDefectless
public import ValuationTheory.Tame.PthRootIterate

/-!
# Frobenius layers of `p`-th root fields

Each iterate `K^{1/p^n}` is purely inseparable over `K`. Frobenius identifies
the image of `K^{1/p^{n+1}}` with `K^{1/p^n}`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Every iterate `K^{1/p^n}` is purely inseparable over `K`. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_pthRootIterate (n : ℕ) :
    IsPurelyInseparable K (pthRootIterate (K := K) (p := p) n) := by
  have : CharP (AlgebraicClosure K) p :=
    charP_algebraicClosure (K := K) (p := p)
  have : ExpChar (pthRootIterate (K := K) (p := p) n) p :=
    expChar_of_injective_algebraMap
      (algebraMap K (pthRootIterate (K := K) (p := p) n)).injective p
  rw [isPurelyInseparable_iff_pow_mem K p]
  intro x
  refine ⟨n, ?_⟩
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp
    (mem_pthRootIterate.mp x.2)
  refine ⟨y, ?_⟩
  apply Subtype.ext
  simpa using hy

/-- An intermediate field between two iterates is purely inseparable over the
lower iterate. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_extendScalars_pthRootIterate
    {n : ℕ}
    {L : IntermediateField K (AlgebraicClosure K)}
    (hL : pthRootIterate (K := K) (p := p) n ≤ L)
    (hLn : L ≤ pthRootIterate (K := K) (p := p) (n + 1)) :
    IsPurelyInseparable (pthRootIterate (K := K) (p := p) n)
      (IntermediateField.extendScalars hL) := by
  let F := pthRootIterate (K := K) (p := p) n
  let L₀ := IntermediateField.extendScalars hL
  have : CharP (AlgebraicClosure K) p :=
    charP_algebraicClosure (K := K) (p := p)
  have : ExpChar L₀ p :=
    expChar_of_injective_algebraMap (algebraMap F L₀).injective p
  rw [isPurelyInseparable_iff_pow_mem F p]
  intro x
  have hx : (x : AlgebraicClosure K) ∈
      pthRootIterate (K := K) (p := p) (n + 1) :=
    hLn x.2
  have hpow : (x : AlgebraicClosure K) ^ p ∈ F :=
    pow_mem_pthRootIterate_of_mem_succ hx
  refine ⟨1, ⟨(x : AlgebraicClosure K) ^ p, hpow⟩, ?_⟩
  apply Subtype.ext
  simp

/-- Identify the Frobenius image of `K^{1/p^{n+1}}` with `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageIterateEquiv (n : ℕ) :
    frobeniusImageSubfield (p := p)
        (pthRootIterate (K := K) (p := p) (n + 1)) ≃+*
      pthRootIterate (K := K) (p := p) n :=
  RingEquiv.subfieldCongr
    (frobeniusImageSubfield_pthRootIterate (K := K) (p := p) n) |>.trans
    (RingEquiv.subfieldCongr rfl)

/-- The Frobenius image of a field above `K^{1/p^{n+1}}` contains `K^{1/p^n}`.
(Kuhlmann, Lemma 14.1) -/
theorem pthRootIterate_le_frobeniusImageSubfield
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    (pthRootIterate (K := K) (p := p) n).toSubfield ≤
      frobeniusImageSubfield (p := p) L := by
  intro y hy
  have hy' : y ∈ frobeniusImageSubfield (p := p)
      (pthRootIterate (K := K) (p := p) (n + 1)) := by
    rwa [frobeniusImageSubfield_pthRootIterate]
  exact frobeniusImageSubfield_mono hFL hy'

/-- Frobenius sends a field between `K^{1/p^{n+1}}` and `K^{1/p^{n+2}}` to a
field between `K^{1/p^n}` and `K^{1/p^{n+1}}`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusLayerImage
    (n : ℕ) {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    IntermediateField (pthRootIterate (K := K) (p := p) n)
      (AlgebraicClosure K) :=
  Subfield.extendScalars
    (pthRootIterate_le_frobeniusImageSubfield (p := p) hFL)

/-- Kuhlmann, Lemma 14.1. -/
theorem mem_frobeniusLayerImage
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    {y : AlgebraicClosure K} :
    y ∈ frobeniusLayerImage (p := p) n hFL ↔
      ∃ x ∈ L, x ^ p = y := by
  change y ∈ frobeniusImageSubfield (p := p) L ↔ _
  exact mem_frobeniusImageSubfield

/-- Kuhlmann, Lemma 14.1. -/
theorem frobeniusLayerImage_le_pthRootIterate
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    (hLn : L ≤ pthRootIterate (K := K) (p := p) (n + 2))
    {y : AlgebraicClosure K}
    (hy : y ∈ frobeniusLayerImage (p := p) n hFL) :
    y ∈ pthRootIterate (K := K) (p := p) (n + 1) := by
  obtain ⟨x, hx, rfl⟩ := (mem_frobeniusLayerImage hFL).mp hy
  exact frobenius_mem_pthRootIterate (hLn hx)

end ValuativeRel
