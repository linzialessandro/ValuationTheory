/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1
public import ValuationTheory.Tame.PthRootIterate
public import ValuationTheory.Tame.PthRootValuation

/-!
# Converse direction of Lemma 14.1

If every finite subextension of `K^{1/p} / K` is defectless, then every finite
purely inseparable extension of height at most one is defectless. The height-one
case is the hypothesis itself; degree one is defectless for any finite extension
with a unique valuation.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- A finite intermediate field of degree one is defectless. (Kuhlmann, Lemma 14.1) -/
theorem isDefectlessIn_of_intermediateField_finrank_eq_one
    (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] (hdeg : Module.finrank K L = 1) :
    IsDefectlessIn K L := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel L
  have := valuativeExtension_intermediate L
  have hL : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp hdeg
  have : IsPurelyInseparable K L := by
    rw [hL]
    infer_instance
  have hef : ramificationIdx K L * inertiaDeg K L ≤ 1 := by
    simpa [hdeg] using
      ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L)
  have he : 1 ≤ ramificationIdx K L := one_le_ramificationIdx (K := K) (L := L)
  have hf : 1 ≤ inertiaDeg K L := inertiaDeg_pos (K := K) (L := L)
  have hef1 : ramificationIdx K L * inertiaDeg K L = 1 :=
    le_antisymm hef (Nat.mul_le_mul he hf)
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank
    (K := K) (L := L), hef1, hdeg]

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [ValuativeRel K] in
/-- The zeroth iterate is the base field. (Kuhlmann, Lemma 14.1) -/
theorem pthRootIterate_zero :
    pthRootIterate (K := K) (p := p) 0 = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [mem_pthRootIterate, pow_zero, pow_one] at hx
    exact hx
  · intro hx
    rw [mem_pthRootIterate, pow_zero, pow_one]
    exact hx

/-- Height at most one: the `p`-th root hypothesis already covers these fields.
(Kuhlmann, Lemma 14.1) -/
theorem IsDefectlessInPthRootField.isDefectlessIn_of_le_pthRootIterate_one
    (h : IsDefectlessInPthRootField (K := K) (p := p))
    (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L]
    (hL : L ≤ pthRootIterate (K := K) (p := p) 1) :
    IsDefectlessIn K L :=
  h L (pthRootIterate_one (K := K) (p := p) ▸ hL)

omit [ValuativeRel K] in
/-- The `p`-th power of an element of `K^{1/p^{n+1}}` lies in `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem pow_mem_pthRootIterate_of_mem_succ {n : ℕ}
    {x : AlgebraicClosure K}
    (hx : x ∈ pthRootIterate (K := K) (p := p) (n + 1)) :
    x ^ p ∈ pthRootIterate (K := K) (p := p) n := by
  rw [mem_pthRootIterate] at hx ⊢
  have : (x ^ p) ^ p ^ n = x ^ p ^ (n + 1) := by
    rw [← pow_mul, pow_succ']
  rwa [this]

omit [ValuativeRel K] in
/-- An element of a field inside `K^{1/p^{n+1}}` has `p`-th power in the
intersection with `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem pow_mem_inf_pthRootIterate
    (L : IntermediateField K (AlgebraicClosure K)) {n : ℕ}
    (hL : L ≤ pthRootIterate (K := K) (p := p) (n + 1))
    {x : AlgebraicClosure K} (hx : x ∈ L) :
    x ^ p ∈ L ⊓ pthRootIterate (K := K) (p := p) n := by
  refine ⟨pow_mem hx p, pow_mem_pthRootIterate_of_mem_succ (hL hx)⟩

end ValuativeRel
