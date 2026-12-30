/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Converse
public import ValuationTheory.Tame.FrobeniusValuation
public import Mathlib.FieldTheory.Perfect

/-!
# Frobenius on the algebraic closure

In characteristic `p`, Frobenius is a valuation-preserving automorphism of
`AlgebraicClosure K`. It sends `K^{1/p^{n+1}}` onto `K^{1/p^n}`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
/-- The algebraic closure has characteristic `p`. (Kuhlmann, Lemma 14.1) -/
theorem charP_algebraicClosure : CharP (AlgebraicClosure K) p :=
  charP_of_injective_algebraMap
    (algebraMap K (AlgebraicClosure K)).injective p

/-- Frobenius is an automorphism of `AlgebraicClosure K`. (Kuhlmann, Lemma 14.1) -/
noncomputable def algebraicClosureFrobeniusEquiv :
    AlgebraicClosure K ≃+* AlgebraicClosure K :=
  have : CharP (AlgebraicClosure K) p := charP_algebraicClosure (K := K) (p := p)
  have : ExpChar (AlgebraicClosure K) p := inferInstance
  frobeniusEquiv (AlgebraicClosure K) p

/-- Helper for Kuhlmann Lemma 14.1. -/
@[simp]
theorem algebraicClosureFrobeniusEquiv_apply (x : AlgebraicClosure K) :
    algebraicClosureFrobeniusEquiv (K := K) (p := p) x = x ^ p :=
  rfl

/-- Frobenius sends `K^{1/p^{n+1}}` into `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem frobenius_mem_pthRootIterate {n : ℕ} {x : AlgebraicClosure K}
    (hx : x ∈ pthRootIterate (K := K) (p := p) (n + 1)) :
    algebraicClosureFrobeniusEquiv (K := K) (p := p) x ∈
      pthRootIterate (K := K) (p := p) n := by
  rw [algebraicClosureFrobeniusEquiv_apply]
  exact pow_mem_pthRootIterate_of_mem_succ hx

/-- Frobenius is surjective from `K^{1/p^{n+1}}` onto `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem exists_frobenius_eq_of_mem_pthRootIterate {n : ℕ}
    {y : AlgebraicClosure K}
    (hy : y ∈ pthRootIterate (K := K) (p := p) n) :
    ∃ x ∈ pthRootIterate (K := K) (p := p) (n + 1),
      algebraicClosureFrobeniusEquiv (K := K) (p := p) x = y := by
  have : CharP (AlgebraicClosure K) p := charP_algebraicClosure (K := K) (p := p)
  have : ExpChar (AlgebraicClosure K) p := inferInstance
  obtain ⟨x, hx⟩ :=
    (surjective_frobenius (AlgebraicClosure K) p) y
  refine ⟨x, ?_, hx⟩
  rw [mem_pthRootIterate] at hy ⊢
  have : x ^ p ^ (n + 1) = y ^ p ^ n := by
    rw [pow_succ', pow_mul, ← hx]
    rfl
  rwa [this]

variable [ValuativeRel K]

/-- Frobenius preserves the valuative order on `AlgebraicClosure K`. (Kuhlmann, Lemma 14.1) -/
theorem algebraicClosureFrobeniusEquiv_vle (x y : AlgebraicClosure K) :
    letI := algebraicClosureValuativeRel K
    algebraicClosureFrobeniusEquiv (K := K) (p := p) x ≤ᵥ
        algebraicClosureFrobeniusEquiv (K := K) (p := p) y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  have hv := (valuation (AlgebraicClosure K)).vle_iff_le
    (x := algebraicClosureFrobeniusEquiv (K := K) (p := p) x)
    (y := algebraicClosureFrobeniusEquiv (K := K) (p := p) y)
  have hv' := (valuation (AlgebraicClosure K)).vle_iff_le (x := x) (y := y)
  rw [hv, hv']
  simp only [algebraicClosureFrobeniusEquiv_apply, map_pow]
  exact pow_le_pow_iff_of_charP (p := p)

/-- The image of an intermediate field under Frobenius, as a subfield. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageSubfield
    (F : IntermediateField K (AlgebraicClosure K)) :
    Subfield (AlgebraicClosure K) :=
  F.toSubfield.map
    (algebraicClosureFrobeniusEquiv (K := K) (p := p)).toRingHom

omit [ValuativeRel K] in

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem mem_frobeniusImageSubfield
    {F : IntermediateField K (AlgebraicClosure K)}
    {y : AlgebraicClosure K} :
    y ∈ frobeniusImageSubfield (p := p) F ↔
      ∃ x ∈ F, x ^ p = y := by
  simp [frobeniusImageSubfield, Subfield.mem_map]

omit [ValuativeRel K] in
/-- Frobenius sends `K^{1/p^{n+1}}` onto `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageSubfield_pthRootIterate (n : ℕ) :
    frobeniusImageSubfield (p := p)
        (pthRootIterate (K := K) (p := p) (n + 1)) =
      (pthRootIterate (K := K) (p := p) n).toSubfield := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, hx, rfl⟩ := (mem_frobeniusImageSubfield (p := p)).mp hy
    exact frobenius_mem_pthRootIterate hx
  · intro hy
    obtain ⟨x, hx, hxy⟩ := exists_frobenius_eq_of_mem_pthRootIterate hy
    exact (mem_frobeniusImageSubfield (p := p)).mpr ⟨x, hx, hxy⟩

omit [ValuativeRel K] in

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobeniusImageSubfield_mono
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    frobeniusImageSubfield (p := p) F ≤
      frobeniusImageSubfield (p := p) L := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_frobeniusImageSubfield (p := p)).mp hy
  exact (mem_frobeniusImageSubfield (p := p)).mpr ⟨x, hFL hx, rfl⟩

/-- If `F ≤ L`, the Frobenius image of `L` is an intermediate field over the
Frobenius image of `F`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    IntermediateField (frobeniusImageSubfield (p := p) F)
      (AlgebraicClosure K) :=
  Subfield.extendScalars (frobeniusImageSubfield_mono (p := p) hFL)

end ValuativeRel
