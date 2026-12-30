/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PthPowers
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Frobenius transport between `K^{1/p}` and `K`

The map `x ↦ x^p` is a field isomorphism `K^{1/p} ≃+* K` sending `K` onto `K^p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The unique `p`-th root in `K` of an element of `K^{1/p}`. (Kuhlmann, Lemma 14.1) -/
noncomputable def pthRootToBase (x : pthRootField K) : K :=
  Classical.choose (IntermediateField.mem_bot.mp (mem_pthRootField.mp x.2))

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem algebraMap_pthRootToBase (x : pthRootField K) :
    algebraMap K (AlgebraicClosure K) (pthRootToBase x) = (x : AlgebraicClosure K) ^ p :=
  Classical.choose_spec (IntermediateField.mem_bot.mp (mem_pthRootField.mp x.2))

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem pthRootToBase_injective : Function.Injective (pthRootToBase (K := K) (p := p)) := by
  intro x y h
  apply Subtype.ext
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  apply frobenius_inj (AlgebraicClosure K) p
  change (x : AlgebraicClosure K) ^ p = (y : AlgebraicClosure K) ^ p
  rw [← algebraMap_pthRootToBase, ← algebraMap_pthRootToBase, h]

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem pthRootToBase_surjective : Function.Surjective (pthRootToBase (K := K) (p := p)) := by
  intro y
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) y) (Nat.Prime.pos (Fact.out : p.Prime))
  have hzmem : z ∈ pthRootField K := by
    rw [mem_pthRootField, hz]
    exact IntermediateField.algebraMap_mem _ _
  refine ⟨⟨z, hzmem⟩, ?_⟩
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [algebraMap_pthRootToBase, hz]

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem pthRootToBase_mul (x y : pthRootField K) :
    pthRootToBase (x * y) = pthRootToBase x * pthRootToBase y := by
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [algebraMap_pthRootToBase, map_mul, algebraMap_pthRootToBase,
    algebraMap_pthRootToBase]
  simp [mul_pow]

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem pthRootToBase_add (x y : pthRootField K) :
    pthRootToBase (x + y) = pthRootToBase x + pthRootToBase y := by
  have : CharP (AlgebraicClosure K) p :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective p
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [algebraMap_pthRootToBase, map_add, algebraMap_pthRootToBase,
    algebraMap_pthRootToBase]
  change ((x : AlgebraicClosure K) + (y : AlgebraicClosure K)) ^ p =
    (x : AlgebraicClosure K) ^ p + (y : AlgebraicClosure K) ^ p
  rw [add_pow_char]

/-- Frobenius identifies `K^{1/p}` with `K`. (Kuhlmann, Lemma 14.1) -/
noncomputable def pthRootFieldEquiv : pthRootField K ≃+* K where
  toFun := pthRootToBase
  invFun y :=
    let z := Classical.choose (IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) y) (Nat.Prime.pos (Fact.out : p.Prime)))
    ⟨z, by
      rw [mem_pthRootField, Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
        (algebraMap K (AlgebraicClosure K) y) (Nat.Prime.pos (Fact.out : p.Prime)))]
      exact IntermediateField.algebraMap_mem _ _⟩
  left_inv x := pthRootToBase_injective <| by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [algebraMap_pthRootToBase]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) (pthRootToBase x))
      (Nat.Prime.pos (Fact.out : p.Prime)))
  right_inv y := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [algebraMap_pthRootToBase]
    exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq
      (algebraMap K (AlgebraicClosure K) y) (Nat.Prime.pos (Fact.out : p.Prime)))
  map_mul' := pthRootToBase_mul
  map_add' := pthRootToBase_add

end ValuativeRel
