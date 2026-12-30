/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PthPowers

/-!
# Iterated `p`-th root fields

`K^{1/p^n}` is the intermediate field of `AlgebraicClosure K / K` consisting of
elements whose `p^n`-th power lies in `K`. Every finite purely inseparable
extension embeds into some iterate.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The field `K^{1/p^n}` inside `AlgebraicClosure K`. (Kuhlmann, Lemma 14.1) -/
noncomputable def pthRootIterate (n : ℕ) :
    IntermediateField K (AlgebraicClosure K) where
  carrier := { x | x ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) }
  mul_mem' := by
    intro x y hx hy
    change (x * y) ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [mul_pow]
    exact mul_mem hx hy
  one_mem' := by
    change (1 : AlgebraicClosure K) ^ p ^ n ∈
      (⊥ : IntermediateField K (AlgebraicClosure K))
    simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    have : CharP (AlgebraicClosure K) p :=
      charP_of_injective_algebraMap
        (algebraMap K (AlgebraicClosure K)).injective p
    rw [add_pow_char_pow]
    exact add_mem hx hy
  zero_mem' := by
    change (0 : AlgebraicClosure K) ^ p ^ n ∈
      (⊥ : IntermediateField K (AlgebraicClosure K))
    simp [zero_pow (pow_ne_zero n (Nat.Prime.ne_zero (Fact.out : p.Prime)))]
  algebraMap_mem' := by
    intro r
    change (algebraMap K (AlgebraicClosure K) r) ^ p ^ n ∈
      (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  inv_mem' := by
    intro x hx
    change x⁻¹ ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K))
    rw [inv_pow]
    exact inv_mem hx

/-- Membership in `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem mem_pthRootIterate {n : ℕ} {x : AlgebraicClosure K} :
    x ∈ pthRootIterate (K := K) (p := p) n ↔
      x ^ p ^ n ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) :=
  Iff.rfl

/-- The first iterate is `K^{1/p}`. (Kuhlmann, Lemma 14.1) -/
theorem pthRootIterate_one :
    pthRootIterate (K := K) (p := p) 1 = pthRootField K := by
  ext x
  simp [mem_pthRootIterate, mem_pthRootField, pow_one]

/-- Iterates increase with the exponent. (Kuhlmann, Lemma 14.1) -/
theorem pthRootIterate_le_succ (n : ℕ) :
    pthRootIterate (K := K) (p := p) n ≤
      pthRootIterate (K := K) (p := p) (n + 1) := by
  intro x hx
  rw [mem_pthRootIterate] at hx ⊢
  have : x ^ p ^ (n + 1) = (x ^ p ^ n) ^ p := by
    rw [pow_succ, pow_mul]
  rw [this]
  exact pow_mem hx p

/-- A finite purely inseparable intermediate field lies in some `K^{1/p^n}`.
(Kuhlmann, Lemma 14.1) -/
theorem exists_le_pthRootIterate_of_purelyInseparable
    (L : IntermediateField K (AlgebraicClosure K))
    [FiniteDimensional K L] [IsPurelyInseparable K L] :
    ∃ n : ℕ, L ≤ pthRootIterate (K := K) (p := p) n := by
  obtain ⟨n, hn⟩ :=
    exists_pow_mem_of_finiteDimensional_purelyInseparable
      (K := K) (L := L) (p := p)
  refine ⟨n, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := hn ⟨x, hx⟩
  rw [mem_pthRootIterate]
  refine IntermediateField.mem_bot.mpr ⟨c, ?_⟩
  have := congrArg (algebraMap L (AlgebraicClosure K)) hc
  simpa using this

end ValuativeRel
