/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Extremality of valued fields (Kuhlmann, §14.1)

Let `(K, v)` be a valued field with valuation ring `𝒪[K]`. For a polynomial
`f ∈ K[X₁, …, Xₙ]`, Kuhlmann says that `(K, v)` is **`K`-extremal** with respect to `f` when
the set of values `{ v(f(a)) | a ∈ Kⁿ }` has a maximum, and **`𝒪`-extremal** with respect to
`f` when `{ v(f(a)) | a ∈ 𝒪[K]ⁿ }` has a maximum.

In Mathlib's multiplicative convention, additive `v(x) ≤ v(y)` is `valuation K y ≤ valuation K x`,
and a maximum of additive values is a least multiplicative value. Thus `K`-extremality is
`∃ a, ∀ b, valuation K (eval a f) ≤ valuation K (eval b f)`, and likewise over `𝒪[K]`.

A valued field is **extremal** when it is `𝒪`-extremal with respect to every polynomial in
finitely many variables with coefficients in `K`.

## Main definitions

* `ValuativeRel.IsKExtremal` : `K`-extremality with respect to a polynomial (Kuhlmann, §14.1).
* `ValuativeRel.IsOExtremal` : `𝒪`-extremality with respect to a polynomial (Kuhlmann, §14.1).
* `ValuativeRel.IsExtremal` : extremality of a valued field (Kuhlmann, §14.1).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.1 (“Extremality”).
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- `(K, v)` is **`K`-extremal** with respect to `f ∈ K[X₁, …, Xₙ]` when the set of
multiplicative values `{ valuation K (f(a)) | a : Fin n → K }` has a least element
(Kuhlmann, §14.1, (14.1); additive maximum). -/
def IsKExtremal {n : ℕ} (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ a : Fin n → K, ∀ b : Fin n → K,
    valuation K (MvPolynomial.eval a f) ≤ valuation K (MvPolynomial.eval b f)

/-- `(K, v)` is **`𝒪`-extremal** with respect to `f ∈ K[X₁, …, Xₙ]` when the set of
multiplicative values `{ valuation K (f(a)) | a : Fin n → 𝒪[K] }` has a least element
(Kuhlmann, §14.1, (14.2); additive maximum). -/
def IsOExtremal {n : ℕ} (f : MvPolynomial (Fin n) K) : Prop :=
  ∃ a : Fin n → 𝒪[K], ∀ b : Fin n → 𝒪[K],
    valuation K (MvPolynomial.eval (fun i ↦ (a i : K)) f) ≤
      valuation K (MvPolynomial.eval (fun i ↦ (b i : K)) f)

/-- A valued field `(K, v)` is **extremal** when it is `𝒪`-extremal with respect to every
polynomial in finitely many variables with coefficients in `K` (Kuhlmann, §14.1). -/
def IsExtremal (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ∀ (n : ℕ) (f : MvPolynomial (Fin n) K), IsOExtremal (K := K) f

/-- `K`-extremality is equivalent to the existence of a least multiplicative value of `f` on
`Kⁿ` (Kuhlmann, §14.1). -/
theorem isKExtremal_iff {n : ℕ} {f : MvPolynomial (Fin n) K} :
    IsKExtremal (K := K) f ↔
      ∃ a : Fin n → K, ∀ b : Fin n → K,
        valuation K (MvPolynomial.eval a f) ≤ valuation K (MvPolynomial.eval b f) :=
  Iff.rfl

/-- `𝒪`-extremality is equivalent to the existence of a least multiplicative value of `f` on
`𝒪[K]ⁿ` (Kuhlmann, §14.1). -/
theorem isOExtremal_iff {n : ℕ} {f : MvPolynomial (Fin n) K} :
    IsOExtremal (K := K) f ↔
      ∃ a : Fin n → 𝒪[K], ∀ b : Fin n → 𝒪[K],
        valuation K (MvPolynomial.eval (fun i ↦ (a i : K)) f) ≤
          valuation K (MvPolynomial.eval (fun i ↦ (b i : K)) f) :=
  Iff.rfl

/-- Extremality is `𝒪`-extremality with respect to every polynomial (Kuhlmann, §14.1). -/
theorem isExtremal_iff :
    IsExtremal K ↔ ∀ (n : ℕ) (f : MvPolynomial (Fin n) K), IsOExtremal (K := K) f :=
  Iff.rfl

/-- An extremal valued field is `𝒪`-extremal with respect to every polynomial
(Kuhlmann, §14.1). -/
theorem IsExtremal.isOExtremal (h : IsExtremal K) {n : ℕ} (f : MvPolynomial (Fin n) K) :
    IsOExtremal (K := K) f :=
  h n f

end ValuativeRel
