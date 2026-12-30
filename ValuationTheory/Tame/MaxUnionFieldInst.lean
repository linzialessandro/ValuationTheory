/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionInv

/-!
# Field structure on a chain union of ambient immediate extensions

The union of a nonempty chain is a field: the ring axioms were checked
memberwise, and inversion is the memberwise inverse.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Lemma 8.20.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]
variable {c : Set (MaxImm (K := K))}

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainZero_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    (chainZero (c := c) hne).1 ∈ A.carrier := by
  rw [chainZero_eq_of_mem hc hne hA]
  exact (0 : A.carrier).2

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainOne_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    (chainOne (c := c) hne).1 ∈ A.carrier := by
  rw [chainOne_eq_of_mem hc hne hA]
  exact (1 : A.carrier).2

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainInv_zero (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    chainInv (chainZero (c := c) hne) = chainZero hne := by
  apply Subtype.ext
  have hN : c.Nonempty := hne
  obtain ⟨A, hA⟩ := hN
  have hN' : c.Nonempty := ⟨A, hA⟩
  have h0 := chainZero_mem hc hN' hA
  have hz : (⟨(chainZero hne).1, h0⟩ : A.carrier) = 0 :=
    Subtype.ext (chainZero_eq_of_mem hc hne hA)
  have hinv := chainInv_eq_of_mem hc hA (chainZero hne) h0
  rw [hinv, hz, inv_zero, chainZero_eq_of_mem hc hne hA]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_ne_zero_of_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c)
    (x : chainCarrier (K := K) c) (hx : x.1 ∈ A.carrier)
    (hx0 : x ≠ chainZero hne) :
    (⟨x.1, hx⟩ : A.carrier) ≠ 0 := by
  intro h
  apply hx0
  apply Subtype.ext
  have : x.1 = ((0 : A.carrier) : MaxAmbient K) :=
    congrArg Subtype.val h
  rw [this, ← chainZero_eq_of_mem hc hne hA]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_inv (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) (hx0 : x ≠ chainZero hne) :
    chainMul hc x (chainInv x) = chainOne hne := by
  apply Subtype.ext
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp x.2
  have hinv : (chainInv x).1 ∈ A.carrier := by
    rw [chainInv_eq_of_mem hc hA x hxA]
    exact ((⟨x.1, hxA⟩ : A.carrier)⁻¹).2
  rw [chainMul_eq_of_mem hc hA x (chainInv x) hxA hinv,
    chainOne_eq_of_mem hc hne hA]
  have hxne := chain_ne_zero_of_mem hc hne hA x hxA hx0
  have : (⟨(chainInv x).1, hinv⟩ : A.carrier) =
      (⟨x.1, hxA⟩ : A.carrier)⁻¹ :=
    Subtype.ext (chainInv_eq_of_mem hc hA x hxA)
  rw [this, mul_inv_cancel₀ hxne]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainZero_add (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainAdd hc (chainZero hne) x = x := by
  rw [chainAdd_comm hc, chainAdd_zero hc hne]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainNeg_add (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainAdd hc (chainNeg x) x = chainZero hne := by
  rw [chainAdd_comm hc, chainAdd_neg hc hne]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainOne_mul (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainMul hc (chainOne hne) x = x := by
  rw [chainMul_comm hc, chainMul_one hc hne]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAdd_mul (hc : IsChain (· ≤ ·) c)
    (x y z : chainCarrier (K := K) c) :
    chainMul hc (chainAdd hc x y) z =
      chainAdd hc (chainMul hc x z) (chainMul hc y z) := by
  rw [chainMul_comm hc, chainMul_add hc, chainMul_comm hc z x,
    chainMul_comm hc z y]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainZero_mul (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainMul hc (chainZero hne) x = chainZero hne := by
  apply Subtype.ext
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp x.2
  have h0 := chainZero_mem hc hne hA
  have hmul := chainMul_eq_of_mem hc hA (chainZero hne) x h0 hxA
  have hz : (⟨(chainZero hne).1, h0⟩ : A.carrier) = 0 :=
    Subtype.ext (chainZero_eq_of_mem hc hne hA)
  have hprod :
      ((⟨(chainZero hne).1, h0⟩ * ⟨x.1, hxA⟩ : A.carrier) :
        MaxAmbient K) =
        ((0 : A.carrier) : MaxAmbient K) := by
    rw [hz, zero_mul]
  exact hmul.trans (hprod.trans (chainZero_eq_of_mem hc hne hA).symm)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_zero (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainMul hc x (chainZero hne) = chainZero hne := by
  rw [chainMul_comm hc, chainZero_mul hc hne]

/-- Field structure on a nonempty chain union. (Kuhlmann, Lemma 8.20) -/
@[reducible]
noncomputable def chainField (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : Field (chainCarrier (K := K) c) := by
  letI : Add (chainCarrier (K := K) c) := ⟨chainAdd hc⟩
  letI : Mul (chainCarrier (K := K) c) := ⟨chainMul hc⟩
  letI : Zero (chainCarrier (K := K) c) := ⟨chainZero hne⟩
  letI : One (chainCarrier (K := K) c) := ⟨chainOne hne⟩
  letI : Neg (chainCarrier (K := K) c) := ⟨chainNeg⟩
  letI : Inv (chainCarrier (K := K) c) := ⟨chainInv⟩
  refine
    { add := chainAdd hc
      add_assoc := chainAdd_assoc hc
      zero := chainZero hne
      zero_add := chainZero_add hc hne
      add_zero := chainAdd_zero hc hne
      add_comm := chainAdd_comm hc
      neg := chainNeg
      neg_add_cancel := chainNeg_add hc hne
      mul := chainMul hc
      mul_assoc := chainMul_assoc hc
      one := chainOne hne
      one_mul := chainOne_mul hc hne
      mul_one := chainMul_one hc hne
      left_distrib := chainMul_add hc
      right_distrib := chainAdd_mul hc
      mul_comm := chainMul_comm hc
      zero_mul := chainZero_mul hc hne
      mul_zero := chainMul_zero hc hne
      nsmul := nsmulRec
      zsmul := zsmulRec
      exists_pair_ne := ⟨chainZero hne, chainOne hne,
        chainZero_ne_one hc hne⟩
      inv := chainInv
      mul_inv_cancel := chainMul_inv hc hne
      inv_zero := chainInv_zero hc hne
      nnqsmul := _
      qsmul := _ }

end ValuativeRel
