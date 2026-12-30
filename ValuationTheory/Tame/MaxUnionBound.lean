/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionAlg

/-!
# Chain unions as ambient immediate extensions

The union of a nonempty chain of ambient immediate extensions is again
an immediate extension of `K`, and is an upper bound for the chain.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Lemma 8.20 and Theorem 8.22.
-/

@[expose] public section

open scoped ValuativeRel
open ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]
variable {c : Set (MaxImm (K := K))}

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_mem_of_mem {A : MaxImm (K := K)} (hA : A ∈ c)
    (x : A.carrier) :
    (x : MaxAmbient K) ∈ chainCarrier c :=
  mem_chainCarrier.mpr ⟨A, hA, x.2⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_sub_eq_of_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c)
    (a : chainCarrier (K := K) c) (ha : a.1 ∈ A.carrier) (k : K) :
    letI := chainField hc hne
    letI := chainAlgebra hc hne
    ((a - algebraMap K (chainCarrier c) k : chainCarrier c) :
        MaxAmbient K) =
      ((⟨a.1, ha⟩ - algebraMap K A.carrier k : A.carrier) :
        MaxAmbient K) := by
  let := chainField hc hne
  let := chainAlgebra hc hne
  have hk := chainAlgebraMap_mem hc hne hA k
  have hneg : (chainNeg (chainAlgebraMap hne k)).1 ∈ A.carrier := by
    rw [chainNeg_eq_of_mem hc hA _ hk]
    exact (-⟨(chainAlgebraMap hne k).1, hk⟩ : A.carrier).2
  change (chainAdd hc a (chainNeg (chainAlgebraMap hne k))).1 = _
  rw [chainAdd_eq_of_mem hc hA a _ ha hneg]
  have hk' : (⟨(chainAlgebraMap hne k).1, hk⟩ : A.carrier) =
      algebraMap K A.carrier k :=
    Subtype.ext (chainAlgebraMap_eq_of_mem hc hne hA k)
  have hneg' :
      (⟨(chainNeg (chainAlgebraMap hne k)).1, hneg⟩ : A.carrier) =
        -algebraMap K A.carrier k := by
    apply Subtype.ext
    rw [chainNeg_eq_of_mem hc hA _ hk, hk']
  rw [hneg', sub_eq_add_neg]

/-- The union of a nonempty chain is an immediate extension of `K`. (Kuhlmann, Lemma 8.20) -/
theorem chain_isImmediate (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    letI := chainField hc hne
    letI := chainAlgebra hc hne
    letI := chainValuativeRel hc hne
    haveI := chain_valuativeExtension hc hne
    IsImmediate K (chainCarrier (K := K) c) := by
  let := chainField hc hne
  let := chainAlgebra hc hne
  let := chainValuativeRel hc hne
  have := chain_valuativeExtension hc hne
  refine (isImmediate_iff_forall_exists_valuation_sub_lt
    (K := K) (L := chainCarrier c)).mpr fun a ha ↦ ?_
  obtain ⟨A, hA, haA⟩ := mem_chainCarrier.mp a.2
  let aA : A.carrier := ⟨a.1, haA⟩
  have haA0 : aA ≠ 0 := by
    intro h0
    apply ha
    apply Subtype.ext
    have : a.1 = ((0 : A.carrier) : MaxAmbient K) :=
      congrArg Subtype.val h0
    rw [this, ← chainZero_eq_of_mem hc hne hA]
    rfl
  obtain ⟨k, hk⟩ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := K) (L := A.carrier)).mp A.isImmediate aA haA0
  refine ⟨k, ?_⟩
  have hsub := chain_sub_eq_of_mem hc hne hA a haA k
  have hdiff_mem :
      ((a - algebraMap K (chainCarrier c) k : chainCarrier c) :
        MaxAmbient K) ∈ A.carrier := by
    rw [hsub]
    exact (⟨a.1, haA⟩ - algebraMap K A.carrier k : A.carrier).2
  have hlt :
      ¬ valuation A.carrier aA ≤
        valuation A.carrier
          (aA - algebraMap K A.carrier k) :=
    not_le.mpr hk
  have hvleA :
      ¬ aA ≤ᵥ (aA - algebraMap K A.carrier k) := by
    intro h
    exact hlt ((valuation A.carrier).vle_iff_le.mp h)
  have hvleU :
      ¬ chainVle hc a (a - algebraMap K (chainCarrier c) k) := by
    intro h
    apply hvleA
    have h' := (chainVle_iff_of_mem hc hA a
      (a - algebraMap K (chainCarrier c) k) haA hdiff_mem).mp h
    have hd :
        (⟨((a - algebraMap K (chainCarrier c) k :
            chainCarrier c) : MaxAmbient K), hdiff_mem⟩ :
          A.carrier) =
          aA - algebraMap K A.carrier k :=
      Subtype.ext hsub
    rwa [hd] at h'
  have hval :
      ¬ valuation (chainCarrier c) a ≤
        valuation (chainCarrier c)
          (a - algebraMap K (chainCarrier c) k) := by
    intro h
    exact hvleU ((valuation (chainCarrier c)).vle_iff_le.mpr h)
  exact not_le.mp hval

/-- The union realized as an ambient immediate extension. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainUnionImm (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) : MaxImm (K := K) :=
  letI := chainField hc hne
  letI := chainAlgebra hc hne
  letI := chainValuativeRel hc hne
  haveI := chain_valuativeExtension hc hne
  { carrier := chainCarrier c
    field := chainField hc hne
    algebra := chainAlgebra hc hne
    valuationRel := chainValuativeRel hc hne
    valuativeExt := chain_valuativeExtension hc hne
    immediate := chain_isImmediate hc hne }

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma subset_chainUnionImm (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    A.carrier ⊆ (chainUnionImm hc hne).carrier :=
  fun _ hx ↦ mem_chainCarrier.mpr ⟨A, hA, hx⟩

/-- Every member of a nonempty chain is below the union. (Kuhlmann, Lemma 8.20) -/
theorem le_chainUnionImm (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    A ≤ chainUnionImm hc hne := by
  let := chainField hc hne
  let := chainAlgebra hc hne
  let := chainValuativeRel hc hne
  refine ⟨subset_chainUnionImm hc hne hA, ?_, ?_, ?_, ?_⟩
  · intro x y
    apply Subtype.ext
    have hx := chain_mem_of_mem hA x
    have hy := chain_mem_of_mem hA y
    exact (chainAdd_eq_of_mem hc hA ⟨x.1, hx⟩ ⟨y.1, hy⟩ x.2 y.2).symm
  · intro x y
    apply Subtype.ext
    have hx := chain_mem_of_mem hA x
    have hy := chain_mem_of_mem hA y
    exact (chainMul_eq_of_mem hc hA ⟨x.1, hx⟩ ⟨y.1, hy⟩ x.2 y.2).symm
  · intro k
    apply Subtype.ext
    exact (chainAlgebraMap_eq_of_mem hc hne hA k).symm
  · intro x y
    have hx := chain_mem_of_mem hA x
    have hy := chain_mem_of_mem hA y
    change chainVle hc ⟨x.1, hx⟩ ⟨y.1, hy⟩ ↔ x ≤ᵥ y
    exact chainVle_iff_of_mem hc hA ⟨x.1, hx⟩ ⟨y.1, hy⟩ x.2 y.2

end ValuativeRel
