/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxOrder

/-!
# Unions of chains of ambient immediate extensions

A nonempty chain of ambient immediate extensions has an upper bound given
by the union of the carriers, with operations computed in any member that
contains the relevant elements.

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

/-- Carrier of the union of a family of ambient extensions. (Kuhlmann, Lemma 8.20) -/
def chainCarrier (c : Set (MaxImm (K := K))) : Set (MaxAmbient K) :=
  ⋃ A ∈ c, A.carrier

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma mem_chainCarrier {c : Set (MaxImm (K := K))} {x : MaxAmbient K} :
    x ∈ chainCarrier c ↔ ∃ A ∈ c, x ∈ A.carrier :=
  by
    simp [chainCarrier, Set.mem_iUnion]

/-- A member of a chain containing two given union elements. (Kuhlmann, Lemma 8.20) -/
lemma exists_mem_chain_of_pair {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    ∃ A ∈ c, x ∈ A.carrier ∧ y ∈ A.carrier := by
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp hx
  obtain ⟨B, hB, hyB⟩ := mem_chainCarrier.mp hy
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, -⟩ := hAB
    exact ⟨B, hB, hsub hxA, hyB⟩
  · obtain ⟨hsub, -⟩ := hBA
    exact ⟨A, hA, hxA, hsub hyB⟩

/-- Choose a chain member containing a given union element. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainMem {c : Set (MaxImm (K := K))}
    {x : MaxAmbient K} (hx : x ∈ chainCarrier c) :
    MaxImm (K := K) :=
  Classical.choose (mem_chainCarrier.mp hx)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem_mem {c : Set (MaxImm (K := K))}
    {x : MaxAmbient K} (hx : x ∈ chainCarrier c) :
    chainMem hx ∈ c :=
  (Classical.choose_spec (mem_chainCarrier.mp hx)).1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem_carrier {c : Set (MaxImm (K := K))}
    {x : MaxAmbient K} (hx : x ∈ chainCarrier c) :
    x ∈ (chainMem hx).carrier :=
  (Classical.choose_spec (mem_chainCarrier.mp hx)).2

/-- Choose a chain member containing two union elements. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainMem₂ {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    MaxImm (K := K) :=
  Classical.choose (exists_mem_chain_of_pair hc hx hy)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₂_mem {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    chainMem₂ hc hx hy ∈ c :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₂_left {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    x ∈ (chainMem₂ hc hx hy).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).2.1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₂_right {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    y ∈ (chainMem₂ hc hx hy).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).2.2

/-- Operations in a larger chain member agree with operations downstairs. (Kuhlmann, Lemma 8.20) -/
lemma chain_op_indep {c : Set (MaxImm (K := K))}
    {A B : MaxImm (K := K)} (hA : A ∈ c) (hB : B ∈ c)
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hxA : x ∈ A.carrier) (hyA : y ∈ A.carrier)
    (hxB : x ∈ B.carrier) (hyB : y ∈ B.carrier) :
    ((⟨x, hxA⟩ + ⟨y, hyA⟩ : A.carrier) : MaxAmbient K) =
      ((⟨x, hxB⟩ + ⟨y, hyB⟩ : B.carrier) : MaxAmbient K) := by
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, hadd, -⟩ := hAB
    have hsum := congrArg Subtype.val (hadd ⟨x, hxA⟩ ⟨y, hyA⟩)
    have hx : MaxImm.incl hsub ⟨x, hxA⟩ = (⟨x, hxB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyA⟩ = (⟨y, hyB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hA :
        ((⟨x, hxA⟩ + ⟨y, hyA⟩ : A.carrier) : MaxAmbient K) =
          ((MaxImm.incl hsub (⟨x, hxA⟩ + ⟨y, hyA⟩) : B.carrier) :
            MaxAmbient K) :=
      rfl
    rw [hA, hsum, hx, hy]
  · obtain ⟨hsub, hadd, -⟩ := hBA
    have hsum := congrArg Subtype.val (hadd ⟨x, hxB⟩ ⟨y, hyB⟩)
    have hx : MaxImm.incl hsub ⟨x, hxB⟩ = (⟨x, hxA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyB⟩ = (⟨y, hyA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hB :
        ((⟨x, hxB⟩ + ⟨y, hyB⟩ : B.carrier) : MaxAmbient K) =
          ((MaxImm.incl hsub (⟨x, hxB⟩ + ⟨y, hyB⟩) : A.carrier) :
            MaxAmbient K) :=
      rfl
    rw [hB, hsum, hx, hy]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_mul_indep {c : Set (MaxImm (K := K))}
    {A B : MaxImm (K := K)} (hA : A ∈ c) (hB : B ∈ c)
    (hc : IsChain (· ≤ ·) c) {x y : MaxAmbient K}
    (hxA : x ∈ A.carrier) (hyA : y ∈ A.carrier)
    (hxB : x ∈ B.carrier) (hyB : y ∈ B.carrier) :
    ((⟨x, hxA⟩ * ⟨y, hyA⟩ : A.carrier) : MaxAmbient K) =
      ((⟨x, hxB⟩ * ⟨y, hyB⟩ : B.carrier) : MaxAmbient K) := by
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, -, hmul, -⟩ := hAB
    have hprod := congrArg Subtype.val (hmul ⟨x, hxA⟩ ⟨y, hyA⟩)
    have hx : MaxImm.incl hsub ⟨x, hxA⟩ = (⟨x, hxB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyA⟩ = (⟨y, hyB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hA :
        ((⟨x, hxA⟩ * ⟨y, hyA⟩ : A.carrier) : MaxAmbient K) =
          ((MaxImm.incl hsub (⟨x, hxA⟩ * ⟨y, hyA⟩) : B.carrier) :
            MaxAmbient K) :=
      rfl
    rw [hA, hprod, hx, hy]
  · obtain ⟨hsub, -, hmul, -⟩ := hBA
    have hprod := congrArg Subtype.val (hmul ⟨x, hxB⟩ ⟨y, hyB⟩)
    have hx : MaxImm.incl hsub ⟨x, hxB⟩ = (⟨x, hxA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyB⟩ = (⟨y, hyA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hB :
        ((⟨x, hxB⟩ * ⟨y, hyB⟩ : B.carrier) : MaxAmbient K) =
          ((MaxImm.incl hsub (⟨x, hxB⟩ * ⟨y, hyB⟩) : A.carrier) :
            MaxAmbient K) :=
      rfl
    rw [hB, hprod, hx, hy]

end ValuativeRel
