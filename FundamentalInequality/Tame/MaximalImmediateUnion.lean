/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.MaximalImmediateOrder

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

/-- Carrier of the union of a family of ambient extensions. -/
def chainCarrier (c : Set (AmbientImm (K := K))) : Set (GravettAmbient K) :=
  ⋃ A ∈ c, A.carrier

lemma mem_chainCarrier {c : Set (AmbientImm (K := K))} {x : GravettAmbient K} :
    x ∈ chainCarrier c ↔ ∃ A ∈ c, x ∈ A.carrier :=
  by
    simp [chainCarrier, Set.mem_iUnion]

/-- A member of a chain containing two given union elements. -/
lemma exists_mem_chain_of_pair {c : Set (AmbientImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    ∃ A ∈ c, x ∈ A.carrier ∧ y ∈ A.carrier := by
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp hx
  obtain ⟨B, hB, hyB⟩ := mem_chainCarrier.mp hy
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, -⟩ := hAB
    exact ⟨B, hB, hsub hxA, hyB⟩
  · obtain ⟨hsub, -⟩ := hBA
    exact ⟨A, hA, hxA, hsub hyB⟩

/-- Choose a chain member containing a given union element. -/
noncomputable def chainMem {c : Set (AmbientImm (K := K))}
    {x : GravettAmbient K} (hx : x ∈ chainCarrier c) :
    AmbientImm (K := K) :=
  Classical.choose (mem_chainCarrier.mp hx)

lemma chainMem_mem {c : Set (AmbientImm (K := K))}
    {x : GravettAmbient K} (hx : x ∈ chainCarrier c) :
    chainMem hx ∈ c :=
  (Classical.choose_spec (mem_chainCarrier.mp hx)).1

lemma chainMem_carrier {c : Set (AmbientImm (K := K))}
    {x : GravettAmbient K} (hx : x ∈ chainCarrier c) :
    x ∈ (chainMem hx).carrier :=
  (Classical.choose_spec (mem_chainCarrier.mp hx)).2

/-- Choose a chain member containing two union elements. -/
noncomputable def chainMem₂ {c : Set (AmbientImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    AmbientImm (K := K) :=
  Classical.choose (exists_mem_chain_of_pair hc hx hy)

lemma chainMem₂_mem {c : Set (AmbientImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    chainMem₂ hc hx hy ∈ c :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).1

lemma chainMem₂_left {c : Set (AmbientImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    x ∈ (chainMem₂ hc hx hy).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).2.1

lemma chainMem₂_right {c : Set (AmbientImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c) :
    y ∈ (chainMem₂ hc hx hy).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_pair hc hx hy)).2.2

/-- Operations in a larger chain member agree with operations downstairs. -/
lemma chain_op_indep {c : Set (AmbientImm (K := K))}
    {A B : AmbientImm (K := K)} (hA : A ∈ c) (hB : B ∈ c)
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hxA : x ∈ A.carrier) (hyA : y ∈ A.carrier)
    (hxB : x ∈ B.carrier) (hyB : y ∈ B.carrier) :
    ((⟨x, hxA⟩ + ⟨y, hyA⟩ : A.carrier) : GravettAmbient K) =
      ((⟨x, hxB⟩ + ⟨y, hyB⟩ : B.carrier) : GravettAmbient K) := by
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, hadd, -⟩ := hAB
    have hsum := congrArg Subtype.val (hadd ⟨x, hxA⟩ ⟨y, hyA⟩)
    have hx : AmbientImm.incl hsub ⟨x, hxA⟩ = (⟨x, hxB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hy : AmbientImm.incl hsub ⟨y, hyA⟩ = (⟨y, hyB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hA :
        ((⟨x, hxA⟩ + ⟨y, hyA⟩ : A.carrier) : GravettAmbient K) =
          ((AmbientImm.incl hsub (⟨x, hxA⟩ + ⟨y, hyA⟩) : B.carrier) :
            GravettAmbient K) :=
      rfl
    rw [hA, hsum, hx, hy]
  · obtain ⟨hsub, hadd, -⟩ := hBA
    have hsum := congrArg Subtype.val (hadd ⟨x, hxB⟩ ⟨y, hyB⟩)
    have hx : AmbientImm.incl hsub ⟨x, hxB⟩ = (⟨x, hxA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hy : AmbientImm.incl hsub ⟨y, hyB⟩ = (⟨y, hyA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hB :
        ((⟨x, hxB⟩ + ⟨y, hyB⟩ : B.carrier) : GravettAmbient K) =
          ((AmbientImm.incl hsub (⟨x, hxB⟩ + ⟨y, hyB⟩) : A.carrier) :
            GravettAmbient K) :=
      rfl
    rw [hB, hsum, hx, hy]

lemma chain_mul_indep {c : Set (AmbientImm (K := K))}
    {A B : AmbientImm (K := K)} (hA : A ∈ c) (hB : B ∈ c)
    (hc : IsChain (· ≤ ·) c) {x y : GravettAmbient K}
    (hxA : x ∈ A.carrier) (hyA : y ∈ A.carrier)
    (hxB : x ∈ B.carrier) (hyB : y ∈ B.carrier) :
    ((⟨x, hxA⟩ * ⟨y, hyA⟩ : A.carrier) : GravettAmbient K) =
      ((⟨x, hxB⟩ * ⟨y, hyB⟩ : B.carrier) : GravettAmbient K) := by
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, -, hmul, -⟩ := hAB
    have hprod := congrArg Subtype.val (hmul ⟨x, hxA⟩ ⟨y, hyA⟩)
    have hx : AmbientImm.incl hsub ⟨x, hxA⟩ = (⟨x, hxB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hy : AmbientImm.incl hsub ⟨y, hyA⟩ = (⟨y, hyB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hA :
        ((⟨x, hxA⟩ * ⟨y, hyA⟩ : A.carrier) : GravettAmbient K) =
          ((AmbientImm.incl hsub (⟨x, hxA⟩ * ⟨y, hyA⟩) : B.carrier) :
            GravettAmbient K) :=
      rfl
    rw [hA, hprod, hx, hy]
  · obtain ⟨hsub, -, hmul, -⟩ := hBA
    have hprod := congrArg Subtype.val (hmul ⟨x, hxB⟩ ⟨y, hyB⟩)
    have hx : AmbientImm.incl hsub ⟨x, hxB⟩ = (⟨x, hxA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hy : AmbientImm.incl hsub ⟨y, hyB⟩ = (⟨y, hyA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hB :
        ((⟨x, hxB⟩ * ⟨y, hyB⟩ : B.carrier) : GravettAmbient K) =
          ((AmbientImm.incl hsub (⟨x, hxB⟩ * ⟨y, hyB⟩) : A.carrier) :
            GravettAmbient K) :=
      rfl
    rw [hB, hprod, hx, hy]

end ValuativeRel
