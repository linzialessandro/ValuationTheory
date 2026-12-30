/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnion
public import Mathlib.Algebra.Field.Basic

/-!
# Field structure on a chain union of ambient immediate extensions

Operations on the union are computed in any chain member containing the
operands. Independence of that choice makes the union a field.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5,
  Lemma 8.20.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma exists_mem_chain_of_triple {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) :
    ∃ A ∈ c, x ∈ A.carrier ∧ y ∈ A.carrier ∧ z ∈ A.carrier := by
  obtain ⟨A, hA, hxA, hyA⟩ := exists_mem_chain_of_pair hc hx hy
  obtain ⟨B, hB, hzB⟩ := mem_chainCarrier.mp hz
  rcases hc.total hA hB with hAB | hBA
  · obtain ⟨hsub, -⟩ := hAB
    exact ⟨B, hB, hsub hxA, hsub hyA, hzB⟩
  · obtain ⟨hsub, -⟩ := hBA
    exact ⟨A, hA, hxA, hyA, hsub hzB⟩

/-- A chosen chain member containing three union elements. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainMem₃ {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) : MaxImm (K := K) :=
  Classical.choose (exists_mem_chain_of_triple hc hx hy hz)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₃_mem {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) :
    chainMem₃ hc hx hy hz ∈ c :=
  (Classical.choose_spec (exists_mem_chain_of_triple hc hx hy hz)).1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₃_fst {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) :
    x ∈ (chainMem₃ hc hx hy hz).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_triple hc hx hy hz)).2.1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₃_snd {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) :
    y ∈ (chainMem₃ hc hx hy hz).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_triple hc hx hy hz)).2.2.1

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMem₃_thd {c : Set (MaxImm (K := K))}
    (hc : IsChain (· ≤ ·) c) {x y z : MaxAmbient K}
    (hx : x ∈ chainCarrier c) (hy : y ∈ chainCarrier c)
    (hz : z ∈ chainCarrier c) :
    z ∈ (chainMem₃ hc hx hy hz).carrier :=
  (Classical.choose_spec (exists_mem_chain_of_triple hc hx hy hz)).2.2.2

variable {c : Set (MaxImm (K := K))} (hc : IsChain (· ≤ ·) c)
  (hne : c.Nonempty)

/-- Addition on the union, computed in a member containing both summands. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainAdd (x y : chainCarrier (K := K) c) :
    chainCarrier (K := K) c :=
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  ⟨((⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K),
    mem_chainCarrier.mpr ⟨A, chainMem₂_mem hc x.2 y.2,
      (⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier).2⟩⟩

/-- Multiplication on the union. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainMul (x y : chainCarrier (K := K) c) :
    chainCarrier (K := K) c :=
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  ⟨((⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K),
    mem_chainCarrier.mpr ⟨A, chainMem₂_mem hc x.2 y.2,
      (⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier).2⟩⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAdd_eq_of_mem {A : MaxImm (K := K)} (hA : A ∈ c)
    (x y : chainCarrier (K := K) c)
    (hx : x.1 ∈ A.carrier) (hy : y.1 ∈ A.carrier) :
    (chainAdd hc x y).1 =
      ((⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K) :=
  chain_op_indep (chainMem₂_mem hc x.2 y.2) hA hc
    (chainMem₂_left hc x.2 y.2) (chainMem₂_right hc x.2 y.2) hx hy

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_eq_of_mem {A : MaxImm (K := K)} (hA : A ∈ c)
    (x y : chainCarrier (K := K) c)
    (hx : x.1 ∈ A.carrier) (hy : y.1 ∈ A.carrier) :
    (chainMul hc x y).1 =
      ((⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K) :=
  chain_mul_indep (chainMem₂_mem hc x.2 y.2) hA hc
    (chainMem₂_left hc x.2 y.2) (chainMem₂_right hc x.2 y.2) hx hy

/-- A chosen member of a nonempty chain. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainAny : MaxImm (K := K) :=
  Classical.choose hne

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAny_mem : chainAny hne ∈ c :=
  Classical.choose_spec hne

/-- Zero of the union. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainZero : chainCarrier (K := K) c :=
  ⟨((0 : (chainAny hne).carrier) : MaxAmbient K),
    mem_chainCarrier.mpr ⟨chainAny hne, chainAny_mem hne, (0 : (chainAny hne).carrier).2⟩⟩

/-- One of the union. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainOne : chainCarrier (K := K) c :=
  ⟨((1 : (chainAny hne).carrier) : MaxAmbient K),
    mem_chainCarrier.mpr ⟨chainAny hne, chainAny_mem hne, (1 : (chainAny hne).carrier).2⟩⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainZero_eq_of_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    (chainZero hne).1 = ((0 : A.carrier) : MaxAmbient K) := by
  rcases IsChain.total hc (chainAny_mem hne) hA with hle | hle
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have h0 : MaxImm.incl hsub (0 : (chainAny hne).carrier) =
        (0 : A.carrier) := by
      rw [← map_zero (algebraMap K (chainAny hne).carrier), halg, map_zero]
    have hval : ((MaxImm.incl hsub (0 : (chainAny hne).carrier) :
        A.carrier) : MaxAmbient K) =
        ((0 : (chainAny hne).carrier) : MaxAmbient K) := rfl
    simpa [chainZero, hval] using congrArg Subtype.val h0
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have h0 : MaxImm.incl hsub (0 : A.carrier) =
        (0 : (chainAny hne).carrier) := by
      rw [← map_zero (algebraMap K A.carrier), halg, map_zero]
    have hval : ((MaxImm.incl hsub (0 : A.carrier) : (chainAny hne).carrier) :
        MaxAmbient K) = ((0 : A.carrier) : MaxAmbient K) := rfl
    simpa [chainZero, hval] using (congrArg Subtype.val h0).symm

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainOne_eq_of_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) :
    (chainOne hne).1 = ((1 : A.carrier) : MaxAmbient K) := by
  rcases IsChain.total hc (chainAny_mem hne) hA with hle | hle
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have h1 : MaxImm.incl hsub (1 : (chainAny hne).carrier) =
        (1 : A.carrier) := by
      rw [← map_one (algebraMap K (chainAny hne).carrier), halg, map_one]
    have hval : ((MaxImm.incl hsub (1 : (chainAny hne).carrier) :
        A.carrier) : MaxAmbient K) =
        ((1 : (chainAny hne).carrier) : MaxAmbient K) := rfl
    simpa [chainOne, hval] using congrArg Subtype.val h1
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have h1 : MaxImm.incl hsub (1 : A.carrier) =
        (1 : (chainAny hne).carrier) := by
      rw [← map_one (algebraMap K A.carrier), halg, map_one]
    have hval : ((MaxImm.incl hsub (1 : A.carrier) : (chainAny hne).carrier) :
        MaxAmbient K) = ((1 : A.carrier) : MaxAmbient K) := rfl
    simpa [chainOne, hval] using (congrArg Subtype.val h1).symm

end ValuativeRel
