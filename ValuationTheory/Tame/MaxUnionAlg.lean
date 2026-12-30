/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionVal
public import ValuationTheory.Tame.CoarseningImmediate

/-!
# Algebra and immediacy of a chain union

A nonempty chain of ambient immediate extensions of `K` has an upper
bound: the union is again an immediate valued extension of `K`.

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

/-- Image of `K` in the union, computed in a chosen member. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainAlgebraMap (hne : c.Nonempty) (k : K) :
    chainCarrier (K := K) c :=
  ⟨((algebraMap K (chainAny hne).carrier k : (chainAny hne).carrier) :
      MaxAmbient K),
    mem_chainCarrier.mpr
      ⟨chainAny hne, chainAny_mem hne,
        (algebraMap K (chainAny hne).carrier k).2⟩⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAlgebraMap_eq_of_mem (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) {A : MaxImm (K := K)} (hA : A ∈ c) (k : K) :
    (chainAlgebraMap hne k).1 =
      ((algebraMap K A.carrier k : A.carrier) : MaxAmbient K) := by
  rcases IsChain.total hc (chainAny_mem hne) hA with hle | hle
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have hval :
        ((MaxImm.incl hsub
            (algebraMap K (chainAny hne).carrier k) : A.carrier) :
          MaxAmbient K) =
          ((algebraMap K (chainAny hne).carrier k :
            (chainAny hne).carrier) : MaxAmbient K) := rfl
    have := congrArg Subtype.val (halg k)
    simpa [chainAlgebraMap, hval] using this
  · obtain ⟨hsub, -, -, halg, -⟩ := hle
    have hval :
        ((MaxImm.incl hsub (algebraMap K A.carrier k) :
            (chainAny hne).carrier) : MaxAmbient K) =
          ((algebraMap K A.carrier k : A.carrier) :
            MaxAmbient K) := rfl
    have := congrArg Subtype.val (halg k)
    simpa [chainAlgebraMap, hval] using this.symm

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAlgebraMap_mem (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {A : MaxImm (K := K)} (hA : A ∈ c) (k : K) :
    (chainAlgebraMap hne k).1 ∈ A.carrier := by
  rw [chainAlgebraMap_eq_of_mem hc hne hA]
  exact (algebraMap K A.carrier k).2

/-- The union as a `K`-algebra. (Kuhlmann, Lemma 8.20) -/
@[reducible]
noncomputable def chainAlgebra (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) :
    letI := chainField hc hne
    Algebra K (chainCarrier (K := K) c) :=
  letI := chainField hc hne
  RingHom.toAlgebra
    { toFun := chainAlgebraMap hne
      map_one' := by
        apply Subtype.ext
        have hN : c.Nonempty := hne
        obtain ⟨A, hA⟩ := hN
        have hN' : c.Nonempty := ⟨A, hA⟩
        refine (chainAlgebraMap_eq_of_mem hc hN' hA 1).trans ?_
        rw [map_one]
        exact (chainOne_eq_of_mem hc hne hA).symm
      map_mul' := by
        intro x y
        apply Subtype.ext
        have hN : c.Nonempty := hne
        obtain ⟨A, hA⟩ := hN
        have hN' : c.Nonempty := ⟨A, hA⟩
        have hx := chainAlgebraMap_mem hc hN' hA x
        have hy := chainAlgebraMap_mem hc hN' hA y
        refine (chainAlgebraMap_eq_of_mem hc hN' hA (x * y)).trans ?_
        have hmul := chainMul_eq_of_mem hc hA
          (chainAlgebraMap hne x) (chainAlgebraMap hne y) hx hy
        refine Eq.trans ?_ hmul.symm
        have hx' : (⟨(chainAlgebraMap hne x).1, hx⟩ : A.carrier) =
            algebraMap K A.carrier x :=
          Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA x)
        have hy' : (⟨(chainAlgebraMap hne y).1, hy⟩ : A.carrier) =
            algebraMap K A.carrier y :=
          Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA y)
        rw [hx', hy', ← map_mul]
      map_zero' := by
        apply Subtype.ext
        have hN : c.Nonempty := hne
        obtain ⟨A, hA⟩ := hN
        have hN' : c.Nonempty := ⟨A, hA⟩
        refine (chainAlgebraMap_eq_of_mem hc hN' hA 0).trans ?_
        rw [map_zero]
        exact (chainZero_eq_of_mem hc hne hA).symm
      map_add' := by
        intro x y
        apply Subtype.ext
        have hN : c.Nonempty := hne
        obtain ⟨A, hA⟩ := hN
        have hN' : c.Nonempty := ⟨A, hA⟩
        have hx := chainAlgebraMap_mem hc hN' hA x
        have hy := chainAlgebraMap_mem hc hN' hA y
        refine (chainAlgebraMap_eq_of_mem hc hN' hA (x + y)).trans ?_
        have hadd := chainAdd_eq_of_mem hc hA
          (chainAlgebraMap hne x) (chainAlgebraMap hne y) hx hy
        refine Eq.trans ?_ hadd.symm
        have hx' : (⟨(chainAlgebraMap hne x).1, hx⟩ : A.carrier) =
            algebraMap K A.carrier x :=
          Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA x)
        have hy' : (⟨(chainAlgebraMap hne y).1, hy⟩ : A.carrier) =
            algebraMap K A.carrier y :=
          Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA y)
        rw [hx', hy', ← map_add] }

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_vle_algebraMap (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x y : K) :
    chainVle hc (chainAlgebraMap hne x) (chainAlgebraMap hne y) ↔
      x ≤ᵥ y := by
  have hN : c.Nonempty := hne
  obtain ⟨A, hA⟩ := hN
  have hN' : c.Nonempty := ⟨A, hA⟩
  have hx := chainAlgebraMap_mem hc hN' hA x
  have hy := chainAlgebraMap_mem hc hN' hA y
  rw [chainVle_iff_of_mem hc hA _ _ hx hy]
  have hx' : (⟨(chainAlgebraMap hne x).1, hx⟩ : A.carrier) =
      algebraMap K A.carrier x :=
    Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA x)
  have hy' : (⟨(chainAlgebraMap hne y).1, hy⟩ : A.carrier) =
      algebraMap K A.carrier y :=
    Subtype.ext (chainAlgebraMap_eq_of_mem hc hN' hA y)
  rw [hx', hy']
  exact vle_iff_vle (A := K) (B := A.carrier) x y

/-- Valuative extension from `K` to the union. (Kuhlmann, Lemma 8.20) -/
theorem chain_valuativeExtension (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) :
    letI := chainField hc hne
    letI := chainAlgebra hc hne
    letI := chainValuativeRel hc hne
    ValuativeExtension K (chainCarrier (K := K) c) :=
  letI := chainField hc hne
  letI := chainAlgebra hc hne
  letI := chainValuativeRel hc hne
  ⟨fun x y ↦ by
    change chainVle hc (chainAlgebraMap hne x) (chainAlgebraMap hne y) ↔
      x ≤ᵥ y
    exact chain_vle_algebraMap hc hne x y⟩

end ValuativeRel
