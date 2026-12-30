/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionField

/-!
# Ring axioms on a chain union of ambient immediate extensions

The union of a nonempty chain of ambient immediate extensions is a
commutative ring: each axiom is checked in a single chain member that
contains the finitely many elements involved.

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
lemma chainAdd_comm (hc : IsChain (· ≤ ·) c)
    (x y : chainCarrier (K := K) c) :
    chainAdd hc x y = chainAdd hc y x := by
  apply Subtype.ext
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  have hA : A ∈ c := chainMem₂_mem hc x.2 y.2
  rw [chainAdd_eq_of_mem hc hA x y hx hy,
    chainAdd_eq_of_mem hc hA y x hy hx]
  exact congrArg Subtype.val (add_comm (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_comm (hc : IsChain (· ≤ ·) c)
    (x y : chainCarrier (K := K) c) :
    chainMul hc x y = chainMul hc y x := by
  apply Subtype.ext
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  have hA : A ∈ c := chainMem₂_mem hc x.2 y.2
  rw [chainMul_eq_of_mem hc hA x y hx hy,
    chainMul_eq_of_mem hc hA y x hy hx]
  exact congrArg Subtype.val (mul_comm (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAdd_assoc (hc : IsChain (· ≤ ·) c)
    (x y z : chainCarrier (K := K) c) :
    chainAdd hc (chainAdd hc x y) z =
      chainAdd hc x (chainAdd hc y z) := by
  apply Subtype.ext
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hxy : (chainAdd hc x y).1 =
      ((⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K) :=
    chainAdd_eq_of_mem hc hA x y hx hy
  have hyz : (chainAdd hc y z).1 =
      ((⟨y.1, hy⟩ + ⟨z.1, hz⟩ : A.carrier) : MaxAmbient K) :=
    chainAdd_eq_of_mem hc hA y z hy hz
  have hxyA : (chainAdd hc x y).1 ∈ A.carrier := by
    rw [hxy]; exact (⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier).2
  have hyzA : (chainAdd hc y z).1 ∈ A.carrier := by
    rw [hyz]; exact (⟨y.1, hy⟩ + ⟨z.1, hz⟩ : A.carrier).2
  rw [chainAdd_eq_of_mem hc hA (chainAdd hc x y) z hxyA hz,
    chainAdd_eq_of_mem hc hA x (chainAdd hc y z) hx hyzA]
  have hxys : (⟨(chainAdd hc x y).1, hxyA⟩ : A.carrier) =
      ⟨x.1, hx⟩ + ⟨y.1, hy⟩ := Subtype.ext hxy
  have hyzs : (⟨(chainAdd hc y z).1, hyzA⟩ : A.carrier) =
      ⟨y.1, hy⟩ + ⟨z.1, hz⟩ := Subtype.ext hyz
  rw [hxys, hyzs]
  exact congrArg Subtype.val
    (add_assoc (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩ ⟨z.1, hz⟩)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_assoc (hc : IsChain (· ≤ ·) c)
    (x y z : chainCarrier (K := K) c) :
    chainMul hc (chainMul hc x y) z =
      chainMul hc x (chainMul hc y z) := by
  apply Subtype.ext
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hxy : (chainMul hc x y).1 =
      ((⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K) :=
    chainMul_eq_of_mem hc hA x y hx hy
  have hyz : (chainMul hc y z).1 =
      ((⟨y.1, hy⟩ * ⟨z.1, hz⟩ : A.carrier) : MaxAmbient K) :=
    chainMul_eq_of_mem hc hA y z hy hz
  have hxyA : (chainMul hc x y).1 ∈ A.carrier := by
    rw [hxy]; exact (⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier).2
  have hyzA : (chainMul hc y z).1 ∈ A.carrier := by
    rw [hyz]; exact (⟨y.1, hy⟩ * ⟨z.1, hz⟩ : A.carrier).2
  rw [chainMul_eq_of_mem hc hA (chainMul hc x y) z hxyA hz,
    chainMul_eq_of_mem hc hA x (chainMul hc y z) hx hyzA]
  have hxys : (⟨(chainMul hc x y).1, hxyA⟩ : A.carrier) =
      ⟨x.1, hx⟩ * ⟨y.1, hy⟩ := Subtype.ext hxy
  have hyzs : (⟨(chainMul hc y z).1, hyzA⟩ : A.carrier) =
      ⟨y.1, hy⟩ * ⟨z.1, hz⟩ := Subtype.ext hyz
  rw [hxys, hyzs]
  exact congrArg Subtype.val
    (mul_assoc (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩ ⟨z.1, hz⟩)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAdd_zero (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainAdd hc x (chainZero hne) = x := by
  apply Subtype.ext
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp x.2
  have h0 : (chainZero hne).1 ∈ A.carrier := by
    rw [chainZero_eq_of_mem hc hne hA]
    exact (0 : A.carrier).2
  rw [chainAdd_eq_of_mem hc hA x (chainZero hne) hxA h0]
  have : (⟨(chainZero hne).1, h0⟩ : A.carrier) = 0 :=
    Subtype.ext (chainZero_eq_of_mem hc hne hA)
  rw [this, add_zero]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_one (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainMul hc x (chainOne hne) = x := by
  apply Subtype.ext
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp x.2
  have h1 : (chainOne hne).1 ∈ A.carrier := by
    rw [chainOne_eq_of_mem hc hne hA]
    exact (1 : A.carrier).2
  rw [chainMul_eq_of_mem hc hA x (chainOne hne) hxA h1]
  have : (⟨(chainOne hne).1, h1⟩ : A.carrier) = 1 :=
    Subtype.ext (chainOne_eq_of_mem hc hne hA)
  rw [this, mul_one]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainMul_add (hc : IsChain (· ≤ ·) c)
    (x y z : chainCarrier (K := K) c) :
    chainMul hc x (chainAdd hc y z) =
      chainAdd hc (chainMul hc x y) (chainMul hc x z) := by
  apply Subtype.ext
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hyz : (chainAdd hc y z).1 =
      ((⟨y.1, hy⟩ + ⟨z.1, hz⟩ : A.carrier) : MaxAmbient K) :=
    chainAdd_eq_of_mem hc hA y z hy hz
  have hxy : (chainMul hc x y).1 =
      ((⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier) : MaxAmbient K) :=
    chainMul_eq_of_mem hc hA x y hx hy
  have hxz : (chainMul hc x z).1 =
      ((⟨x.1, hx⟩ * ⟨z.1, hz⟩ : A.carrier) : MaxAmbient K) :=
    chainMul_eq_of_mem hc hA x z hx hz
  have hyzA : (chainAdd hc y z).1 ∈ A.carrier := by
    rw [hyz]; exact (⟨y.1, hy⟩ + ⟨z.1, hz⟩ : A.carrier).2
  have hxyA : (chainMul hc x y).1 ∈ A.carrier := by
    rw [hxy]; exact (⟨x.1, hx⟩ * ⟨y.1, hy⟩ : A.carrier).2
  have hxzA : (chainMul hc x z).1 ∈ A.carrier := by
    rw [hxz]; exact (⟨x.1, hx⟩ * ⟨z.1, hz⟩ : A.carrier).2
  rw [chainMul_eq_of_mem hc hA x (chainAdd hc y z) hx hyzA,
    chainAdd_eq_of_mem hc hA (chainMul hc x y) (chainMul hc x z) hxyA hxzA]
  have hyzs : (⟨(chainAdd hc y z).1, hyzA⟩ : A.carrier) =
      ⟨y.1, hy⟩ + ⟨z.1, hz⟩ := Subtype.ext hyz
  have hxys : (⟨(chainMul hc x y).1, hxyA⟩ : A.carrier) =
      ⟨x.1, hx⟩ * ⟨y.1, hy⟩ := Subtype.ext hxy
  have hxzs : (⟨(chainMul hc x z).1, hxzA⟩ : A.carrier) =
      ⟨x.1, hx⟩ * ⟨z.1, hz⟩ := Subtype.ext hxz
  rw [hyzs, hxys, hxzs]
  exact congrArg Subtype.val
    (mul_add (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩ ⟨z.1, hz⟩)

/-- Negation on the union. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainNeg
    (x : chainCarrier (K := K) c) : chainCarrier (K := K) c :=
  let A := chainMem (c := c) x.2
  have hx : x.1 ∈ A.carrier := chainMem_carrier x.2
  ⟨((-⟨x.1, hx⟩ : A.carrier) : MaxAmbient K),
    mem_chainCarrier.mpr ⟨A, chainMem_mem x.2, (-⟨x.1, hx⟩ : A.carrier).2⟩⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainNeg_eq_of_mem (hc : IsChain (· ≤ ·) c)
    {A : MaxImm (K := K)} (hA : A ∈ c)
    (x : chainCarrier (K := K) c) (hx : x.1 ∈ A.carrier) :
    (chainNeg x).1 = ((-⟨x.1, hx⟩ : A.carrier) : MaxAmbient K) := by
  let B := chainMem (c := c) x.2
  have hxB : x.1 ∈ B.carrier := chainMem_carrier x.2
  have hB : B ∈ c := chainMem_mem x.2
  change ((-⟨x.1, hxB⟩ : B.carrier) : MaxAmbient K) =
    ((-⟨x.1, hx⟩ : A.carrier) : MaxAmbient K)
  rcases IsChain.total hc hB hA with hBA | hAB
  · obtain ⟨hsub, hadd, -, halg, -⟩ := hBA
    have hneg : MaxImm.incl hsub (-⟨x.1, hxB⟩ : B.carrier) =
        -⟨x.1, hx⟩ := by
      apply add_left_cancel (a := (⟨x.1, hx⟩ : A.carrier))
      have hxincl : MaxImm.incl hsub ⟨x.1, hxB⟩ =
          (⟨x.1, hx⟩ : A.carrier) := Subtype.ext rfl
      have hsum := hadd (⟨x.1, hxB⟩ : B.carrier) (-⟨x.1, hxB⟩)
      have h0 : MaxImm.incl hsub (0 : B.carrier) = (0 : A.carrier) := by
        rw [← map_zero (algebraMap K B.carrier), halg, map_zero]
      calc (⟨x.1, hx⟩ : A.carrier) +
            MaxImm.incl hsub (-⟨x.1, hxB⟩)
          = MaxImm.incl hsub ⟨x.1, hxB⟩ +
              MaxImm.incl hsub (-⟨x.1, hxB⟩) := by rw [hxincl]
        _ = MaxImm.incl hsub
              (⟨x.1, hxB⟩ + -⟨x.1, hxB⟩) := hsum.symm
        _ = MaxImm.incl hsub 0 := by rw [add_neg_cancel]
        _ = 0 := h0
        _ = (⟨x.1, hx⟩ : A.carrier) + -⟨x.1, hx⟩ :=
            (add_neg_cancel _).symm
    exact congrArg Subtype.val hneg
  · obtain ⟨hsub, hadd, -, halg, -⟩ := hAB
    have hneg : MaxImm.incl hsub (-⟨x.1, hx⟩ : A.carrier) =
        -⟨x.1, hxB⟩ := by
      apply add_left_cancel (a := (⟨x.1, hxB⟩ : B.carrier))
      have hxincl : MaxImm.incl hsub ⟨x.1, hx⟩ =
          (⟨x.1, hxB⟩ : B.carrier) := Subtype.ext rfl
      have hsum := hadd (⟨x.1, hx⟩ : A.carrier) (-⟨x.1, hx⟩)
      have h0 : MaxImm.incl hsub (0 : A.carrier) = (0 : B.carrier) := by
        rw [← map_zero (algebraMap K A.carrier), halg, map_zero]
      calc (⟨x.1, hxB⟩ : B.carrier) +
            MaxImm.incl hsub (-⟨x.1, hx⟩)
          = MaxImm.incl hsub ⟨x.1, hx⟩ +
              MaxImm.incl hsub (-⟨x.1, hx⟩) := by rw [hxincl]
        _ = MaxImm.incl hsub
              (⟨x.1, hx⟩ + -⟨x.1, hx⟩) := hsum.symm
        _ = MaxImm.incl hsub 0 := by rw [add_neg_cancel]
        _ = 0 := h0
        _ = (⟨x.1, hxB⟩ : B.carrier) + -⟨x.1, hxB⟩ :=
            (add_neg_cancel _).symm
    exact (congrArg Subtype.val hneg).symm

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainAdd_neg (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    (x : chainCarrier (K := K) c) :
    chainAdd hc x (chainNeg x) = chainZero hne := by
  apply Subtype.ext
  obtain ⟨A, hA, hxA⟩ := mem_chainCarrier.mp x.2
  have hneg : (chainNeg x).1 ∈ A.carrier := by
    rw [chainNeg_eq_of_mem (A := A) hc hA x hxA]
    exact (-⟨x.1, hxA⟩ : A.carrier).2
  rw [chainAdd_eq_of_mem hc hA x (chainNeg x) hxA hneg,
    chainZero_eq_of_mem hc hne hA]
  have : (⟨(chainNeg x).1, hneg⟩ : A.carrier) = -⟨x.1, hxA⟩ :=
    Subtype.ext (chainNeg_eq_of_mem hc hA x hxA)
  rw [this, add_neg_cancel]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainZero_ne_one (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    chainZero hne ≠ chainOne hne := by
  intro h
  have hN : c.Nonempty := hne
  obtain ⟨A, hA⟩ := hN
  have h0 := chainZero_eq_of_mem hc ⟨A, hA⟩ hA
  have h1 := chainOne_eq_of_mem hc ⟨A, hA⟩ hA
  have h01 : ((0 : A.carrier) : MaxAmbient K) =
      ((1 : A.carrier) : MaxAmbient K) := by
    rw [← h0, ← h1]
    exact congrArg Subtype.val h
  exact zero_ne_one (Subtype.ext h01)

end ValuativeRel
