/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionFieldInst

/-!
# Valuation on a chain union of ambient immediate extensions

The valuative relation on the union is computed in any chain member
containing the two elements. Compatibility of the inclusions makes this
independent of the chosen member.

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
lemma chain_vle_indep {A B : MaxImm (K := K)}
    (hA : A ∈ c) (hB : B ∈ c) (hc : IsChain (· ≤ ·) c)
    {x y : MaxAmbient K}
    (hxA : x ∈ A.carrier) (hyA : y ∈ A.carrier)
    (hxB : x ∈ B.carrier) (hyB : y ∈ B.carrier) :
    ((⟨x, hxA⟩ : A.carrier) ≤ᵥ ⟨y, hyA⟩) ↔
      ((⟨x, hxB⟩ : B.carrier) ≤ᵥ ⟨y, hyB⟩) := by
  rcases IsChain.total hc hA hB with hAB | hBA
  · obtain ⟨hsub, -, -, -, hv⟩ := hAB
    have hx : MaxImm.incl hsub ⟨x, hxA⟩ = (⟨x, hxB⟩ : B.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyA⟩ = (⟨y, hyB⟩ : B.carrier) :=
      Subtype.ext rfl
    rw [← hx, ← hy]
    exact (hv ⟨x, hxA⟩ ⟨y, hyA⟩).symm
  · obtain ⟨hsub, -, -, -, hv⟩ := hBA
    have hx : MaxImm.incl hsub ⟨x, hxB⟩ = (⟨x, hxA⟩ : A.carrier) :=
      Subtype.ext rfl
    have hy : MaxImm.incl hsub ⟨y, hyB⟩ = (⟨y, hyA⟩ : A.carrier) :=
      Subtype.ext rfl
    rw [← hx, ← hy]
    exact hv ⟨x, hxB⟩ ⟨y, hyB⟩

/-- Valuative comparison on the union. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainVle (hc : IsChain (· ≤ ·) c)
    (x y : chainCarrier (K := K) c) : Prop :=
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  (⟨x.1, hx⟩ : A.carrier) ≤ᵥ ⟨y.1, hy⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainVle_iff_of_mem (hc : IsChain (· ≤ ·) c)
    {A : MaxImm (K := K)} (hA : A ∈ c)
    (x y : chainCarrier (K := K) c)
    (hx : x.1 ∈ A.carrier) (hy : y.1 ∈ A.carrier) :
    chainVle hc x y ↔ (⟨x.1, hx⟩ : A.carrier) ≤ᵥ ⟨y.1, hy⟩ :=
  chain_vle_indep (chainMem₂_mem hc x.2 y.2) hA hc
    (chainMem₂_left hc x.2 y.2) (chainMem₂_right hc x.2 y.2) hx hy

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainVle_total (hc : IsChain (· ≤ ·) c)
    (x y : chainCarrier (K := K) c) :
    chainVle hc x y ∨ chainVle hc y x := by
  let A := chainMem₂ hc x.2 y.2
  have hx : x.1 ∈ A.carrier := chainMem₂_left hc x.2 y.2
  have hy : y.1 ∈ A.carrier := chainMem₂_right hc x.2 y.2
  have hA : A ∈ c := chainMem₂_mem hc x.2 y.2
  rcases ValuativeRel.vle_total (⟨x.1, hx⟩ : A.carrier) ⟨y.1, hy⟩ with h | h
  · exact Or.inl ((chainVle_iff_of_mem hc hA x y hx hy).mpr h)
  · exact Or.inr ((chainVle_iff_of_mem hc hA y x hy hx).mpr h)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainVle_trans (hc : IsChain (· ≤ ·) c)
    {x y z : chainCarrier (K := K) c}
    (hxy : chainVle hc x y) (hyz : chainVle hc y z) :
    chainVle hc x z := by
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hxy' := (chainVle_iff_of_mem hc hA x y hx hy).mp hxy
  have hyz' := (chainVle_iff_of_mem hc hA y z hy hz).mp hyz
  exact (chainVle_iff_of_mem hc hA x z hx hz).mpr
    (ValuativeRel.vle_trans hxy' hyz')

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainVle_add (hc : IsChain (· ≤ ·) c)
    {x y z : chainCarrier (K := K) c}
    (hxz : chainVle hc x z) (hyz : chainVle hc y z) :
    chainVle hc (chainAdd hc x y) z := by
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hxy : (chainAdd hc x y).1 ∈ A.carrier := by
    rw [chainAdd_eq_of_mem hc hA x y hx hy]
    exact (⟨x.1, hx⟩ + ⟨y.1, hy⟩ : A.carrier).2
  have hxz' := (chainVle_iff_of_mem hc hA x z hx hz).mp hxz
  have hyz' := (chainVle_iff_of_mem hc hA y z hy hz).mp hyz
  have hsum := ValuativeRel.vle_add hxz' hyz'
  refine (chainVle_iff_of_mem hc hA (chainAdd hc x y) z hxy hz).mpr ?_
  have : (⟨(chainAdd hc x y).1, hxy⟩ : A.carrier) =
      ⟨x.1, hx⟩ + ⟨y.1, hy⟩ :=
    Subtype.ext (chainAdd_eq_of_mem hc hA x y hx hy)
  rwa [this]

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_mul_vle_left (hc : IsChain (· ≤ ·) c)
    {x y : chainCarrier (K := K) c} (hxy : chainVle hc x y)
    (z : chainCarrier (K := K) c) :
    chainVle hc (chainMul hc x z) (chainMul hc y z) := by
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have hxz : (chainMul hc x z).1 ∈ A.carrier := by
    rw [chainMul_eq_of_mem hc hA x z hx hz]
    exact (⟨x.1, hx⟩ * ⟨z.1, hz⟩ : A.carrier).2
  have hyz : (chainMul hc y z).1 ∈ A.carrier := by
    rw [chainMul_eq_of_mem hc hA y z hy hz]
    exact (⟨y.1, hy⟩ * ⟨z.1, hz⟩ : A.carrier).2
  have hxy' := (chainVle_iff_of_mem hc hA x y hx hy).mp hxy
  have hmul := ValuativeRel.mul_vle_mul_left hxy' ⟨z.1, hz⟩
  refine (chainVle_iff_of_mem hc hA _ _ hxz hyz).mpr ?_
  have hx' : (⟨(chainMul hc x z).1, hxz⟩ : A.carrier) =
      ⟨x.1, hx⟩ * ⟨z.1, hz⟩ :=
    Subtype.ext (chainMul_eq_of_mem hc hA x z hx hz)
  have hy' : (⟨(chainMul hc y z).1, hyz⟩ : A.carrier) =
      ⟨y.1, hy⟩ * ⟨z.1, hz⟩ :=
    Subtype.ext (chainMul_eq_of_mem hc hA y z hy hz)
  rwa [hx', hy']

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_vle_mul_cancel (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty)
    {x y z : chainCarrier (K := K) c}
    (hz0 : ¬ chainVle hc z (chainZero hne))
    (hmul : chainVle hc (chainMul hc x z) (chainMul hc y z)) :
    chainVle hc x y := by
  let A := chainMem₃ hc x.2 y.2 z.2
  have hx : x.1 ∈ A.carrier := chainMem₃_fst hc x.2 y.2 z.2
  have hy : y.1 ∈ A.carrier := chainMem₃_snd hc x.2 y.2 z.2
  have hz : z.1 ∈ A.carrier := chainMem₃_thd hc x.2 y.2 z.2
  have hA : A ∈ c := chainMem₃_mem hc x.2 y.2 z.2
  have h0 := chainZero_mem hc hne hA
  have hxz : (chainMul hc x z).1 ∈ A.carrier := by
    rw [chainMul_eq_of_mem hc hA x z hx hz]
    exact (⟨x.1, hx⟩ * ⟨z.1, hz⟩ : A.carrier).2
  have hyz : (chainMul hc y z).1 ∈ A.carrier := by
    rw [chainMul_eq_of_mem hc hA y z hy hz]
    exact (⟨y.1, hy⟩ * ⟨z.1, hz⟩ : A.carrier).2
  have hz0' : ¬ (⟨z.1, hz⟩ : A.carrier) ≤ᵥ (0 : A.carrier) := by
    intro h
    apply hz0
    refine (chainVle_iff_of_mem hc hA z (chainZero hne) hz h0).mpr ?_
    have : (⟨(chainZero hne).1, h0⟩ : A.carrier) = 0 :=
      Subtype.ext (chainZero_eq_of_mem hc hne hA)
    rwa [this]
  have hmul' := (chainVle_iff_of_mem hc hA _ _ hxz hyz).mp hmul
  have hx' : (⟨(chainMul hc x z).1, hxz⟩ : A.carrier) =
      ⟨x.1, hx⟩ * ⟨z.1, hz⟩ :=
    Subtype.ext (chainMul_eq_of_mem hc hA x z hx hz)
  have hy' : (⟨(chainMul hc y z).1, hyz⟩ : A.carrier) =
      ⟨y.1, hy⟩ * ⟨z.1, hz⟩ :=
    Subtype.ext (chainMul_eq_of_mem hc hA y z hy hz)
  rw [hx', hy'] at hmul'
  exact (chainVle_iff_of_mem hc hA x y hx hy).mpr
    (ValuativeRel.vle_mul_cancel hz0' hmul')

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainVle_refl (hc : IsChain (· ≤ ·) c)
    (x : chainCarrier (K := K) c) : chainVle hc x x := by
  obtain ⟨A, hA, hx⟩ := mem_chainCarrier.mp x.2
  exact (chainVle_iff_of_mem hc hA x x hx hx).mpr
    (ValuativeRel.vle_refl _)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_vle_mul_comm (hc : IsChain (· ≤ ·) c)
    (x y : chainCarrier (K := K) c) :
    chainVle hc (chainMul hc x y) (chainMul hc y x) := by
  rw [chainMul_comm hc x y]
  exact chainVle_refl hc _

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chain_not_vle_one_zero (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) :
    ¬ chainVle hc (chainOne hne) (chainZero hne) := by
  intro h
  have hN : c.Nonempty := hne
  obtain ⟨A, hA⟩ := hN
  have hN' : c.Nonempty := ⟨A, hA⟩
  have h0 := chainZero_mem hc hN' hA
  have h1 := chainOne_mem hc hN' hA
  have h' := (chainVle_iff_of_mem hc hA _ _ h1 h0).mp h
  have hz : (⟨(chainZero hN').1, h0⟩ : A.carrier) = 0 :=
    Subtype.ext (chainZero_eq_of_mem hc hN' hA)
  have ho : (⟨(chainOne hN').1, h1⟩ : A.carrier) = 1 :=
    Subtype.ext (chainOne_eq_of_mem hc hN' hA)
  rw [hz, ho] at h'
  exact ValuativeRel.not_vle_one_zero h'

/-- Valuative relation on a nonempty chain union. (Kuhlmann, Lemma 8.20) -/
@[reducible]
noncomputable def chainValuativeRel (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) :
    letI := chainField hc hne
    ValuativeRel (chainCarrier (K := K) c) :=
  letI := chainField hc hne
  { vle := chainVle hc
    vle_total := chainVle_total hc
    vle_trans := fun hxy hyz ↦ chainVle_trans hc hxy hyz
    vle_add := fun hxz hyz ↦ chainVle_add hc hxz hyz
    mul_vle_mul_left := fun h z ↦ chain_mul_vle_left hc h z
    vle_mul_cancel := fun hz h ↦ chain_vle_mul_cancel hc hne hz h
    not_vle_one_zero := chain_not_vle_one_zero hc hne
    vle_mul_comm := fun {_ _} ↦ chain_vle_mul_comm hc _ _ }

end ValuativeRel
