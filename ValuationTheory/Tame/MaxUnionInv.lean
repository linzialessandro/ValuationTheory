/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxUnionRing
public import Mathlib.Algebra.Field.Defs

/-!
# Inverses and field structure on a chain union

Inversion is computed in any chain member containing the element.
The resulting structure is a field.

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

/-- Inverse on the union, computed in a member containing the element. (Kuhlmann, Lemma 8.20) -/
noncomputable def chainInv
    (x : chainCarrier (K := K) c) : chainCarrier (K := K) c :=
  let A := chainMem (c := c) x.2
  have hx : x.1 ∈ A.carrier := chainMem_carrier x.2
  ⟨(((⟨x.1, hx⟩ : A.carrier)⁻¹ : A.carrier) : MaxAmbient K),
    mem_chainCarrier.mpr
      ⟨A, chainMem_mem x.2, ((⟨x.1, hx⟩ : A.carrier)⁻¹).2⟩⟩

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma MaxImm.incl_injective {A B : MaxImm (K := K)}
    {h : A.carrier ⊆ B.carrier} :
    Function.Injective (MaxImm.incl h) :=
  fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : B.carrier ↦ z.1) hxy)

/-- Helper for Kuhlmann Lemma 8.20. -/
lemma chainInv_eq_of_mem (hc : IsChain (· ≤ ·) c)
    {A : MaxImm (K := K)} (hA : A ∈ c)
    (x : chainCarrier (K := K) c) (hx : x.1 ∈ A.carrier) :
    (chainInv x).1 =
      (((⟨x.1, hx⟩ : A.carrier)⁻¹ : A.carrier) : MaxAmbient K) := by
  let B := chainMem (c := c) x.2
  have hxB : x.1 ∈ B.carrier := chainMem_carrier x.2
  have hB : B ∈ c := chainMem_mem x.2
  change ((((⟨x.1, hxB⟩ : B.carrier)⁻¹ : B.carrier) : MaxAmbient K) =
    (((⟨x.1, hx⟩ : A.carrier)⁻¹ : A.carrier) : MaxAmbient K))
  rcases IsChain.total hc hB hA with hBA | hAB
  · obtain ⟨hsub, -, hmul, halg, -⟩ := hBA
    have hxincl : MaxImm.incl hsub ⟨x.1, hxB⟩ =
        (⟨x.1, hx⟩ : A.carrier) := Subtype.ext rfl
    have h0 : MaxImm.incl hsub (0 : B.carrier) = (0 : A.carrier) := by
      rw [← map_zero (algebraMap K B.carrier), halg, map_zero]
    have h1 : MaxImm.incl hsub (1 : B.carrier) = (1 : A.carrier) := by
      rw [← map_one (algebraMap K B.carrier), halg, map_one]
    have hinv :
        MaxImm.incl hsub ((⟨x.1, hxB⟩ : B.carrier)⁻¹) =
          (⟨x.1, hx⟩ : A.carrier)⁻¹ := by
      by_cases hx0 : (⟨x.1, hxB⟩ : B.carrier) = 0
      · have hxA0 : (⟨x.1, hx⟩ : A.carrier) = 0 := by
          rw [← hxincl, hx0, h0]
        rw [hx0, inv_zero, hxA0, inv_zero, h0]
      · have hxA0 : (⟨x.1, hx⟩ : A.carrier) ≠ 0 := by
          intro h
          exact hx0 (MaxImm.incl_injective
            (hxincl.trans (h.trans h0.symm)))
        apply mul_left_cancel₀ hxA0
        have hmul' := hmul (⟨x.1, hxB⟩ : B.carrier)
          ((⟨x.1, hxB⟩ : B.carrier)⁻¹)
        calc (⟨x.1, hx⟩ : A.carrier) *
              MaxImm.incl hsub ((⟨x.1, hxB⟩ : B.carrier)⁻¹)
            = MaxImm.incl hsub ⟨x.1, hxB⟩ *
                MaxImm.incl hsub
                  ((⟨x.1, hxB⟩ : B.carrier)⁻¹) := by
              rw [hxincl]
          _ = MaxImm.incl hsub
                (⟨x.1, hxB⟩ * (⟨x.1, hxB⟩ : B.carrier)⁻¹) :=
              hmul'.symm
          _ = MaxImm.incl hsub 1 := by
              rw [mul_inv_cancel₀ hx0]
          _ = 1 := h1
          _ = (⟨x.1, hx⟩ : A.carrier) *
                (⟨x.1, hx⟩ : A.carrier)⁻¹ :=
              (mul_inv_cancel₀ hxA0).symm
    exact congrArg Subtype.val hinv
  · obtain ⟨hsub, -, hmul, halg, -⟩ := hAB
    have hxincl : MaxImm.incl hsub ⟨x.1, hx⟩ =
        (⟨x.1, hxB⟩ : B.carrier) := Subtype.ext rfl
    have h0 : MaxImm.incl hsub (0 : A.carrier) = (0 : B.carrier) := by
      rw [← map_zero (algebraMap K A.carrier), halg, map_zero]
    have h1 : MaxImm.incl hsub (1 : A.carrier) = (1 : B.carrier) := by
      rw [← map_one (algebraMap K A.carrier), halg, map_one]
    have hinv :
        MaxImm.incl hsub ((⟨x.1, hx⟩ : A.carrier)⁻¹) =
          (⟨x.1, hxB⟩ : B.carrier)⁻¹ := by
      by_cases hx0 : (⟨x.1, hx⟩ : A.carrier) = 0
      · have hxB0 : (⟨x.1, hxB⟩ : B.carrier) = 0 := by
          rw [← hxincl, hx0, h0]
        rw [hx0, inv_zero, hxB0, inv_zero, h0]
      · have hxB0 : (⟨x.1, hxB⟩ : B.carrier) ≠ 0 := by
          intro h
          exact hx0 (MaxImm.incl_injective
            (hxincl.trans (h.trans h0.symm)))
        apply mul_left_cancel₀ hxB0
        have hmul' := hmul (⟨x.1, hx⟩ : A.carrier)
          ((⟨x.1, hx⟩ : A.carrier)⁻¹)
        calc (⟨x.1, hxB⟩ : B.carrier) *
              MaxImm.incl hsub ((⟨x.1, hx⟩ : A.carrier)⁻¹)
            = MaxImm.incl hsub ⟨x.1, hx⟩ *
                MaxImm.incl hsub
                  ((⟨x.1, hx⟩ : A.carrier)⁻¹) := by
              rw [hxincl]
          _ = MaxImm.incl hsub
                (⟨x.1, hx⟩ * (⟨x.1, hx⟩ : A.carrier)⁻¹) :=
              hmul'.symm
          _ = MaxImm.incl hsub 1 := by
              rw [mul_inv_cancel₀ hx0]
          _ = 1 := h1
          _ = (⟨x.1, hxB⟩ : B.carrier) *
                (⟨x.1, hxB⟩ : B.carrier)⁻¹ :=
              (mul_inv_cancel₀ hxB0).symm
    exact (congrArg Subtype.val hinv).symm

end ValuativeRel
