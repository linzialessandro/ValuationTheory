/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.Henselian.Decomposition

/-!
# Separating distinct extensions of a valuation

For distinct extension rings `B` and `C`, take `y` in `B` outside `C` and `z` in `C` outside `B`.
Then `y / z` lies in the maximal ideal of `B` and outside `C`. For a normal extension,
we can take `C` to be a conjugate of `B`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §6.6, Theorem 6.52
  (conjugacy) and Corollary 6.59 (incomparability).
-/

public section

namespace ValuationSubring

open scoped Pointwise

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B C : ValuationSubring L}

/-- Two distinct extensions admit an element in the maximal ideal of the first
valuation ring and outside the second valuation ring. -/
theorem exists_mem_nonunits_notMem_of_ne [Algebra.IsAlgebraic K L]
    (hB : B ∈ A.lyingOver L) (hC : C ∈ A.lyingOver L) (hne : B ≠ C) :
    ∃ x : L, x ∈ B.nonunits ∧ x ∉ C := by
  have h₁ : ¬ B ≤ C := fun h ↦ hne (eq_of_le_of_mem_lyingOver hB hC h)
  have h₂ : ¬ C ≤ B := fun h ↦ hne (eq_of_le_of_mem_lyingOver hC hB h).symm
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h₁
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp h₂
  have hy0 : y ≠ 0 := fun h ↦ hy' (h ▸ C.zero_mem)
  have hz0 : z ≠ 0 := fun h ↦ hz' (h ▸ B.zero_mem)
  refine ⟨y / z, B.mem_nonunits_iff_or.mpr (Or.inr ?_), ?_⟩
  · intro h
    rw [inv_div] at h
    exact hz' (div_mul_cancel₀ z hy0 ▸ B.mul_mem _ _ h hy)
  · intro h
    exact hy' (div_mul_cancel₀ y hz0 ▸ C.mul_mem _ _ h hz)

/-- In a normal extension, nonuniqueness is witnessed by a conjugate crossing the unit ball. -/
theorem not_subsingleton_lyingOver_iff_exists_conjugate_notMem [Normal K L]
    (hB : B ∈ A.lyingOver L) :
    ¬ Subsingleton (A.lyingOver L) ↔ ∃ (σ : Gal(L/K)) (x : L), x ∈ B.nonunits ∧ σ x ∉ B := by
  rw [subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB, Subgroup.eq_top_iff']
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := not_forall.mp h
    obtain ⟨x, hx, hx'⟩ := exists_mem_nonunits_notMem_of_ne hB (smul_mem_lyingOver σ hB)
      (fun he ↦ hσ (MulAction.mem_stabilizer_iff.mpr he.symm))
    exact ⟨σ⁻¹, x, hx, fun hm ↦ hx' (mem_pointwise_smul_iff_inv_smul_mem.mpr hm)⟩
  · rintro ⟨σ, x, hx, hout⟩ h
    have he : σ • B = B := MulAction.mem_stabilizer_iff.mp (h σ)
    apply hout
    have hm : σ • x ∈ σ • B := smul_mem_pointwise_smul_iff.mpr (B.nonunits_subset hx)
    rwa [he] at hm

end ValuationSubring
