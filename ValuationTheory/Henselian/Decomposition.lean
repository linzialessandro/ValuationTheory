/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Conjugacy

/-!
# Decomposition-group criterion for uniqueness of valuation extensions

For a normal algebraic field extension `L/K` (of arbitrary degree), the Galois group
`L ≃ₐ[K] L` acts transitively on the valuation subrings of `L` lying over a valuation subring `A`
of `K`, and equivalently on `ValuativeRel.extensions K L` (Kuhlmann, Theorem 6.52). Since the
stabilizer of an extension is its decomposition subgroup `G^d(L/K, v)` (Kuhlmann, §7.1, (7.1) and
Remark 7.1), the extension is unique if and only if the decomposition subgroup of some (equivalently
every) extension equals `⊤`.

## Main results

* `ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top`,
  `ValuationSubring.subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top`,
  `ValuationSubring.subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top` :
  for normal `L/K`, `A.lyingOver L` is a subsingleton if and only if the decomposition subgroup
  equals `⊤` (for a given `B`, for all `B`, or for some `B`).
* `ValuativeRel.subsingleton_extensions_iff_decompositionSubgroup_eq_top`,
  `ValuativeRel.subsingleton_extensions_iff_forall_comap_eq`,
  `ValuativeRel.subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top`,
  `ValuativeRel.subsingleton_extensions_iff_exists_decompositionSubgroup_eq_top`,
  `ValuativeRel.subsingleton_extensions_iff_forall_mem_comap_eq` :
  the corresponding characterizations for `ValuativeRel.extensions K L`, including Kuhlmann's
  `G^d(L|K, v) = {σ ∈ Gal L|K | v ∘ σ = v}` formulation.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 (conjugacy of extensions),
  and §7.1, (7.1) and Remark 7.1 (decomposition group).
-/

@[expose] public section

open scoped Pointwise

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]

/-- For a normal extension `L/K` (of arbitrary degree) and `B` lying over `A`, `A` has a unique
extension to `L` if and only if the decomposition subgroup of `B` over `K` is the whole Galois
group `L ≃ₐ[K] L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_lyingOver_iff_decompositionSubgroup_eq_top {A : ValuationSubring K}
    {B : ValuationSubring L} (hB : B ∈ A.lyingOver L) :
    Subsingleton (A.lyingOver L) ↔ B.decompositionSubgroup K = ⊤ := by
  let b : A.lyingOver L := ⟨B, hB⟩
  rw [← stabilizer_lyingOver b, Subgroup.eq_top_iff']
  constructor
  · intro _ σ
    rw [MulAction.mem_stabilizer_iff]
    exact Subsingleton.elim _ _
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨σ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) b x
    obtain ⟨τ, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) b y
    rw [MulAction.mem_stabilizer_iff.mp (h σ), MulAction.mem_stabilizer_iff.mp (h τ)]

/-- For a normal extension `L/K`, `A` has a unique extension to `L` if and only if every valuation
subring of `L` lying over `A` has decomposition subgroup `⊤`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top (A : ValuationSubring K) :
    Subsingleton (A.lyingOver L) ↔ ∀ B ∈ A.lyingOver L, B.decompositionSubgroup K = ⊤ := by
  constructor
  · intro h B hB
    exact (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB).mp h
  · intro h
    obtain ⟨⟨B, hB⟩⟩ := (inferInstance : Nonempty (A.lyingOver L))
    exact (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB).mpr (h B hB)

/-- For a normal extension `L/K`, `A` has a unique extension to `L` if and only if some valuation
subring of `L` lying over `A` has decomposition subgroup `⊤`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top (A : ValuationSubring K) :
    Subsingleton (A.lyingOver L) ↔ ∃ B ∈ A.lyingOver L, B.decompositionSubgroup K = ⊤ := by
  constructor
  · intro h
    obtain ⟨⟨B, hB⟩⟩ := (inferInstance : Nonempty (A.lyingOver L))
    exact ⟨B, hB, (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB).mp h⟩
  · rintro ⟨B, hB, htop⟩
    exact (subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hB).mpr htop

end ValuationSubring

namespace ValuativeRel

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L] [ValuativeRel K]

/-- For a normal extension `L/K` (of arbitrary degree) carrying a `ValuativeExtension K L`, the
valuative relation on `K` extends uniquely to `L` if and only if the decomposition subgroup of
`(valuation L).valuationSubring` over `K` is `⊤`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_extensions_iff_decompositionSubgroup_eq_top [ValuativeRel L]
    [ValuativeExtension K L] :
    Subsingleton (extensions K L) ↔
      (valuation L).valuationSubring.decompositionSubgroup K = ⊤ := by
  rw [(extensionsEquivLyingOver K L).subsingleton_congr]
  have hmem : (valuation L).valuationSubring ∈ (valuation K).valuationSubring.lyingOver L :=
    (ValuativeExtension.iff_comap_valuationSubring_eq K L).mp inferInstance
  exact ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top hmem

/-- Kuhlmann's `G^d` characterization of uniqueness: for a normal extension `L/K` carrying a
`ValuativeExtension K L`, the extension is unique if and only if every `K`-automorphism of `L`
preserves the valuative relation (`v ∘ σ = v` up to equivalence)
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_extensions_iff_forall_comap_eq [w : ValuativeRel L]
    [ValuativeExtension K L] :
    Subsingleton (extensions K L) ↔
      ∀ σ : L ≃ₐ[K] L, ValuativeRel.comap (σ : L →+* L) = w := by
  rw [subsingleton_extensions_iff_decompositionSubgroup_eq_top, Subgroup.eq_top_iff']
  simp_rw [mem_decompositionSubgroup_iff]

/-- For a normal extension `L/K`, the valuative relation on `K` extends uniquely to `L` if and only
if every extension has decomposition subgroup `⊤`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top :
    Subsingleton (extensions K L) ↔
      ∀ w ∈ extensions K L, (valuationSubringEquiv L w).decompositionSubgroup K = ⊤ := by
  rw [(extensionsEquivLyingOver K L).subsingleton_congr,
    ValuationSubring.subsingleton_lyingOver_iff_forall_decompositionSubgroup_eq_top]
  constructor
  · intro h w hw
    exact h (valuationSubringEquiv L w) (mem_extensions_iff_mem_lyingOver.mp hw)
  · intro h B hB
    have hw : (valuationSubringEquiv L).symm B ∈ extensions K L := by
      rw [mem_extensions_iff_mem_lyingOver, Equiv.apply_symm_apply]
      exact hB
    simpa using h _ hw

/-- For a normal extension `L/K`, the valuative relation on `K` extends uniquely to `L` if and only
if some extension has decomposition subgroup `⊤`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_extensions_iff_exists_decompositionSubgroup_eq_top :
    Subsingleton (extensions K L) ↔
      ∃ w ∈ extensions K L, (valuationSubringEquiv L w).decompositionSubgroup K = ⊤ := by
  rw [(extensionsEquivLyingOver K L).subsingleton_congr,
    ValuationSubring.subsingleton_lyingOver_iff_exists_decompositionSubgroup_eq_top]
  constructor
  · rintro ⟨B, hB, htop⟩
    refine ⟨(valuationSubringEquiv L).symm B, ?_, by simpa using htop⟩
    rw [mem_extensions_iff_mem_lyingOver, Equiv.apply_symm_apply]
    exact hB
  · rintro ⟨w, hw, htop⟩
    exact ⟨valuationSubringEquiv L w, mem_extensions_iff_mem_lyingOver.mp hw, htop⟩

/-- For a normal extension `L/K`, the valuative relation on `K` extends uniquely to `L` if and only
if every extension is invariant under all `K`-automorphisms of `L`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 6.52 and §7.1, (7.1),
Remark 7.1). -/
theorem subsingleton_extensions_iff_forall_mem_comap_eq :
    Subsingleton (extensions K L) ↔
      ∀ w ∈ extensions K L, ∀ σ : L ≃ₐ[K] L, @ValuativeRel.comap L L _ _ w (σ : L →+* L) = w := by
  rw [subsingleton_extensions_iff_forall_decompositionSubgroup_eq_top]
  refine forall₂_congr fun w _ ↦ ?_
  let := w
  rw [valuationSubringEquiv_apply, Subgroup.eq_top_iff']
  simp_rw [mem_decompositionSubgroup_iff]

end ValuativeRel
