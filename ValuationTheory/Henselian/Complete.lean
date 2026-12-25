/-
Copyright (c) 2026 Demetrios Chiuratto Agourakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Demetrios Chiuratto Agourakis
-/
module

public import ValuationTheory.Henselian.Defs
public import Mathlib.RingTheory.AdicCompletion.Topology

/-!
# Henselianity of complete discretely valued fields

The powers of the maximal ideal form a neighborhood basis in the valuation ring.
Completeness of the field therefore gives adic completeness of the ring. The argument
also covers the trivial valuation, whose maximal ideal is zero.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Theorem 9.6,
  henselianity of complete rank-one fields (the discrete case here).
-/

public section

open Filter
open scoped Topology

namespace ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [IsDiscrete K]

private theorem mem_maximalIdeal_pow_iff (x : 𝒪[K]) (n : ℕ) :
    x ∈ 𝓂[K] ^ n ↔ valuation K (x : K) ≤ uniformizer K ^ n := by
  obtain ⟨a, ha⟩ := valuation_surjective (K := K) (uniformizer K)
  let π : 𝒪[K] := ⟨a, ha.trans_le uniformizer_lt_one.le⟩
  have hπ : valuation K (π : K) = uniformizer K := ha
  have hspan : 𝓂[K] = Ideal.span {π} := by
    ext y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one, ← le_uniformizer_iff,
      Ideal.mem_span_singleton, (Valuation.integer.integers (valuation K)).dvd_iff_le]
    change _ ↔ valuation K (y : K) ≤ valuation K (π : K)
    rw [hπ]
  rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    (Valuation.integer.integers (valuation K)).dvd_iff_le]
  change valuation K (x : K) ≤ valuation K ((π : K) ^ n) ↔ _
  rw [map_pow, hπ]

/-- For a discrete valuation of rank at most one, the topology of the valuation ring
is adic for its maximal ideal. -/
theorem isAdic_maximalIdeal (K : Type*) [Field K] [ValuativeRel K] [IsDiscrete K]
    [IsRankLeOne K] [TopologicalSpace K] [IsValuativeTopology K] : IsAdic 𝓂[K] := by
  have hb : (𝓝 (0 : 𝒪[K])).HasBasis (fun _ : (ValueGroupWithZero K)ˣ ↦ True)
      (fun γ ↦ {x : 𝒪[K] | valuation K (x : K) < γ}) := by
    rw [nhds_subtype_eq_comap]
    exact (IsValuativeTopology.hasBasis_nhds_zero K).comap _
  rw [isAdic_iff]
  constructor
  · intro n
    apply (𝓂[K] ^ n).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    apply hb.mem_iff.mpr
    by_cases hπ : uniformizer K = 0
    · refine ⟨1, trivial, fun x hx ↦ (mem_maximalIdeal_pow_iff x n).mpr ?_⟩
      have hx' := le_uniformizer_iff.mpr (show valuation K (x : K) < 1 from hx)
      exact (hπ ▸ hx').trans zero_le
    · exact ⟨Units.mk0 _ (pow_ne_zero n hπ), trivial, fun x hx ↦
        (mem_maximalIdeal_pow_iff x n).mpr (le_of_lt hx)⟩
  · intro s hs
    obtain ⟨γ, -, hγ⟩ := hb.mem_iff.mp hs
    suffices ∃ n : ℕ, uniformizer K ^ n < γ.val by
      obtain ⟨n, hn⟩ := this
      exact ⟨n, fun x hx ↦ hγ (((mem_maximalIdeal_pow_iff x n).mp hx).trans_lt hn)⟩
    by_cases hπ : uniformizer K = 0
    · exact ⟨1, by simp [hπ]⟩
    · let π := Units.mk0 _ hπ
      have hlt : π < 1 := uniformizer_lt_one (R := K)
      obtain ⟨n, hn⟩ := exists_pow_lt hlt γ
      exact ⟨n, show (π ^ n).val < γ.val from hn⟩

/-- A complete discretely valued field of rank at most one is henselian
(Kuhlmann, Theorem 9.6, discrete case). -/
theorem IsHenselian.of_completeSpace_of_isDiscrete (K : Type*) [Field K] [ValuativeRel K]
    [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K] [CompleteSpace K]
    [IsDiscrete K] [IsRankLeOne K] : IsHenselian K := by
  have : IsUniformAddGroup 𝒪[K] := .comap (𝒪[K].subtype)
  have : CompleteSpace 𝒪[K] := (Valuation.isClosed_integer (v := valuation K)).completeSpace_coe
  have : IsAdicComplete 𝓂[K] 𝒪[K] :=
    (isAdic_maximalIdeal K).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩
  exact ⟨HenselianLocalRing.of_henselianRing _⟩

end ValuativeRel
