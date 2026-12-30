/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_49Helpers
public import ValuationTheory.Henselian.Immediate
public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Completions of dense immediate extensions

If `K` is dense in a complete immediate extension `L`, then `Completion K` is
isomorphic to `L` by a valuation-preserving isomorphism. This is used in
Kuhlmann, §14.14, Theorem 14.49.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Theorem 14.49.
-/

@[expose] public section

noncomputable section

open Filter UniformSpace
open scoped Topology ValuativeRel

universe u

namespace ValuativeRel

/-- The valuative uniformity on a field is T0
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma t0Space_of_valuativeUniformSpace (K : Type u) [Field K] [ValuativeRel K] :
    letI := valuativeUniformSpace K
    T0Space K := by
  let := valuativeUniformSpace K
  infer_instance

/-- If `K` is dense in an immediate extension `L`, then `K → L` has dense range
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma denseRange_algebraMap_of_isDenseIn {K L : Type u} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (himm : ValuativeExtension.IsImmediate K L) (hdense : IsDenseIn K L) :
    letI := valuativeUniformSpace L
    DenseRange (algebraMap K L) := by
  let := valuativeUniformSpace L
  refine denseRange_iff_closure_range.mpr (Set.eq_univ_of_forall fun y ↦ ?_)
  rw [mem_closure_iff_nhds]
  intro t ht
  obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.mp ht
  obtain ⟨δ, hδ⟩ := himm.1 (γ : ValueGroupWithZero L)
  have hδ0 : δ ≠ 0 := by
    intro h0
    have : (γ : ValueGroupWithZero L) = 0 := by rw [← hδ, h0, map_zero]
    exact γ.ne_zero this
  obtain ⟨c, hc⟩ := hdense y (Units.mk0 δ hδ0)
  refine ⟨algebraMap K L c, hγ ?_, ⟨c, rfl⟩⟩
  have : valuation L (algebraMap K L c - y) < γ := by
    rw [Valuation.map_sub_swap, ← hδ]
    exact hc
  exact this

/-- The algebra map of an immediate extension is a uniform inducing map
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma isUniformInducing_algebraMap_of_isImmediate {K L : Type u} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (himm : ValuativeExtension.IsImmediate K L) :
    letI := valuativeUniformSpace K
    letI := valuativeUniformSpace L
    IsUniformInducing (algebraMap K L) := by
  let := valuativeUniformSpace K
  let := valuativeUniformSpace L
  have hnhds : Filter.comap (algebraMap K L) (𝓝 (0 : L)) = 𝓝 (0 : K) := by
    refine le_antisymm ?_ ?_
    · refine (IsValuativeTopology.hasBasis_nhds_zero K).ge_iff.mpr fun δ _ ↦ ?_
      have hγ0 : ValuativeExtension.mapValueGroupWithZero K L
          (δ : ValueGroupWithZero K) ≠ 0 :=
        by
          rw [← map_zero (ValuativeExtension.mapValueGroupWithZero K L)]
          exact (ValuativeExtension.mapValueGroupWithZero_strictMono
            (A := K) (B := L)).injective.ne δ.ne_zero
      refine Filter.mem_comap.mpr
        ⟨{ y : L | valuation L y < Units.mk0 _ hγ0 },
          (IsValuativeTopology.hasBasis_nhds_zero L).mem_of_mem trivial, ?_⟩
      intro x hx
      have hx' : valuation L (algebraMap K L x) <
          ValuativeExtension.mapValueGroupWithZero K L
            (δ : ValueGroupWithZero K) := hx
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation] at hx'
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono
        (A := K) (B := L)).lt_iff_lt.mp hx'
    · intro s hs
      obtain ⟨t, ht, hts⟩ := Filter.mem_comap.mp hs
      obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.mp ht
      obtain ⟨δ, hδ⟩ := himm.1 (γ : ValueGroupWithZero L)
      have hδ0 : δ ≠ 0 := by
        intro h0
        have : (γ : ValueGroupWithZero L) = 0 := by rw [← hδ, h0, map_zero]
        exact γ.ne_zero this
      refine mem_of_superset
        ((IsValuativeTopology.hasBasis_nhds_zero K).mem_of_mem
          (i := Units.mk0 δ hδ0) trivial) ?_
      intro x hx
      refine hts (hγ ?_)
      have : valuation L (algebraMap K L x) < γ := by
        rw [← ValuativeExtension.mapValueGroupWithZero_valuation, ← hδ]
        exact (ValuativeExtension.mapValueGroupWithZero_strictMono
          (A := K) (B := L)).lt_iff_lt.mpr hx
      simpa using this
  refine ⟨?_⟩
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, ← hnhds,
    Filter.comap_comap, Filter.comap_comap]
  congr 1
  ext p
  simp [map_sub]


/-- If `K` is dense in a complete immediate extension `L`, then `Completion K ≃ L`
with the valuation preserved (Kuhlmann, §14.14). -/
theorem exists_completion_ringEquiv_of_isDenseIn_of_completeSpace
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    (himm : ValuativeExtension.IsImmediate K L)
    (hdense : IsDenseIn K L)
    (hcomp : letI := valuativeUniformSpace L; CompleteSpace L) :
    ∃ e : Completion K ≃+* L,
      (∀ x : K, e (x : Completion K) = algebraMap K L x) ∧
        ∀ x y : Completion K, (x ≤ᵥ y ↔ e x ≤ᵥ e y) := by
  let := valuativeUniformSpace K
  let := valuativeUniformSpace L
  have := valuativeIsUniformAddGroup K
  have := valuativeIsUniformAddGroup L
  have : CompleteSpace L := hcomp
  have : T0Space L := t0Space_of_valuativeUniformSpace L
  have hind := isUniformInducing_algebraMap_of_isImmediate himm
  have hcont : Continuous (algebraMap K L) := hind.uniformContinuous.continuous
  let f : Completion K →+* L := Completion.extensionHom (algebraMap K L) hcont
  have hf_coe (x : K) : f (x : Completion K) = algebraMap K L x :=
    Completion.extensionHom_coe (algebraMap K L) hcont x
  have hf_ind : IsUniformInducing f := Completion.isUniformInducing_extension hind
  have hsurj : Function.Surjective f := by
    have hclosed : IsClosed (Set.range f) := hf_ind.isComplete_range.isClosed
    have hdenseK : DenseRange (algebraMap K L) :=
      denseRange_algebraMap_of_isDenseIn himm hdense
    have hrange : Set.range (algebraMap K L) ⊆ Set.range f := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : Completion K), hf_coe x⟩
    have hdenseR : Dense (Set.range f) := hdenseK.mono hrange
    exact Set.range_eq_univ.mp (hclosed.closure_eq ▸ hdenseR.closure_eq)
  have hinj : Function.Injective f := f.injective
  let e : Completion K ≃+* L := RingEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hval (z : Completion K) {c : K}
      (hc : valuation (Completion K) z =
        valuation (Completion K) (c : Completion K)) :
      valuation L (e z) = valuation L (algebraMap K L c) := by
    by_cases hz : z = 0
    · have : T0Space K := t0Space_of_valuativeUniformSpace K
      have hc0 : c = 0 :=
        UniformSpace.Completion.coe_injective (α := K) <|
          (valuation (Completion K)).zero_iff.mp (by rw [← hc, hz, map_zero])
      simp [hz, hc0]
    · have hc0 : c ≠ 0 := by
        intro h0
        exact hz ((valuation (Completion K)).zero_iff.mp (by
          rw [hc, h0, Completion.coe_zero, map_zero]))
      have hmapc0 : algebraMap K L c ≠ 0 :=
        (map_ne_zero (algebraMap K L)).mpr hc0
      have hnhdsL :
          { t : L | valuation L (t - f z) < valuation L (algebraMap K L c) } ∈
            𝓝 (f z) :=
        IsValuativeTopology.mem_nhds_iff'.mpr
          ⟨Units.mk0 _ ((valuation L).ne_zero_iff.mpr hmapc0), Set.Subset.rfl⟩
      have hnhdsC :
          f ⁻¹' { t : L | valuation L (t - f z) <
            valuation L (algebraMap K L c) } ∈ 𝓝 z :=
        (Completion.continuous_extension.tendsto z).eventually hnhdsL
      obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff'.mp hnhdsC
      obtain ⟨δ, hδ⟩ := mapValueGroupWithZero_completion_surjective K
        (γ : ValueGroupWithZero (Completion K))
      have hδ0 : δ ≠ 0 := by
        intro h0
        have : (γ : ValueGroupWithZero (Completion K)) = 0 := by
          rw [← hδ, h0, map_zero]
        exact γ.ne_zero this
      obtain ⟨d, hd⟩ := valuation_surjective (K := K) δ
      have hd0 : d ≠ 0 := (valuation K).ne_zero_iff.mp (hd ▸ hδ0)
      have hvc0 : valuation K c ≠ 0 := (valuation K).ne_zero_iff.mpr hc0
      have hvd0 : valuation K d ≠ 0 := (valuation K).ne_zero_iff.mpr hd0
      let ρ : (ValueGroupWithZero K)ˣ :=
        Units.mk0 (min (valuation K d) (valuation K c))
          (by
            intro h0
            rcases min_eq_iff.mp h0 with h | h
            · exact hvd0 h.1
            · exact hvc0 h.1)
      obtain ⟨k, hk⟩ := exists_coe_sub_lt z ρ
      have hzkγ : valuation (Completion K) (z - (k : Completion K)) < γ := by
        have hρle : ValuativeExtension.mapValueGroupWithZero K (Completion K)
            (ρ : ValueGroupWithZero K) ≤ γ := by
          have hmin : (ρ : ValueGroupWithZero K) ≤ δ := by
            change min (valuation K d) (valuation K c) ≤ δ
            exact (min_le_left _ _).trans_eq hd
          have := (ValuativeExtension.mapValueGroupWithZero_strictMono
            (A := K) (B := Completion K)).le_iff_le.mpr hmin
          rwa [hδ] at this
        exact hk.trans_le hρle
      have hzkz : valuation (Completion K) (z - (k : Completion K)) <
          valuation (Completion K) z := by
        have hρle : (ρ : ValueGroupWithZero K) ≤ valuation K c := by
          change min (valuation K d) (valuation K c) ≤ valuation K c
          exact min_le_right _ _
        have hmap := (ValuativeExtension.mapValueGroupWithZero_strictMono
          (A := K) (B := Completion K)).le_iff_le.mpr hρle
        rw [hc, valuation_completion_coe]
        exact hk.trans_le hmap
      have hclose : valuation L (f (k : Completion K) - f z) <
          valuation L (algebraMap K L c) :=
        hγ (by simpa [Valuation.map_sub_swap] using hzkγ)
      have hkval : valuation (Completion K) (k : Completion K) =
          valuation (Completion K) z := by
        have hlt : valuation (Completion K) ((k : Completion K) - z) <
            valuation (Completion K) z := by
          rwa [Valuation.map_sub_swap]
        rw [show (k : Completion K) = z + ((k : Completion K) - z) by ring]
        exact Valuation.map_add_eq_of_lt_left (valuation (Completion K)) hlt
      have hkc : valuation L (algebraMap K L k) =
          valuation L (algebraMap K L c) := by
        have : valuation (Completion K) (k : Completion K) =
            valuation (Completion K) (c : Completion K) := hkval.trans hc
        rw [valuation_completion_coe, valuation_completion_coe] at this
        have hk' : valuation K k = valuation K c :=
          (ValuativeExtension.mapValueGroupWithZero_strictMono
            (A := K) (B := Completion K)).injective this
        rw [← ValuativeExtension.mapValueGroupWithZero_valuation,
          ← ValuativeExtension.mapValueGroupWithZero_valuation, hk']
      have hfk : valuation L (f z) = valuation L (algebraMap K L k) := by
        have hlt : valuation L (f z - f (k : Completion K)) <
            valuation L (f (k : Completion K)) := by
          rw [hf_coe] at hclose ⊢
          rwa [hkc, Valuation.map_sub_swap]
        have hadd : valuation L (f (k : Completion K) +
            (f z - f (k : Completion K))) =
            valuation L (f (k : Completion K)) :=
          Valuation.map_add_eq_of_lt_left (valuation L) hlt
        simpa [hf_coe] using hadd
      rw [show e z = f z from rfl, hfk, hkc]
  have hcmp (z : Completion K) :
      ∃ c : K, valuation (Completion K) z =
        valuation (Completion K) (c : Completion K) := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨c, -, hc⟩ := exists_coe_valuation_eq hz
      exact ⟨c, hc.trans (valuation_completion_coe c).symm⟩
  refine ⟨e, hf_coe, fun x y ↦ ?_⟩
  constructor
  · intro hxy
    obtain ⟨cx, hcx⟩ := hcmp x
    obtain ⟨cy, hcy⟩ := hcmp y
    have hle : valuation (Completion K) x ≤ valuation (Completion K) y :=
      (valuation (Completion K)).vle_iff_le.mp hxy
    refine (valuation L).vle_iff_le.mpr ?_
    rw [hval x hcx, hval y hcy, ← ValuativeExtension.mapValueGroupWithZero_valuation,
      ← ValuativeExtension.mapValueGroupWithZero_valuation]
    refine (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K) (B := L)).le_iff_le.mpr ?_
    rw [hcx, hcy, valuation_completion_coe, valuation_completion_coe] at hle
    exact (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K) (B := Completion K)).le_iff_le.mp hle
  · intro hxy
    obtain ⟨cx, hcx⟩ := hcmp x
    obtain ⟨cy, hcy⟩ := hcmp y
    have hle : valuation L (e x) ≤ valuation L (e y) :=
      (valuation L).vle_iff_le.mp hxy
    refine (valuation (Completion K)).vle_iff_le.mpr ?_
    rw [hcx, hcy, valuation_completion_coe, valuation_completion_coe]
    refine (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K) (B := Completion K)).le_iff_le.mpr ?_
    rw [hval x hcx, hval y hcy, ← ValuativeExtension.mapValueGroupWithZero_valuation,
      ← ValuativeExtension.mapValueGroupWithZero_valuation] at hle
    exact (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K) (B := L)).le_iff_le.mp hle

end ValuativeRel

end
