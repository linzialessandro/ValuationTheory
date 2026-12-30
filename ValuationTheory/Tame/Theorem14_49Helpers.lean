/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaximalSphericallyComplete
public import ValuationTheory.Tame.CompletionBasic
public import ValuationTheory.Tame.ComposedValuation
public import ValuationTheory.Henselian.HenselianPart
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Helpers for Kuhlmann's Theorem 14.49

This file provides:
1. Maximality of a coarsening of a maximal valuation, by composing with the residue
   valuation (`IsMaximalField.of_isCoarsening`).
2. Completeness of a maximal valued field (`completeSpace_of_isMaximalField`).
3. Equality of the valuative uniformities of a valuation and a nontrivial coarsening
   (`uniformSpace_eq_of_isCoarsening_of_not_isTrivial`), hence transfer of completeness.

Throughout, `v.IsCoarsening w` means that `w` is coarser than `v`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Theorem 14.49.
-/

@[expose] public section

noncomputable section

open Filter Set UniformSpace
open scoped Topology Uniformity ValuativeRel

universe u

namespace ValuativeRel

/-! ### Residue valuations of a coarsening -/

/-- Membership in the residue valuation ring of a coarsening is membership in `𝒪[K]`
for the original valuation (Kuhlmann, §14.14, Theorem 14.49). -/
lemma mem_residueValuationSubringOfIsCoarsening_iff {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) (x : letI := w; 𝒪[K]) :
    (letI := w; IsLocalRing.residue 𝒪[K] x ∈ residueValuationSubringOfIsCoarsening v w) ↔
      (letI := v; x.1 ∈ 𝒪[K]) := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hsub_w : (letI := w; valuation K (x.1 - y.1) < 1) := by
    let := w
    exact (mem_maximalIdeal_iff_valuation_lt_one (x - y)).mp
      ((IsLocalRing.residue_eq_zero_iff (x - y)).mp (by rw [map_sub, hyx, sub_self]))
  have hsub_v : (letI := v; valuation K (x.1 - y.1) < 1) := by
    let := v
    rw [← map_one (valuation K)]
    exact valuation_lt_of_coarsening_lt h (by let := w; rwa [map_one])
  let := v
  exact (show y.1 + (x.1 - y.1) = x.1 by ring) ▸
    𝒪[K].add_mem hy (mem_integer_iff_valuation_le_one.mpr hsub_v.le)

/-- The composition of a coarsening `w` of `v` with the residue valuation induced by `v`
recovers `v` (Kuhlmann, §14.14). -/
theorem composeValuativeRel_residueValuativeRelOfIsCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (h : v.IsCoarsening w) :
    composeValuativeRel w (residueValuativeRelOfIsCoarsening v w h) = v := by
  refine isCoarsening_antisymm ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
    ((isCoarsening_iff_vle_one _ _).mpr fun x hx ↦ ?_)
  · obtain ⟨hxw, hres⟩ := (composeValuativeRel_vle_one_iff w _ x).mp hx
    exact (mem_integer_iff_vle_one v x).mp
      ((mem_residueValuationSubringOfIsCoarsening_iff h ⟨x, hxw⟩).mp
        ((mem_integer_ofValuationSubring_iff _ _).mp hres))
  · have hxv : (letI := v; x ∈ 𝒪[K]) := (mem_integer_iff_vle_one v x).mpr hx
    have hxw : (letI := w; x ∈ 𝒪[K]) := (isCoarsening_iff_integer_le v w).mp h hxv
    exact (composeValuativeRel_vle_one_iff w _ x).mpr
      ⟨hxw, (mem_integer_ofValuationSubring_iff _ _).mpr ⟨⟨x, hxw⟩, hxv, rfl⟩⟩

/-! ### Maximality descends to a coarsening -/

/-- Transport of a residue valuation along a residue-field isomorphism
(Kuhlmann, §14.14, Theorem 14.49). -/
@[instance_reducible]
def comapResidueValuativeRel {K L : Type u} [Field K] [Field L]
    {wK : ValuativeRel K} {wL : ValuativeRel L}
    (e : (letI := wK; 𝓀[K]) ≃+* (letI := wL; 𝓀[L]))
    (rK : letI := wK; ValuativeRel 𝓀[K]) : letI := wL; ValuativeRel 𝓀[L] :=
  letI := wK; letI := wL; letI := rK
  ValuativeRel.comap e.symm.toRingHom

/-- An immediate extension of a coarsening lifts to a refinement of the original valuation
by transporting the residue valuation (Kuhlmann, §14.14). -/
theorem exists_refinement_of_isImmediate_coarsening
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {v : ValuativeRel K} {w : ValuativeRel K} {wL : ValuativeRel L}
    (hvw : v.IsCoarsening w)
    (hwL : letI := w; letI := wL; ValuativeExtension K L)
    (himm : letI := w; letI := wL; ValuativeExtension.IsImmediate K L) :
    ∃ vL : ValuativeRel L, vL.IsCoarsening wL ∧
      (letI := v; letI := vL; ValuativeExtension K L) := by
  let rK := residueValuativeRelOfIsCoarsening v w hvw
  let := w; let := wL
  have : ValuativeExtension K L := hwL
  have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[L]) := himm.2
  let e : 𝓀[K] ≃+* 𝓀[L] :=
    RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[L])
      ⟨(algebraMap 𝓀[K] 𝓀[L]).injective, hsurj⟩
  let rL := comapResidueValuativeRel (wK := w) (wL := wL) e rK
  have hres : letI := rK; letI := rL; ValuativeExtension 𝓀[K] 𝓀[L] := by
    let := rK; let := rL
    refine ⟨fun a b ↦ ?_⟩
    rw [ValuativeRel.comap_vle_iff]
    have he (x : 𝓀[K]) : e.symm.toRingHom (algebraMap 𝓀[K] 𝓀[L] x) = x :=
      e.symm_apply_apply x
    rw [he a, he b]
  let vL := composeValuativeRel wL rL
  refine ⟨vL, isCoarsening_composeValuativeRel wL rL, ?_⟩
  have hv_eq : composeValuativeRel w rK = v :=
    composeValuativeRel_residueValuativeRelOfIsCoarsening hvw
  have hcomp : letI := composeValuativeRel w rK; letI := vL
      ValuativeExtension K L :=
    valuativeExtension_composeValuativeRel (vK := w) (vL := wL) rK rL hres
  rwa [hv_eq] at hcomp

/-- **Maximality descends to a coarsening** (Kuhlmann, §14.14, used in Theorem 14.49):
if `(K, v)` is maximal and `w` is a coarsening of `v`, then `(K, w)` is maximal. -/
theorem IsMaximalField.of_isCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (hv : @IsMaximalField K _ v) (hvw : v.IsCoarsening w) :
    @IsMaximalField K _ w := by
  intro L _ _ wL hwL himm
  obtain ⟨vL, hvL_wL, hvL⟩ :=
    exists_refinement_of_isImmediate_coarsening (L := L) hvw hwL himm
  have himm_v : letI := v; letI := vL; ValuativeExtension.IsImmediate K L :=
    isImmediate_of_coarsening v w vL wL hvL_wL hvL hwL himm
  exact hv (L := L) himm_v

/-! ### Maximal fields are complete -/

/-- The inclusion of a valued field into its completion is a uniform inducing map
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma isUniformInducing_completion_coe (K : Type u) [Field K] [ValuativeRel K] :
    letI := valuativeUniformSpace K
    IsUniformInducing ((↑) : K → Completion K) :=
  letI := valuativeUniformSpace K
  Completion.isUniformInducing_coe K

/-- A maximal valued field is complete for the valuative uniformity
(Kuhlmann, §14.14, used in Theorem 14.49). -/
theorem completeSpace_of_isMaximalField {K : Type u} [Field K] [ValuativeRel K]
    (hK : IsMaximalField K) :
    letI := valuativeUniformSpace K
    CompleteSpace K := by
  let := valuativeUniformSpace K
  have : CompleteSpace (Completion K) := inferInstance
  have hsurj : Function.Surjective ((↑) : K → Completion K) := by
    intro y
    obtain ⟨x, hx⟩ := hK (Completion K) (isImmediate_completion K) y
    exact ⟨x, by simpa [UniformSpace.Completion.algebraMap_def] using hx⟩
  exact ((isUniformInducing_completion_coe K).completeSpace_congr hsurj).mpr inferInstance

/-! ### Nontrivial coarsenings induce the same uniformity -/

/-- A nontrivial valuation takes a value strictly less than `1` on some nonzero element
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma exists_valuation_lt_one_of_not_isTrivial {K : Type u} [Field K]
    {w : ValuativeRel K} (hw : ¬ IsTrivial w) :
    ∃ π : K, π ≠ 0 ∧ (letI := w; valuation K π < 1) := by
  have hne : (letI := w; 𝒪[K]) ≠ ⊤ := mt (isTrivial_iff_integer_eq_top w).mpr hw
  let := w
  have hex : ∃ y : K, y ∉ 𝒪[K] := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun y _ ↦ h y)
  obtain ⟨y, hy⟩ := hex
  have hgt : 1 < valuation K y :=
    lt_of_not_ge fun hle ↦ hy ((Valuation.mem_integer_iff _ _).mpr hle)
  have hy0 : y ≠ 0 := (valuation K).ne_zero_iff.mp (zero_lt_one.trans hgt).ne'
  refine ⟨y⁻¹, inv_ne_zero hy0, ?_⟩
  rw [map_inv₀, inv_lt_one₀ (zero_lt_one.trans hgt)]
  exact hgt

/-- If `w` is a coarsening of `v` and `w(x) < 1`, then `v(x) < 1`
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma valuation_lt_one_of_isCoarsening_of_valuation_lt_one {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : v.IsCoarsening w) {x : K}
    (hx : letI := w; valuation K x < 1) :
    letI := v; valuation K x < 1 := by
  let := v
  rw [← map_one (valuation K)]
  exact valuation_lt_of_coarsening_lt hvw (by let := w; rwa [map_one])

/-- If `w` is a coarsening of `v`, every `v-ball` contains a `w-ball` of the same centre
and a corresponding radius (Kuhlmann, §14.14). -/
lemma exists_wBall_subset_vBall {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : v.IsCoarsening w)
    (γ : letI := v; (ValueGroupWithZero K)ˣ) :
    ∃ δ : letI := w; (ValueGroupWithZero K)ˣ,
      (letI := w; { x : K | valuation K x < δ }) ⊆
        (letI := v; { x : K | valuation K x < γ }) := by
  let := v
  obtain ⟨a, ha⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  have ha0 : a ≠ 0 := (valuation K).ne_zero_iff.mp (ha ▸ γ.ne_zero)
  let := w
  have hwa0 : valuation K a ≠ 0 := (valuation K).ne_zero_iff.mpr ha0
  refine ⟨Units.mk0 (valuation K a) hwa0, fun x hx ↦ ?_⟩
  have hx' : valuation K x < valuation K a := hx
  have hvlt : (letI := v; valuation K x < valuation K a) :=
    valuation_lt_of_coarsening_lt hvw hx'
  let := v
  rwa [ha] at hvlt

/-- If `w` is a nontrivial coarsening of `v`, every `w-ball` contains a `v-ball`
(Kuhlmann, §14.14). -/
lemma exists_vBall_subset_wBall {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : v.IsCoarsening w) (hnt : ¬ IsTrivial w)
    (δ : letI := w; (ValueGroupWithZero K)ˣ) :
    ∃ γ : letI := v; (ValueGroupWithZero K)ˣ,
      (letI := v; { x : K | valuation K x < γ }) ⊆
        (letI := w; { x : K | valuation K x < δ }) := by
  obtain ⟨π, hπ0, hπ⟩ := exists_valuation_lt_one_of_not_isTrivial hnt
  let := w
  obtain ⟨b, hb⟩ := valuation_surjective (K := K) (δ : ValueGroupWithZero K)
  have hb0 : b ≠ 0 := (valuation K).ne_zero_iff.mp (hb ▸ δ.ne_zero)
  have hπb0 : π * b ≠ 0 := mul_ne_zero hπ0 hb0
  let := v
  have hv0 : valuation K (π * b) ≠ 0 := (valuation K).ne_zero_iff.mpr hπb0
  refine ⟨Units.mk0 (valuation K (π * b)) hv0, fun x hx ↦ ?_⟩
  have hx' : (letI := v; valuation K x < valuation K (π * b)) := hx
  have hwle : (letI := w; valuation K x ≤ valuation K (π * b)) := by
    let := w
    refine ((valuation K).vle_iff_le).mp (hvw x (π * b) ?_)
    let := v
    exact ((valuation K).vle_iff_le).mpr hx'.le
  let := w
  have hmul : valuation K (π * b) < valuation K b := by
    rw [map_mul]
    have hbpos : 0 < valuation K b := zero_lt_iff.mpr ((valuation K).ne_zero_iff.mpr hb0)
    simpa using mul_lt_mul_of_pos_right hπ hbpos
  exact (hwle.trans_lt hmul).trans_eq hb

/-- A nontrivial coarsening induces the same valuative uniformity as the original
valuation (Kuhlmann, §14.14, used in Theorem 14.49). -/
theorem uniformSpace_eq_of_isCoarsening_of_not_isTrivial {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : v.IsCoarsening w) (hnt : ¬ IsTrivial w) :
    @ValuativeRel.uniformSpace K _ v = @ValuativeRel.uniformSpace K _ w := by
  let uv := @ValuativeRel.uniformSpace K _ v
  let uw := @ValuativeRel.uniformSpace K _ w
  let := uv
  have htop_v : @IsValuativeTopology K _ v uv.toTopologicalSpace :=
    @ValuativeRel.isValuativeTopology K _ v
  let := uw
  have htop_w : @IsValuativeTopology K _ w uw.toTopologicalSpace :=
    @ValuativeRel.isValuativeTopology K _ w
  refine UniformSpace.ext ?_
  have hv_basis : (@nhds K uv.toTopologicalSpace (0 : K)).HasBasis (fun _ ↦ True)
      fun γ : (letI := v; (ValueGroupWithZero K)ˣ) ↦
        (letI := v; { x : K | valuation K x < γ }) :=
    @IsValuativeTopology.hasBasis_nhds_zero K _ v uv.toTopologicalSpace htop_v
  have hw_basis : (@nhds K uw.toTopologicalSpace (0 : K)).HasBasis (fun _ ↦ True)
      fun δ : (letI := w; (ValueGroupWithZero K)ˣ) ↦
        (letI := w; { x : K | valuation K x < δ }) :=
    @IsValuativeTopology.hasBasis_nhds_zero K _ w uw.toTopologicalSpace htop_w
  have hnhds : @nhds K uv.toTopologicalSpace (0 : K) =
      @nhds K uw.toTopologicalSpace (0 : K) := by
    refine le_antisymm ?_ ?_
    · refine hw_basis.ge_iff.mpr fun δ _ ↦ ?_
      obtain ⟨γ, hγ⟩ := exists_vBall_subset_wBall hvw hnt δ
      exact mem_of_superset (hv_basis.mem_of_mem trivial) hγ
    · refine hv_basis.ge_iff.mpr fun γ _ ↦ ?_
      obtain ⟨δ, hδ⟩ := exists_wBall_subset_vBall hvw γ
      exact mem_of_superset (hw_basis.mem_of_mem trivial) hδ
  have hUv : letI := uv; 𝓤 K =
      Filter.comap (fun p : K × K ↦ p.2 - p.1)
        (@nhds K uv.toTopologicalSpace 0) := by
    let := uv
    let := @ValuativeRel.nonarchimedeanRing K _ v
    have : IsTopologicalAddGroup K := inferInstance
    have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
    exact uniformity_eq_comap_nhds_zero K
  have hUw : letI := uw; 𝓤 K =
      Filter.comap (fun p : K × K ↦ p.2 - p.1)
        (@nhds K uw.toTopologicalSpace 0) := by
    let := uw
    let := @ValuativeRel.nonarchimedeanRing K _ w
    have : IsTopologicalAddGroup K := inferInstance
    have : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
    exact uniformity_eq_comap_nhds_zero K
  rw [hUv, hUw, hnhds]

/-- Completeness for a nontrivial coarsening implies completeness for the original
valuation (Kuhlmann, §14.14, used in Theorem 14.49). -/
theorem completeSpace_of_completeSpace_of_isCoarsening {K : Type u} [Field K]
    {v w : ValuativeRel K} (hvw : v.IsCoarsening w) (hnt : ¬ IsTrivial w)
    (hw : letI := @ValuativeRel.uniformSpace K _ w; CompleteSpace K) :
    letI := @ValuativeRel.uniformSpace K _ v; CompleteSpace K := by
  have heq := uniformSpace_eq_of_isCoarsening_of_not_isTrivial hvw hnt
  rwa [heq]

end ValuativeRel

end
