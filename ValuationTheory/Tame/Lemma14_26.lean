/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.FiniteExtensionMaximal
public import ValuationTheory.Tame.ArtinSchreierPersistence
public import ValuationTheory.Tame.CoarseningMaximal
public import ValuationTheory.Tame.ImmediateCompositumDefectless
public import ValuationTheory.Tame.ValuationBasis

/-!
# Lemma 14.26 and Proposition 14.27

The hypothesis of Lemma 14.25 passes to finite defectless extensions.
Consequently a finite defectless extension of a separable-algebraically
maximal field admits no independent Artin--Schreier defect extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Lemma 14.26 and Proposition 14.27.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K0 : Type u} [Field K0]

/-- A `K0`-embedding of `AlgebraicClosure K0` into `AlgebraicClosure M`. (Kuhlmann, Lemma 14.26) -/
noncomputable def algClosureLift
    (M : Type u) [Field M] [Algebra K0 M] :
    AlgebraicClosure K0 →ₐ[K0] AlgebraicClosure M :=
  IsAlgClosed.lift

/-- Image of an intermediate field of `AlgebraicClosure K0 / K0` in
`AlgebraicClosure M`. (Kuhlmann, Lemma 14.26) -/
noncomputable def mapIntermediate
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) :
    IntermediateField K0 (AlgebraicClosure M) :=
  K.map (algClosureLift (K0 := K0) M)

/-- Compositum of `M` with the image of `K` inside `AlgebraicClosure M`. (Kuhlmann, Lemma 14.26) -/
noncomputable def compositumInAlgClosure
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) :
    IntermediateField M (AlgebraicClosure M) :=
  IntermediateField.adjoin M (mapIntermediate (K0 := K0) M K : Set (AlgebraicClosure M))

/-- Helper for Kuhlmann Lemma 14.26. -/
lemma finiteDimensional_compositumInAlgClosure
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0))
    [FiniteDimensional K0 K] :
    FiniteDimensional M (compositumInAlgClosure (K0 := K0) M K) := by
  have : FiniteDimensional K0 (mapIntermediate (K0 := K0) M K) := by
    exact (IntermediateField.equivMap K
      (algClosureLift (K0 := K0) M)).toLinearEquiv.finiteDimensional
  let E := mapIntermediate (K0 := K0) M K
  let b := Module.finBasis K0 E
  have hfin : FiniteDimensional M
      (IntermediateField.adjoin M (Set.range fun i ↦ (b i : AlgebraicClosure M))) :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ by
      obtain ⟨i, rfl⟩ := hx
      exact (Algebra.IsAlgebraic.isAlgebraic (R := M) (b i : AlgebraicClosure M)).isIntegral
  have hEq : IntermediateField.adjoin M (Set.range fun i ↦ (b i : AlgebraicClosure M)) =
      compositumInAlgClosure (K0 := K0) M K := by
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro x ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin M _ (b i).2
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      intro x hx
      have hxE : x ∈ E := hx
      have hsum : (⟨x, hxE⟩ : E) = ∑ i, (b.repr ⟨x, hxE⟩ i) • b i :=
        (b.sum_repr ⟨x, hxE⟩).symm
      have hsum' : x = ∑ i, algebraMap K0 (AlgebraicClosure M) (b.repr ⟨x, hxE⟩ i) *
          (b i : AlgebraicClosure M) := by
        have := congrArg (fun z : E ↦ (z : AlgebraicClosure M)) hsum
        simpa [Algebra.smul_def] using this
      rw [hsum']
      refine sum_mem fun i _ ↦ ?_
      refine mul_mem ?_ ?_
      · exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.subset_adjoin M _ ⟨i, rfl⟩
  rw [← hEq]
  exact hfin

/-- Pullback of the absolute valuation of `AlgebraicClosure M` along the lift.
(Kuhlmann, Lemma 14.26) -/
@[instance_reducible]
noncomputable def pulledValuativeRel
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M] :
    ValuativeRel (AlgebraicClosure K0) :=
  letI := absoluteValuativeRel M
  ValuativeRel.comap (algClosureLift (K0 := K0) M).toRingHom

/-- Helper for Kuhlmann Lemma 14.26. -/
lemma pulledValuativeRel_eq
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M] :
    pulledValuativeRel (K0 := K0) M = absoluteValuativeRel K0 := by
  let w := pulledValuativeRel (K0 := K0) M
  have hw : letI := w; ValuativeExtension K0 (AlgebraicClosure K0) := by
    let := w
    let := absoluteValuativeRel M
    have := absoluteValuativeExtension M
    refine ⟨fun a b ↦ ?_⟩
    rw [ValuativeRel.comap_vle_iff]
    change algClosureLift (K0 := K0) M (algebraMap K0 _ a) ≤ᵥ
      algClosureLift (K0 := K0) M (algebraMap K0 _ b) ↔ _
    rw [(algClosureLift (K0 := K0) M).commutes a,
      (algClosureLift (K0 := K0) M).commutes b]
    have hKM : ∀ x y : K0,
        algebraMap K0 (AlgebraicClosure M) x ≤ᵥ
          algebraMap K0 (AlgebraicClosure M) y ↔ x ≤ᵥ y := by
      intro x y
      rw [IsScalarTower.algebraMap_apply K0 M (AlgebraicClosure M),
        IsScalarTower.algebraMap_apply K0 M (AlgebraicClosure M),
        ValuativeRel.algebraMap_vle_iff, ValuativeRel.algebraMap_vle_iff]
    exact hKM a b
  let ww : extensions K0 (AlgebraicClosure K0) := ⟨w, hw⟩
  exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian K0 ww).symm

/-- Helper for Kuhlmann Lemma 14.26. -/
lemma algClosureLift_vle_iff
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (x y : AlgebraicClosure K0) :
    letI := absoluteValuativeRel K0
    letI := absoluteValuativeRel M
    algClosureLift (K0 := K0) M x ≤ᵥ algClosureLift (K0 := K0) M y ↔ x ≤ᵥ y := by
  let := absoluteValuativeRel K0
  let := absoluteValuativeRel M
  have h := pulledValuativeRel_eq (K0 := K0) M
  let wp := pulledValuativeRel (K0 := K0) M
  have hc :
      algClosureLift (K0 := K0) M x ≤ᵥ algClosureLift (K0 := K0) M y ↔
        @ValuativeRel.vle (AlgebraicClosure K0) _ wp x y := by
    let := wp
    exact Iff.symm (ValuativeRel.comap_vle_iff (f := (algClosureLift (K0 := K0) M).toRingHom))
  rw [hc]
  exact Iff.of_eq (congrArg (fun r : ValuativeRel (AlgebraicClosure K0) ↦
    @ValuativeRel.vle (AlgebraicClosure K0) _ r x y) h)


/-- The image in `AlgebraicClosure M` of a valuation basis of a finite
defectless extension remains valuation independent over an immediate
extension `M/K0` (Kuhlmann, Lemma 6.8). -/
theorem lifted_valuationBasis_independent
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    {n : ℕ} (b : Fin n → K)
    (hb :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsValuationBasis (K := K0) b)
    (c : Fin n → M) :
    letI := absoluteValuativeRel M
    valuation (AlgebraicClosure M)
        (∑ i, algebraMap M (AlgebraicClosure M) (c i) *
          algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0)) =
      Finset.univ.sup fun i ↦
        valuation (AlgebraicClosure M)
          (algebraMap M (AlgebraicClosure M) (c i) *
            algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0)) := by
  classical
  let := absoluteValuativeRel K0
  let := absoluteValuativeRel M
  have := absoluteValuativeExtension M
  let φ := algClosureLift (K0 := K0) M
  let ιM := algebraMap M (AlgebraicClosure M)
  let ιK := algebraMap K0 (AlgebraicClosure K0)
  let vM := valuation (AlgebraicClosure M)
  let vK := valuation (AlgebraicClosure K0)
  let tM : Fin n → AlgebraicClosure M :=
    fun i ↦ ιM (c i) * φ (b i : AlgebraicClosure K0)
  by_cases hc : ∃ i, c i ≠ 0
  swap
  · push Not at hc
    change vM (∑ i, tM i) = Finset.univ.sup fun i ↦ vM (tM i)
    have hsum0 : ∑ i, tM i = 0 := by simp [tM, hc]
    rw [hsum0, map_zero]
    refine le_antisymm zero_le (Finset.sup_le fun i _ ↦ ?_)
    simp [tM, hc]
  have happ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt (K := K0) (L := M)).mp himm
  have hd_ex : ∀ i : Fin n, ∃ d : K0,
      (c i = 0 → d = 0) ∧
      (c i ≠ 0 → valuation M (c i - algebraMap K0 M d) < valuation M (c i)) := by
    intro i
    by_cases hci : c i = 0
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ (h hci).elim⟩
    · obtain ⟨d, hd⟩ := happ (c i) hci
      exact ⟨d, fun h ↦ (hci h).elim, fun _ ↦ hd⟩
  choose d hd0 hdlt using hd_ex
  have hval_d : ∀ i, valuation M (algebraMap K0 M (d i)) = valuation M (c i) := by
    intro i
    by_cases hci : c i = 0
    · simp [hci, hd0 i hci]
    · have hlt : valuation M (-(c i - algebraMap K0 M (d i))) < valuation M (c i) := by
        rw [Valuation.map_neg]
        exact hdlt i hci
      have heq : algebraMap K0 M (d i) = c i + -(c i - algebraMap K0 M (d i)) := by ring
      rw [heq]
      exact Valuation.map_add_eq_of_lt_left (valuation M) hlt
  have hιM_le : ∀ x y : M,
      vM (ιM x) ≤ vM (ιM y) ↔ valuation M x ≤ valuation M y := fun x y ↦ by
    rw [← vM.vle_iff_le, ← (valuation M).vle_iff_le]
    exact algebraMap_vle_iff (K := M) (L := AlgebraicClosure M) _ _
  have hιM_eq : ∀ x y : M,
      valuation M x = valuation M y → vM (ιM x) = vM (ιM y) := fun x y h ↦
    le_antisymm ((hιM_le x y).mpr h.le) ((hιM_le y x).mpr h.ge)
  have hιM_lt : ∀ x y : M,
      valuation M x < valuation M y → vM (ιM x) < vM (ιM y) := fun x y h ↦
    lt_of_le_of_ne ((hιM_le x y).mpr h.le) fun heq ↦
      h.ne (le_antisymm h.le ((hιM_le y x).mp heq.ge))
  have hφ_le : ∀ x y : AlgebraicClosure K0,
      vM (φ x) ≤ vM (φ y) ↔ vK x ≤ vK y := fun x y ↦ by
    rw [← vM.vle_iff_le, ← vK.vle_iff_le]
    exact algClosureLift_vle_iff (K0 := K0) M x y
  let sK : AlgebraicClosure K0 := ∑ i, ιK (d i) * (b i : AlgebraicClosure K0)
  let tK : Fin n → AlgebraicClosure K0 := fun i ↦ ιK (d i) * (b i : AlgebraicClosure K0)
  let tdM : Fin n → AlgebraicClosure M :=
    fun i ↦ ιM (algebraMap K0 M (d i)) * φ (b i : AlgebraicClosure K0)
  have hφ_tK : ∀ i, φ (tK i) = tdM i := fun i ↦ by
    simp only [tK, tdM, map_mul, φ, ιK, ιM]
    rw [(algClosureLift (K0 := K0) M).commutes (d i),
      IsScalarTower.algebraMap_apply K0 M (AlgebraicClosure M)]
  have hφ_sK : φ sK = ∑ i, tdM i := by
    change φ (∑ i, tK i) = ∑ i, tdM i
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hφ_tK i
  obtain ⟨i₀, hi₀⟩ := hc
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i ↦ vK (tK i)) ⟨i₀, Finset.mem_univ i₀⟩
  have hsupK : (Finset.univ.sup fun i ↦ vK (tK i)) = vK (tK i_max) :=
    le_antisymm
      (Finset.sup_le fun j hj ↦ hi_max j hj)
      (Finset.le_sup (f := fun i ↦ vK (tK i)) (Finset.mem_univ i_max))
  let := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
  have hcoe_le : ∀ x y : K,
      vK (x : AlgebraicClosure K0) ≤ vK (y : AlgebraicClosure K0) ↔
        valuation K x ≤ valuation K y := by
    intro x y
    rw [← vK.vle_iff_le, ← (valuation K).vle_iff_le]
    exact Iff.symm (ValuativeRel.comap_vle_iff
      (f := algebraMap K (AlgebraicClosure K0)))
  have hsK_val : vK sK = vK (tK i_max) := by
    let s0 : K := ∑ i, algebraMap K0 K (d i) * b i
    have hs0 : (s0 : AlgebraicClosure K0) = sK := by
      change algebraMap K (AlgebraicClosure K0) s0 = sK
      simp [s0, sK, ιK, map_sum, map_mul]
    have ht0 : ∀ i,
        ((algebraMap K0 K (d i) * b i : K) : AlgebraicClosure K0) = tK i := by
      intro i
      change algebraMap K (AlgebraicClosure K0)
        (algebraMap K0 K (d i) * b i) = tK i
      simp [tK, ιK, map_mul]
    have hbase := hb.2.2 d
    have hmaxK : ∀ i,
        valuation K (algebraMap K0 K (d i) * b i) ≤
          valuation K (algebraMap K0 K (d i_max) * b i_max) := by
      intro i
      have h1 := (hcoe_le (algebraMap K0 K (d i) * b i)
        (algebraMap K0 K (d i_max) * b i_max)).mp
      apply h1
      rw [ht0 i, ht0 i_max]
      exact hi_max i (Finset.mem_univ i)
    have hs_le : valuation K s0 ≤
        valuation K (algebraMap K0 K (d i_max) * b i_max) := by
      rw [hbase]
      exact Finset.sup_le fun i _ ↦ hmaxK i
    have hs_ge : valuation K (algebraMap K0 K (d i_max) * b i_max) ≤
        valuation K s0 := by
      rw [hbase]
      exact Finset.le_sup
        (f := fun i ↦ valuation K (algebraMap K0 K (d i) * b i))
        (Finset.mem_univ i_max)
    have hEq : valuation K s0 =
        valuation K (algebraMap K0 K (d i_max) * b i_max) :=
      le_antisymm hs_le hs_ge
    apply le_antisymm
    · have := (hcoe_le s0 (algebraMap K0 K (d i_max) * b i_max)).mpr hEq.le
      rwa [hs0, ht0 i_max] at this
    · have := (hcoe_le (algebraMap K0 K (d i_max) * b i_max) s0).mpr hEq.ge
      rwa [hs0, ht0 i_max] at this
  have hsum_td : vM (∑ i, tdM i) = vM (tdM i_max) := by
    rw [← hφ_sK, ← hφ_tK i_max]
    exact le_antisymm ((hφ_le _ _).mpr hsK_val.le) ((hφ_le _ _).mpr hsK_val.ge)
  have hle_max : ∀ i, vM (tdM i) ≤ vM (tdM i_max) := fun i ↦ by
    rw [← hφ_tK i, ← hφ_tK i_max]
    exact (hφ_le _ _).mpr (hi_max i (Finset.mem_univ i))
  have hval_td_t : ∀ i, vM (tdM i) = vM (tM i) := fun i ↦ by
    simp only [tdM, tM, map_mul]
    rw [hιM_eq _ _ (hval_d i)]
  have hsup_tM : (Finset.univ.sup fun i ↦ vM (tM i)) = vM (tdM i_max) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ ↦ ?_
      rw [← hval_td_t i]
      exact hle_max i
    · rw [hval_td_t i_max]
      exact Finset.le_sup (f := fun i ↦ vM (tM i)) (Finset.mem_univ i_max)
  have hbi_pos : ∀ i, 0 < vM (φ (b i : AlgebraicClosure K0)) := fun i ↦ by
    have hne : φ (b i : AlgebraicClosure K0) ≠ 0 :=
      (map_ne_zero φ).mpr (fun h ↦ hb.1 i (Subtype.ext h))
    exact lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff vM).mpr hne).symm
  have hpos_max : 0 < vM (tdM i_max) := by
    have ht0_ne : tM i₀ ≠ 0 :=
      mul_ne_zero ((map_ne_zero ιM).mpr hi₀) ((map_ne_zero φ).mpr (fun h ↦ hb.1 i₀ (Subtype.ext h)))
    have ht0_pos : 0 < vM (tM i₀) :=
      lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff vM).mpr ht0_ne).symm
    rw [← hval_td_t i₀] at ht0_pos
    exact lt_of_lt_of_le ht0_pos (hle_max i₀)
  let diff : Fin n → AlgebraicClosure M :=
    fun i ↦ ιM (c i - algebraMap K0 M (d i)) * φ (b i : AlgebraicClosure K0)
  have hdiff_lt : ∀ i, vM (diff i) < vM (tdM i_max) := by
    intro i
    by_cases hci : c i = 0
    · have h0 : diff i = 0 := by simp [diff, hci, hd0 i hci]
      rw [h0, map_zero]
      exact hpos_max
    · have hlt1 : vM (ιM (c i - algebraMap K0 M (d i))) < vM (ιM (c i)) :=
        hιM_lt _ _ (hdlt i hci)
      have hlt2 : vM (diff i) < vM (tM i) := by
        simp only [diff, tM, map_mul]
        exact mul_lt_mul_of_pos_right hlt1 (hbi_pos i)
      rw [← hval_td_t i] at hlt2
      exact lt_of_lt_of_le hlt2 (hle_max i)
  have hdiff_sum_lt : ∀ s : Finset (Fin n), vM (∑ i ∈ s, diff i) < vM (tdM i_max) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero]
      exact hpos_max
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Valuation.map_add_le_max' vM _ _) (max_lt (hdiff_lt a) ih)
  have hsum_eq : (∑ i, tM i) = (∑ i, tdM i) + (∑ i, diff i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [tM, tdM, diff, map_sub, sub_mul]
    ring
  have hlt_sum : vM (∑ i, diff i) < vM (∑ i, tdM i) := by
    rw [hsum_td]
    exact hdiff_sum_lt Finset.univ
  change vM (∑ i, tM i) = Finset.univ.sup fun i ↦ vM (tM i)
  rw [hsum_eq, Valuation.map_add_eq_of_lt_left vM hlt_sum, hsum_td, hsup_tM]


/-- A lifted valuation basis is linearly independent over the immediate
extension `M` (Kuhlmann, Lemma 6.8). -/
theorem linearIndependent_lifted_valuationBasis
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    {n : ℕ} (b : Fin n → K)
    (hb :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsValuationBasis (K := K0) b) :
    LinearIndependent M
      (fun i ↦ algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let := absoluteValuativeRel M
  have hval := lifted_valuationBasis_independent (K0 := K0) M himm K b hb c
  have hsum :
      ∑ j, algebraMap M (AlgebraicClosure M) (c j) *
        algClosureLift (K0 := K0) M (b j : AlgebraicClosure K0) = 0 := by
    simpa [Algebra.smul_def] using hc
  rw [hsum, map_zero] at hval
  have hle :
      valuation (AlgebraicClosure M)
        (algebraMap M (AlgebraicClosure M) (c i) *
          algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0)) ≤ 0 := by
    rw [hval]
    exact Finset.le_sup (f := fun j ↦
      valuation (AlgebraicClosure M)
        (algebraMap M (AlgebraicClosure M) (c j) *
          algClosureLift (K0 := K0) M (b j : AlgebraicClosure K0)))
      (Finset.mem_univ i)
  have hterm :
      algebraMap M (AlgebraicClosure M) (c i) *
        algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0) = 0 :=
    (valuation (AlgebraicClosure M)).zero_iff.mp (le_antisymm hle zero_le)
  rcases mul_eq_zero.mp hterm with h | h
  · exact (map_eq_zero_iff _ (algebraMap M (AlgebraicClosure M)).injective).mp h
  · exact (hb.1 i (Subtype.ext ((map_eq_zero_iff _
      (algClosureLift (K0 := K0) M).injective).mp h))).elim


/-- The lifted valuation basis spans the compositum over `M`. (Kuhlmann, Lemma 14.26) -/
theorem span_lifted_valuationBasis_eq_compositum
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0))
    {n : ℕ} (b : Fin n → K)
    (hspan : Submodule.span K0 (Set.range b) = ⊤) :
    IntermediateField.adjoin M
      (Set.range fun i ↦
        algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0)) =
      compositumInAlgClosure (K0 := K0) M K := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro x ⟨i, rfl⟩
    refine IntermediateField.subset_adjoin M _ ?_
    exact ⟨(b i : AlgebraicClosure K0), (b i).2, rfl⟩
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    let E := K
    have hy' : (⟨y, hy⟩ : K) ∈ Submodule.span K0 (Set.range b) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K0).mp hy'
    have hsum : y = ∑ i, c i • (b i : AlgebraicClosure K0) := by
      have := congrArg Subtype.val hc
      simpa using this.symm
    change algClosureLift (K0 := K0) M y ∈
      IntermediateField.adjoin M
        (Set.range fun i ↦
          algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0))
    rw [hsum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul]
    refine mul_mem ?_ ?_
    · rw [(algClosureLift (K0 := K0) M).commutes]
      exact IntermediateField.algebraMap_mem _ _
    · exact IntermediateField.subset_adjoin M _ ⟨i, rfl⟩


end ValuativeRel
