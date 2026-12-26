/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Section14_8
public import ValuationTheory.Tame.ArtinSchreierNoDependent
public import Mathlib.Topology.Algebra.ValuativeRel.Completion
public import Mathlib.FieldTheory.TranscendentalSeparable

/-!
# The completion of a valued field

The completion `K^c` of a valued field `(K, v)`, realized as the uniform completion of `K`
for the uniform structure induced by the valuative relation. This module sets up `K^c`
and its basic properties, for Kuhlmann's *Valuation Theory*, §14.10:

* `ValuativeRel.valuation_completion_coe` : the valuation on `K^c` extends that on `K`.
* `ValuativeRel.exists_coe_valuation_eq`,
  `ValuativeRel.mapValueGroupWithZero_completion_surjective` : `K^c` has the same value group
  as `K`.
* `ValuativeRel.exists_coe_sub_lt`, `ValuativeRel.isDenseIn_completion` : `K` is dense in `K^c`.
* `ValuativeRel.exists_coe_residue_eq`, `ValuativeRel.residueFieldCompletionEquiv`,
  `ValuativeRel.ringExpChar_residueField_completion`, `ValuativeRel.isImmediate_completion` :
  `K^c` has the same residue field (hence same residue characteristic) as `K`, so `K^c / K` is
  immediate.
* `ValuativeRel.exists_approx_polynomial` : coefficientwise approximation of monic polynomials
  over `K^c` by monic polynomials of the same degree over `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.10.
-/

@[expose] public section

open UniformSpace
open scoped Polynomial Topology ValuativeRel

universe u

namespace ValuativeRel

/-- The uniform structure induced by the valuative relation (scoped, to avoid diamonds). -/
noncomputable scoped instance valuativeUniformSpace (K : Type*) [Field K] [ValuativeRel K] :
    UniformSpace K :=
  ValuativeRel.uniformSpace K

/-- The valuative uniformity is additive. -/
scoped instance valuativeIsUniformAddGroup (K : Type*) [Field K] [ValuativeRel K] :
    IsUniformAddGroup K :=
  isUniformAddGroup_of_addCommGroup

/-- The completion `K^c` of a valued field `(K, v)`. -/
noncomputable abbrev Completion (K : Type u) [Field K] [ValuativeRel K] : Type u :=
  UniformSpace.Completion K

private theorem mapValueGroupWithZero_unit_pos {K : Type u} [Field K] [ValuativeRel K]
    (γ : (ValueGroupWithZero K)ˣ) :
    0 < ValuativeExtension.mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K) := by
  simpa [map_zero] using ValuativeExtension.mapValueGroupWithZero_strictMono
    (A := K) (B := Completion K) (zero_lt_iff.mpr γ.ne_zero)

/-- The valuation on `Completion K` extends the valuation on `K` via
`ValuativeExtension.mapValueGroupWithZero` (Kuhlmann, §14.10). -/
theorem valuation_completion_coe {K : Type u} [Field K] [ValuativeRel K] (x : K) :
    valuation (Completion K) (x : Completion K) =
      ValuativeExtension.mapValueGroupWithZero K (Completion K) (valuation K x) := by
  simpa [UniformSpace.Completion.algebraMap_def] using
    (ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := Completion K) x).symm

/-- Every nonzero element of `Completion K` has the same valuation as some nonzero element of `K`
(Kuhlmann, §14.10). -/
theorem exists_coe_valuation_eq {K : Type u} [Field K] [ValuativeRel K]
    {y : Completion K} (hy : y ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      valuation (Completion K) y =
        ValuativeExtension.mapValueGroupWithZero K (Completion K) (valuation K c) := by
  obtain ⟨c, hc⟩ := (valuation K).exists_extension_eq_map y
  have hveq : y =ᵥ (c : Completion K) :=
    ((valuation K).extension.veq_iff_eq).mpr (by simpa using hc)
  have hval : valuation (Completion K) y =
      ValuativeExtension.mapValueGroupWithZero K (Completion K) (valuation K c) := by
    rw [(valuation (Completion K)).veq_iff_eq.mp hveq, valuation_completion_coe]
  refine ⟨c, ?_, hval⟩
  rintro rfl
  simp only [map_zero, Valuation.zero_iff] at hval
  exact hy hval

/-- The value group map `ValueGroupWithZero K → ValueGroupWithZero (Completion K)` is surjective,
so `Completion K` has the same value group as `K` (Kuhlmann, §14.10). -/
theorem mapValueGroupWithZero_completion_surjective (K : Type u) [Field K] [ValuativeRel K] :
    Function.Surjective (ValuativeExtension.mapValueGroupWithZero K (Completion K)) := by
  intro γ
  obtain ⟨y, rfl⟩ := valuation_surjective (K := Completion K) γ
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp⟩
  · obtain ⟨c, -, hc⟩ := exists_coe_valuation_eq hy
    exact ⟨valuation K c, hc.symm⟩

/-- Every element of `Completion K` can be approximated arbitrarily closely by elements of `K`
(density of `K` in `Completion K`; Kuhlmann, §14.10). -/
theorem exists_coe_sub_lt {K : Type u} [Field K] [ValuativeRel K]
    (y : Completion K) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ c : K,
      valuation (Completion K) (y - (c : Completion K)) <
        ValuativeExtension.mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K) := by
  let δ : (ValueGroupWithZero (Completion K))ˣ :=
    Units.mk0 _ (mapValueGroupWithZero_unit_pos γ).ne'
  have hU : {z : Completion K | valuation (Completion K) (z - y) < δ} ∈ 𝓝 y :=
    IsValuativeTopology.mem_nhds_iff'.mpr ⟨δ, Set.Subset.rfl⟩
  obtain ⟨c, hc, -⟩ := (valuation K).exists_coe_mem_extension_eq hU
  refine ⟨c, ?_⟩
  rw [Valuation.map_sub_swap]
  exact hc

/-- `K` is dense in its completion `Completion K` (Kuhlmann, §14.10). -/
theorem isDenseIn_completion (K : Type u) [Field K] [ValuativeRel K] :
    IsDenseIn K (Completion K) := by
  intro y γ
  simpa [UniformSpace.Completion.algebraMap_def] using exists_coe_sub_lt y γ

/-- Every element of the valuation ring of `Completion K` is congruent modulo the maximal ideal
to an element of the valuation ring of `K` (Kuhlmann, §14.10). -/
theorem exists_coe_residue_eq {K : Type u} [Field K] [ValuativeRel K]
    (x : 𝒪[Completion K]) :
    ∃ c : 𝒪[K],
      x - algebraMap 𝒪[K] 𝒪[Completion K] c ∈
        IsLocalRing.maximalIdeal 𝒪[Completion K] := by
  obtain ⟨c, hc⟩ := exists_coe_sub_lt (x : Completion K) 1
  simp only [Units.val_one, map_one] at hc
  have hx1 : valuation (Completion K) (x : Completion K) ≤ 1 :=
    mem_integer_iff_valuation_le_one.mp x.2
  have hc_le : valuation (Completion K) (c : Completion K) ≤ 1 := by
    have heq : (c : Completion K) =
        (x : Completion K) - ((x : Completion K) - (c : Completion K)) := by ring
    rw [heq]
    exact (valuation (Completion K)).map_sub_le hx1 hc.le
  have hc_mem : c ∈ 𝒪[K] := by
    rw [mem_integer_iff_valuation_le_one]
    have hle : ValuativeExtension.mapValueGroupWithZero K (Completion K) (valuation K c) ≤
        ValuativeExtension.mapValueGroupWithZero K (Completion K) 1 := by
      rw [map_one, ← valuation_completion_coe]
      exact hc_le
    exact (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K) (B := Completion K)).le_iff_le.mp hle
  refine ⟨⟨c, hc_mem⟩, ?_⟩
  rw [mem_maximalIdeal_iff_valuation_lt_one]
  simpa [UniformSpace.Completion.algebraMap_def] using hc

/-- The canonical map `𝓀[K] → 𝓀[Completion K]` between residue fields is surjective
(Kuhlmann, §14.10). -/
theorem algebraMap_residueField_completion_surjective (K : Type u) [Field K] [ValuativeRel K] :
    Function.Surjective (algebraMap 𝓀[K] 𝓀[Completion K]) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨c, hc⟩ := exists_coe_residue_eq x
  refine ⟨IsLocalRing.residue 𝒪[K] c, ?_⟩
  have hzero : IsLocalRing.residue 𝒪[Completion K]
      (x - algebraMap 𝒪[K] 𝒪[Completion K] c) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr hc
  rw [map_sub, sub_eq_zero] at hzero
  change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[Completion K])
      (IsLocalRing.residue 𝒪[K] c) = IsLocalRing.residue 𝒪[Completion K] x
  rw [IsLocalRing.ResidueField.map_residue]
  exact hzero.symm

/-- The residue field of `Completion K` is isomorphic to the residue field of `K`
(Kuhlmann, §14.10). -/
noncomputable def residueFieldCompletionEquiv (K : Type u) [Field K] [ValuativeRel K] :
    𝓀[K] ≃+* 𝓀[Completion K] :=
  RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[Completion K])
    ⟨(algebraMap 𝓀[K] 𝓀[Completion K]).injective,
      algebraMap_residueField_completion_surjective K⟩

/-- The residue field of `Completion K` has the same exponential characteristic as `𝓀[K]`
(Kuhlmann, §14.10). -/
theorem ringExpChar_residueField_completion (K : Type u) [Field K] [ValuativeRel K] :
    ringExpChar 𝓀[Completion K] = ringExpChar 𝓀[K] := by
  haveI : ExpChar 𝓀[Completion K] (ringExpChar 𝓀[K]) :=
    expChar_of_injective_ringHom
      (algebraMap 𝓀[K] 𝓀[Completion K]).injective (ringExpChar 𝓀[K])
  exact ringExpChar.eq 𝓀[Completion K] (ringExpChar 𝓀[K])

/-- The completion `Completion K` is an immediate valuative extension of `K`
(Kuhlmann, §14.10). -/
theorem isImmediate_completion (K : Type u) [Field K] [ValuativeRel K] :
    ValuativeExtension.IsImmediate K (Completion K) :=
  ⟨mapValueGroupWithZero_completion_surjective K,
    algebraMap_residueField_completion_surjective K⟩

/-- For any monic polynomial `f : (Completion K)[X]` and any bound `γ` in the value group of `K`,
there is a monic polynomial `g : K[X]` of the same degree whose coefficients approximate those of
`f` within `γ` (Kuhlmann, §14.10). -/
theorem exists_approx_polynomial {K : Type u} [Field K] [ValuativeRel K]
    {f : (Completion K)[X]} (hf : f.Monic) (γ : (ValueGroupWithZero K)ˣ) :
    ∃ g : K[X], g.Monic ∧ g.natDegree = f.natDegree ∧
      ∀ i : ℕ, valuation (Completion K) (f.coeff i - (g.coeff i : Completion K)) <
        ValuativeExtension.mapValueGroupWithZero K (Completion K) (γ : ValueGroupWithZero K) := by
  let n := f.natDegree
  choose c hc using fun i : ℕ ↦ exists_coe_sub_lt (f.coeff i) γ
  let g : K[X] := Polynomial.X ^ n + ∑ j ∈ Finset.range n, Polynomial.monomial j (c j)
  have hg_coeff (i : ℕ) :
      g.coeff i = (if i = n then 1 else 0) + (if i < n then c i else 0) := by
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hg_n : g.coeff n = 1 := by simp [hg_coeff]
  have hg_gt (i : ℕ) (hi : n < i) : g.coeff i = 0 := by
    simp [hg_coeff, hi.ne', lt_asymm hi]
  have hg_deg : g.natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_gt) (by simp [hg_n])
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hg_deg, hg_n]
  refine ⟨g, hg_monic, hg_deg, fun i ↦ ?_⟩
  rcases lt_trichotomy i n with hi | rfl | hi
  · simpa [hg_coeff, hi.ne, hi] using hc i
  · rw [hg_n, show f.coeff n = 1 from hf, UniformSpace.Completion.coe_one, sub_self, map_zero]
    exact mapValueGroupWithZero_unit_pos γ
  · rw [hg_gt i hi, Polynomial.coeff_eq_zero_of_natDegree_lt hi,
      UniformSpace.Completion.coe_zero, sub_self, map_zero]
    exact mapValueGroupWithZero_unit_pos γ

end ValuativeRel
