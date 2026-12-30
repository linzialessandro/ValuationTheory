/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_26

/-!
# Immediacy of the compositum in Lemma 14.26

If `M/K0` is immediate and `K/K0` is finite and defectless, the compositum
of `M` with `K` is immediate over `K`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.8
  and §14.6, Lemma 14.26.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K0 : Type u} [Field K0]




/-- A `K0`-basis of `K`, transported to the image of `K`. (Kuhlmann, Lemma 14.26) -/
noncomputable def liftedBasis
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0))
    {n : ℕ} (b : Module.Basis (Fin n) K0 K) :
    Module.Basis (Fin n) K0 (mapIntermediate (K0 := K0) M K) :=
  b.map (IntermediateField.equivMap K
    (algClosureLift (K0 := K0) M)).toLinearEquiv


/-- Elements of the compositum are `M`-linear combinations of a lifted basis.
(Kuhlmann, Lemma 14.26) -/
lemma exists_sum_lifted_basis_of_mem_compositum
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    {n : ℕ} (b : Module.Basis (Fin n) K0 K)
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K) :
    ∃ c : Fin n → M,
      x = ∑ i, algebraMap M (AlgebraicClosure M) (c i) *
        algClosureLift (K0 := K0) M (b i : AlgebraicClosure K0) := by
  let E := mapIntermediate (K0 := K0) M K
  have hEalg : ∀ y ∈ (E : Set (AlgebraicClosure M)), IsAlgebraic M y :=
    fun y _ ↦ Algebra.IsAlgebraic.isAlgebraic y
  have hadj :
      (IntermediateField.adjoin M (E : Set (AlgebraicClosure M))).toSubalgebra =
        Algebra.adjoin M (E : Set (AlgebraicClosure M)) :=
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hEalg
  have hxA : x ∈ Algebra.adjoin M (E : Set (AlgebraicClosure M)) := by
    have hx' : x ∈ (IntermediateField.adjoin M
        (E : Set (AlgebraicClosure M))).toSubalgebra := hx
    rwa [hadj] at hx'
  let bE := liftedBasis (K0 := K0) M K b
  have hspan := Subalgebra.adjoin_eq_span_basis (E := M) E.toSubalgebra bE
  have hxS : x ∈ Submodule.span M
      (Set.range fun i ↦ ((bE i : E) : AlgebraicClosure M)) := by
    have : x ∈ Subalgebra.toSubmodule
        (Algebra.adjoin M (E.toSubalgebra : Set (AlgebraicClosure M))) := hxA
    rwa [hspan] at this
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun M).mp hxS
  refine ⟨c, ?_⟩
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def]
  congr 1


/-- A finite defectless intermediate extension admits a valuation basis. (Kuhlmann, Lemma 14.26) -/
lemma exists_valuationBasis_in_intermediate
    [ValuativeRel K0] [IsHenselian K0]
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K) :
    ∃ b : Module.Basis (Fin (Module.finrank K0 K)) K0 K,
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsValuationBasis (K := K0) (fun i ↦ b i) := by
  let := absoluteValuativeRel K0
  have := absoluteValuativeExtension K0
  let := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
  have := valuativeExtension_of_intermediateField K
  have : Subsingleton (extensions K0 K) :=
    IsHenselian.subsingleton_extensions
  obtain ⟨b0, hb0⟩ :=
    exists_isValuationBasis_of_isDefectlessIn (K := K0) (L := K) hdef
  have hli : LinearIndependent K0 b0 :=
    linearIndependent_of_isValuationBasis hb0
  have hsp : Submodule.span K0 (Set.range b0) = ⊤ := hb0.2.1
  let b : Module.Basis (Fin (Module.finrank K0 K)) K0 K :=
    Module.Basis.mk hli hsp.ge
  refine ⟨b, ?_⟩
  have hb_eq : (fun i ↦ b i) = b0 := by
    funext i
    simp [b]
  rwa [hb_eq]

/-- The compositum of a maximal field with a finite extension is maximal
(Kuhlmann, Lemma 14.26, using finite extensions of maximal fields). -/
theorem isMaximalField_compositumInAlgClosure
    [ValuativeRel K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    (hM : IsMaximalField M)
    (K : IntermediateField K0 (AlgebraicClosure K0))
    [FiniteDimensional K0 K] :
    letI := absoluteValuativeRel M
    let C := compositumInAlgClosure (K0 := K0) M K
    letI := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
    IsMaximalField C := by
  let := absoluteValuativeRel M
  have := absoluteValuativeExtension M
  let C := compositumInAlgClosure (K0 := K0) M K
  let := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
  have := valuativeExtension_of_intermediateField C
  have := finiteDimensional_compositumInAlgClosure (K0 := K0) M K
  exact IsMaximalField.of_finiteDimensional (K := M) (L := C) hM


/-- The image of `K` lands in the compositum. (Kuhlmann, Lemma 14.26) -/
lemma lift_mem_compositumInAlgClosure
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0))
    (x : K) :
    algClosureLift (K0 := K0) M (x : AlgebraicClosure K0) ∈
      compositumInAlgClosure (K0 := K0) M K :=
  IntermediateField.subset_adjoin M _ ⟨(x : AlgebraicClosure K0), x.2, rfl⟩

/-- The embedding of `K` into the compositum with `M`. (Kuhlmann, Lemma 14.26) -/
noncomputable def toCompositum
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) :
    K →+* compositumInAlgClosure (K0 := K0) M K where
  toFun x := ⟨algClosureLift (K0 := K0) M (x : AlgebraicClosure K0),
    lift_mem_compositumInAlgClosure (K0 := K0) M K x⟩
  map_one' := by ext; simp
  map_mul' := by intro x y; ext; simp
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp


/-- The embedding of `K` into the compositum preserves the valuation. (Kuhlmann, Lemma 14.26) -/
lemma toCompositum_vle_iff
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0))
    (x y : K) :
    letI := absoluteValuativeRel K0
    letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
    letI := absoluteValuativeRel M
    let C := compositumInAlgClosure (K0 := K0) M K
    letI := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
    toCompositum (K0 := K0) M K x ≤ᵥ toCompositum (K0 := K0) M K y ↔
      x ≤ᵥ y := by
  let := absoluteValuativeRel K0
  let := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
  let := absoluteValuativeRel M
  let C := compositumInAlgClosure (K0 := K0) M K
  let := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
  dsimp only
  have hC :
      toCompositum (K0 := K0) M K x ≤ᵥ toCompositum (K0 := K0) M K y ↔
        algClosureLift (K0 := K0) M (x : AlgebraicClosure K0) ≤ᵥ
          algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) :=
    ValuativeRel.comap_vle_iff
      (f := algebraMap (compositumInAlgClosure (K0 := K0) M K)
        (AlgebraicClosure M))
  have hK :
      x ≤ᵥ y ↔
        (x : AlgebraicClosure K0) ≤ᵥ (y : AlgebraicClosure K0) :=
    ValuativeRel.comap_vle_iff (f := algebraMap K (AlgebraicClosure K0))
  rw [hC, hK]
  exact algClosureLift_vle_iff (K0 := K0) M _ _


/-- Algebra structure of the compositum over `K`. (Kuhlmann, Lemma 14.26) -/
@[instance_reducible]
noncomputable def compositumAlgebra
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) :
    Algebra K (compositumInAlgClosure (K0 := K0) M K) :=
  (toCompositum (K0 := K0) M K).toAlgebra




/-- **Kuhlmann, Lemma 6.8 / Lemma 14.26**: the compositum of an immediate
extension `M/K0` with a finite defectless extension `K/K0` is immediate
over `K`. -/
theorem isImmediate_compositum_of_isImmediate_of_isDefectlessIn
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K) :
    letI := absoluteValuativeRel K0
    letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
    letI := absoluteValuativeRel M
    let C := compositumInAlgClosure (K0 := K0) M K
    letI := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
    letI := compositumAlgebra (K0 := K0) M K
    letI : ValuativeExtension K C := ⟨fun x y ↦ toCompositum_vle_iff M K x y⟩
    IsImmediate K C := by
  classical
  let := absoluteValuativeRel K0
  let := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
  let := absoluteValuativeRel M
  have := absoluteValuativeExtension M
  let C := compositumInAlgClosure (K0 := K0) M K
  let := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
  let := compositumAlgebra (K0 := K0) M K
  let : ValuativeExtension K C := ⟨fun x y ↦ toCompositum_vle_iff M K x y⟩
  obtain ⟨b, hb⟩ := exists_valuationBasis_in_intermediate (K0 := K0) K hdef
  let φ := algClosureLift (K0 := K0) M
  let ιM := algebraMap M (AlgebraicClosure M)
  let vM := valuation (AlgebraicClosure M)
  have hιM_le : ∀ x y : M,
      vM (ιM x) ≤ vM (ιM y) ↔ valuation M x ≤ valuation M y := fun x y ↦ by
    rw [← vM.vle_iff_le, ← (valuation M).vle_iff_le]
    exact algebraMap_vle_iff (K := M) (L := AlgebraicClosure M) _ _
  have hιM_lt : ∀ x y : M,
      valuation M x < valuation M y → vM (ιM x) < vM (ιM y) := fun x y h ↦
    lt_of_le_of_ne ((hιM_le x y).mpr h.le) fun heq ↦
      h.ne (le_antisymm h.le ((hιM_le y x).mp heq.ge))
  have hC_le : ∀ x y : C,
      valuation C x ≤ valuation C y ↔
        vM (x : AlgebraicClosure M) ≤ vM (y : AlgebraicClosure M) := fun x y ↦ by
    rw [← (valuation C).vle_iff_le, ← vM.vle_iff_le]
    exact ValuativeRel.comap_vle_iff (f := algebraMap C (AlgebraicClosure M))
  have hC_lt : ∀ x y : C,
      vM (x : AlgebraicClosure M) < vM (y : AlgebraicClosure M) →
        valuation C x < valuation C y := fun x y h ↦
    lt_of_le_of_ne ((hC_le x y).mpr h.le) fun heq ↦
      h.ne (le_antisymm h.le ((hC_le y x).mp heq.ge))
  have hbi_pos : ∀ i, 0 < vM (φ (b i : AlgebraicClosure K0)) := fun i ↦ by
    have hne : φ (b i : AlgebraicClosure K0) ≠ 0 :=
      (map_ne_zero φ).mpr (fun h ↦ hb.1 i (Subtype.ext h))
    exact lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff vM).mpr hne).symm
  have happ :=
    (isImmediate_iff_forall_exists_valuation_sub_lt (K := K0) (L := M)).mp himm
  refine (isImmediate_iff_forall_exists_valuation_sub_lt (K := K) (L := C)).mpr ?_
  intro z hz
  obtain ⟨c, hc_eq⟩ := exists_sum_lifted_basis_of_mem_compositum (K0 := K0) M K b z.2
  let tM : Fin (Module.finrank K0 K) → AlgebraicClosure M :=
    fun i ↦ ιM (c i) * φ (b i : AlgebraicClosure K0)
  have hz_val : vM (z : AlgebraicClosure M) = Finset.univ.sup fun i ↦ vM (tM i) := by
    rw [hc_eq]
    exact lifted_valuationBasis_independent (K0 := K0) M himm K (fun i ↦ b i) hb c
  have hz_pos : 0 < vM (z : AlgebraicClosure M) := by
    have hne : (z : AlgebraicClosure M) ≠ 0 := fun h ↦ hz (Subtype.ext h)
    exact lt_of_le_of_ne zero_le ((Valuation.ne_zero_iff vM).mpr hne).symm
  have hd_ex : ∀ i, ∃ d : K0,
      (c i = 0 → d = 0) ∧
      (c i ≠ 0 → valuation M (c i - algebraMap K0 M d) < valuation M (c i)) := by
    intro i
    by_cases hci : c i = 0
    · exact ⟨0, fun _ ↦ rfl, fun h ↦ (h hci).elim⟩
    · obtain ⟨d, hd⟩ := happ (c i) hci
      exact ⟨d, fun h ↦ (hci h).elim, fun _ ↦ hd⟩
  choose d hd0 hdlt using hd_ex
  let y : K := ∑ i, algebraMap K0 K (d i) * b i
  let diff : Fin (Module.finrank K0 K) → AlgebraicClosure M :=
    fun i ↦ ιM (c i - algebraMap K0 M (d i)) * φ (b i : AlgebraicClosure K0)
  have hy_val : ((algebraMap K C y : C) : AlgebraicClosure M) =
      ∑ i, ιM (algebraMap K0 M (d i)) * φ (b i : AlgebraicClosure K0) := by
    change φ (y : AlgebraicClosure K0) = _
    have hy_coe : (y : AlgebraicClosure K0) =
        ∑ i, algebraMap K0 (AlgebraicClosure K0) (d i) * (b i : AlgebraicClosure K0) := by
      change algebraMap K (AlgebraicClosure K0) y = _
      simp [y, map_sum, map_mul]
    rw [hy_coe, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, φ, ιM]
    rw [(algClosureLift (K0 := K0) M).commutes (d i),
      IsScalarTower.algebraMap_apply K0 M (AlgebraicClosure M)]
  have hdiff_eq : ((z - algebraMap K C y : C) : AlgebraicClosure M) = ∑ i, diff i := by
    change (z : AlgebraicClosure M) - ((algebraMap K C y : C) : AlgebraicClosure M) = _
    rw [hc_eq, hy_val, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [diff, map_sub, sub_mul, ιM, φ]
  have hdiff_lt : ∀ i, vM (diff i) < vM (z : AlgebraicClosure M) := by
    intro i
    by_cases hci : c i = 0
    · have h0 : diff i = 0 := by simp [diff, hci, hd0 i hci]
      rw [h0, map_zero]
      exact hz_pos
    · have hlt1 : vM (ιM (c i - algebraMap K0 M (d i))) < vM (ιM (c i)) :=
        hιM_lt _ _ (hdlt i hci)
      have hlt2 : vM (diff i) < vM (tM i) := by
        simp only [diff, tM, map_mul]
        exact mul_lt_mul_of_pos_right hlt1 (hbi_pos i)
      have hle : vM (tM i) ≤ vM (z : AlgebraicClosure M) := by
        rw [hz_val]
        exact Finset.le_sup (f := fun j ↦ vM (tM j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le hlt2 hle
  have hdiff_sum_lt : ∀ s : Finset (Fin (Module.finrank K0 K)),
      vM (∑ i ∈ s, diff i) < vM (z : AlgebraicClosure M) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, map_zero]
      exact hz_pos
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt (Valuation.map_add_le_max' vM _ _)
        (max_lt (hdiff_lt a) ih)
  refine ⟨y, hC_lt _ _ ?_⟩
  rw [hdiff_eq]
  exact hdiff_sum_lt Finset.univ

end ValuativeRel
