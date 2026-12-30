/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_49Density
public import ValuationTheory.Tame.Theorem14_49Completion
public import ValuationTheory.Tame.Corollary6_10
public import ValuationTheory.Tame.MaximalHenselian
public import ValuationTheory.Ostrowski.Sum
public import ValuationTheory.Tame.CoarseningImmediate

/-!
# Maximal-by-finite non-henselian fields (Kuhlmann, §14.14, Theorem 14.49)

If `(K, v)` is maximal-by-finite and not henselian, then:
1. the henselization `(K(√-1), v)` is a maximal immediate extension of `(K, v)`;
2. `(K, henselianPart v)` is maximal;
3. if `henselianPart v` is nontrivial, then `(K, v)` is complete;
4. if `henselianPart v` is trivial, then `(K, v)` is almost maximal.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Theorem 14.49.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel

universe u

namespace ValuativeRel

/-- A valued field is maximal-by-finite if it is not maximal, but some finite extension
is maximal (Kuhlmann, §14.14). -/
def IsMaximalByFinite (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ¬ IsMaximalField K ∧ ∃ (L : IntermediateField K (AlgebraicClosure K)),
    FiniteDimensional K L ∧ ∃ vL : extensions K L, @IsMaximalField L _ vL.1

/-- A valued field is almost maximal if its completion is maximal (Kuhlmann, §14.14). -/
def IsAlmostMaximal (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  letI := valuativeUniformSpace K
  IsMaximalField (Completion K)

/-- A maximal-by-finite non-henselian field is henselian-by-finite
(Kuhlmann, §14.14, Theorem 14.49). -/
lemma isHenselianByFinite_of_isMaximalByFinite {K : Type u} [Field K] [ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K) : IsHenselianByFinite K := by
  obtain ⟨-, L, hfin, vL, hL⟩ := h
  let := vL.1
  exact ⟨hnh, L, hfin, vL, hL.isHenselian⟩

/-- A maximal finite extension of a maximal-by-finite field receives a valuation-preserving
embedding of the henselization (Kuhlmann, §14.14, Theorem 14.49). -/
lemma exists_henselization_algHom_of_isMaximalByFinite {K : Type u} [Field K]
    [v : ValuativeRel K] (h : IsMaximalByFinite K) :
    ∃ (L : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K L)
      (vL : extensions K L) (_ : @IsMaximalField L _ vL.1)
      (ψ : Henselization K →ₐ[K] L),
        @ValuativeRel.comap (Henselization K) L _ _ vL.1 ψ.toRingHom =
          Henselization.inst K := by
  obtain ⟨-, L, hfin, vL, hL⟩ := h
  have : FiniteDimensional K L := hfin
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let w : extensions K (AlgebraicClosure K) := chooseExtensionToAlgClosure L vL
  have hwL : @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
      (algebraMap L (AlgebraicClosure K)) = vL.1 :=
    comap_chooseExtensionToAlgClosure L vL
  have hLhens :
      letI := @ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
        (algebraMap L (AlgebraicClosure K))
      IsHenselian L := by
    let := vL.1
    exact hwL.symm ▸ hL.isHenselian
  obtain ⟨φ, hφ, -⟩ :=
    existsUnique_algHom_of_isHenselian_intermediateField
      (defaultExtension K) w L hLhens
  let ψ : Henselization K →ₐ[K] L :=
    φ.comp (Henselization.equivDefault K).toAlgHom
  refine ⟨L, hfin, vL, hL, ψ, ?_⟩
  ext x y
  rw [@ValuativeRel.comap_vle_iff (Henselization K) L _ _ vL.1]
  have hLft : vL.1.vle (ψ x) (ψ y) ↔
      w.1.vle (algebraMap L (AlgebraicClosure K) (ψ x))
        (algebraMap L (AlgebraicClosure K) (ψ y)) := by
    rw [← hwL]
    exact (@ValuativeRel.comap_vle_iff L (AlgebraicClosure K) _ _ w.1
      (algebraMap L (AlgebraicClosure K)) (ψ x) (ψ y))
  have hφvle : w.1.vle (algebraMap L (AlgebraicClosure K) (ψ x))
      (algebraMap L (AlgebraicClosure K) (ψ y)) ↔
        (Henselization.inst K).vle x y := by
    have h := congrArg
      (fun u : ValuativeRel (henselization (defaultExtension K)) ↦
        u.vle x y) hφ
    refine Iff.trans
      (@ValuativeRel.comap_vle_iff L (AlgebraicClosure K) _ _ w.1
        (algebraMap L (AlgebraicClosure K)) (ψ x) (ψ y)).symm
      (Iff.trans
        (@ValuativeRel.comap_vle_iff
          (henselization (defaultExtension K)) L _ _
          (@ValuativeRel.comap L (AlgebraicClosure K) _ _ w.1
            (algebraMap L (AlgebraicClosure K)))
          φ.toRingHom x y).symm
        h.to_iff)
  exact hLft.trans hφvle

/-- The henselization of a maximal-by-finite non-henselian field is maximal
(Kuhlmann, §14.14, Theorem 14.49(1)). -/
theorem isMaximalField_henselization_of_isMaximalByFinite
    {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K) :
    IsMaximalField (Henselization K) := by
  have hHBF := isHenselianByFinite_of_isMaximalByFinite h hnh
  obtain ⟨L, hfin, vL, hL, ψ, hψ⟩ :=
    exists_henselization_algHom_of_isMaximalByFinite h
  let := vL.1
  have : FiniteDimensional K L := hfin
  let : Algebra (Henselization K) L := ψ.toRingHom.toAlgebra
  have : IsScalarTower K (Henselization K) L :=
    .of_algebraMap_eq fun k ↦ (ψ.commutes k).symm
  have : FiniteDimensional (Henselization K) L :=
    FiniteDimensional.right K (Henselization K) L
  have : ValuativeExtension (Henselization K) L := ⟨fun x y ↦ by
    let := Henselization.inst K
    have h := congrArg (fun u : ValuativeRel (Henselization K) ↦ u.vle x y) hψ
    rw [ValuativeRel.comap_vle_iff] at h
    exact h.to_iff⟩
  have : Subsingleton (extensions (Henselization K) L) :=
    IsHenselian.subsingleton_extensions
  have hdef : IsDefectlessIn (Henselization K) L :=
    (isDefectless_henselization_of_mem_extensions hHBF
      ⟨Henselization.inst K, (@mem_extensions K (Henselization K) _ _ _ v _).mpr
        (Henselization.instValuativeExtension K)⟩).isDefectlessIn L
  exact corollary6_10_of_isDefectlessIn hdef hL

/-- The henselian part of a maximal-by-finite non-henselian field is maximal
(Kuhlmann, §14.14, Theorem 14.49(2)). -/
theorem isMaximalField_henselianPart_of_isMaximalByFinite
    {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K) :
    @IsMaximalField K _ (henselianPart v) := by
  have hHBF := isHenselianByFinite_of_isMaximalByFinite h hnh
  have hKh : IsMaximalField (Henselization K) :=
    isMaximalField_henselization_of_isMaximalByFinite h hnh
  obtain ⟨-, -, vhKh, hvKh_vh, -, -, -⟩ :=
    isRealClosed_and_isAlgClosed_henselianPart hHBF
  have hKh_vh : @IsMaximalField (Henselization K) _ vhKh.1 :=
    @IsMaximalField.of_isCoarsening (Henselization K) _
      (Henselization.inst K) vhKh.1 hKh hvKh_vh
  have : FiniteDimensional K (Henselization K) :=
    finiteDimensional_henselization_of_isHenselianByFinite hHBF
  have hVE : @ValuativeExtension K (Henselization K) _ _ (henselianPart v)
      vhKh.1 _ :=
    (@mem_extensions K (Henselization K) _ _ _ (henselianPart v) vhKh.1).mp
      vhKh.2
  have hcz : CharZero (letI := henselianPart v; 𝓀[K]) :=
    (isRealClosed_and_isAlgClosed_henselianPart hHBF).2.1
  have hsub : Subsingleton
      (@extensions K (Henselization K) _ _ _ (henselianPart v)) :=
    @IsHenselian.subsingleton_extensions K (Henselization K) _ _ _ _
      (henselianPart v) (isHenselian_henselianPart v)
  have hdef : @IsDefectlessIn K (Henselization K) _ _ _ (henselianPart v) :=
    @isDefectlessIn_of_charZero_residueField K (Henselization K)
      inferInstance inferInstance inferInstance
      (finiteDimensional_henselization_of_isHenselianByFinite hHBF)
      (henselianPart v) hcz
  exact @corollary6_10_of_isDefectlessIn K (Henselization K)
    inferInstance inferInstance inferInstance
    (henselianPart v) vhKh.1 hVE
    (finiteDimensional_henselization_of_isHenselianByFinite hHBF)
    hsub hdef hKh_vh

/-- Completeness of a maximal-by-finite non-henselian field when the henselian part
is nontrivial (Kuhlmann, §14.14, Theorem 14.49(3)). -/
theorem completeSpace_of_isMaximalByFinite_of_not_isTrivial_henselianPart
    {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K)
    (hnt : ¬ IsTrivial (henselianPart v)) :
    letI := valuativeUniformSpace K
    CompleteSpace K :=
  completeSpace_of_completeSpace_of_isCoarsening (isCoarsening_henselianPart v) hnt
    (@completeSpace_of_isMaximalField K _ (henselianPart v)
      (isMaximalField_henselianPart_of_isMaximalByFinite h hnh))

/-- Almost maximality of a maximal-by-finite non-henselian field when the henselian
part is trivial (Kuhlmann, §14.14, Theorem 14.49(4)). -/
theorem isAlmostMaximal_of_isMaximalByFinite_of_isTrivial_henselianPart
    {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K)
    (htriv : IsTrivial (henselianPart v)) :
    IsAlmostMaximal K := by
  have hHBF := isHenselianByFinite_of_isMaximalByFinite h hnh
  have hKh : IsMaximalField (Henselization K) :=
    isMaximalField_henselization_of_isMaximalByFinite h hnh
  have hdense := isDenseIn_henselization_of_isTrivial_henselianPart hHBF htriv
  have hcomp : letI := valuativeUniformSpace (Henselization K);
      CompleteSpace (Henselization K) :=
    completeSpace_of_isMaximalField hKh
  obtain ⟨e, -, hev⟩ :=
    exists_completion_ringEquiv_of_isDenseIn_of_completeSpace
      (Henselization.isImmediate K) hdense hcomp
  intro M _ _ _ _ himm
  let := valuativeUniformSpace K
  let : Algebra (Henselization K) M :=
    ((algebraMap (Completion K) M).comp e.symm.toRingHom).toAlgebra
  have : ValuativeExtension (Henselization K) M := ⟨fun a b ↦ by
    change algebraMap (Completion K) M (e.symm a) ≤ᵥ
        algebraMap (Completion K) M (e.symm b) ↔ a ≤ᵥ b
    rw [ValuativeExtension.vle_iff_vle (A := Completion K) (B := M)]
    refine (hev (e.symm a) (e.symm b)).trans ?_
    simp⟩
  have himmKh : ValuativeExtension.IsImmediate (Henselization K) M := by
    refine (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := Henselization K) (L := M)).mpr fun a ha ↦ ?_
    obtain ⟨c, hc⟩ := (isImmediate_iff_forall_exists_valuation_sub_lt
      (K := Completion K) (L := M)).mp himm a ha
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, map_zero, sub_zero] at hc
      exact (lt_irrefl _ hc)
    obtain ⟨d, hd0, hd⟩ := exists_coe_valuation_eq hc0
    obtain ⟨k, hk⟩ := exists_coe_sub_lt c
      (Units.mk0 (valuation K d) ((valuation K).ne_zero_iff.mpr hd0))
    have hck : valuation (Completion K) (c - (k : Completion K)) <
        valuation (Completion K) c := by
      rw [hd]
      simpa using hk
    have hckM : valuation M (algebraMap (Completion K) M c -
        algebraMap (Completion K) M (k : Completion K)) <
          valuation M (algebraMap (Completion K) M c) := by
      rw [← map_sub, ← ValuativeExtension.mapValueGroupWithZero_valuation,
        ← ValuativeExtension.mapValueGroupWithZero_valuation]
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono
        (A := Completion K) (B := M)).lt_iff_lt.mpr hck
    have hcval : valuation M (algebraMap (Completion K) M c) = valuation M a := by
      have hswap : valuation M (algebraMap (Completion K) M c - a) <
          valuation M a := by
        rwa [Valuation.map_sub_swap]
      rw [show algebraMap (Completion K) M c =
          a + (algebraMap (Completion K) M c - a) by ring]
      exact Valuation.map_add_eq_of_lt_left (valuation M) hswap
    refine ⟨e (k : Completion K), ?_⟩
    have hkM : algebraMap (Henselization K) M (e (k : Completion K)) =
        algebraMap (Completion K) M (k : Completion K) := by
      change algebraMap (Completion K) M (e.symm (e (k : Completion K))) =
        algebraMap (Completion K) M (k : Completion K)
      simp
    rw [hkM]
    have : valuation M (a - algebraMap (Completion K) M (k : Completion K)) <
        valuation M a := by
      have hsum : a - algebraMap (Completion K) M (k : Completion K) =
          (a - algebraMap (Completion K) M c) +
            (algebraMap (Completion K) M c -
              algebraMap (Completion K) M (k : Completion K)) := by ring
      rw [hsum]
      refine (valuation M).map_add_lt hc ?_
      rwa [hcval] at hckM
    exact this
  have hsurj := hKh M himmKh
  intro z
  obtain ⟨x, hx⟩ := hsurj z
  exact ⟨e.symm x, hx⟩

/-- **Kuhlmann, §14.14, Theorem 14.49**. If `(K, v)` is maximal-by-finite and not
henselian, then the henselization is a maximal immediate extension, the henselian
part is maximal, a nontrivial henselian part implies completeness, and a trivial
henselian part implies almost maximality. -/
theorem theorem14_49 {K : Type u} [Field K] [v : ValuativeRel K]
    (h : IsMaximalByFinite K) (hnh : ¬ IsHenselian K) :
    IsMaximalField (Henselization K) ∧
      ValuativeExtension.IsImmediate K (Henselization K) ∧
        (Module.finrank K (Henselization K) = 2 ∧
          ∃ i : Henselization K, i ^ 2 = -1 ∧
            IntermediateField.adjoin K ({i} : Set (Henselization K)) = ⊤) ∧
          @IsMaximalField K _ (henselianPart v) ∧
            (¬ IsTrivial (henselianPart v) →
              (letI := valuativeUniformSpace K; CompleteSpace K)) ∧
              (IsTrivial (henselianPart v) → IsAlmostMaximal K) := by
  have hHBF := isHenselianByFinite_of_isMaximalByFinite h hnh
  refine ⟨isMaximalField_henselization_of_isMaximalByFinite h hnh,
    Henselization.isImmediate K, henselization_eq_adjoin_sqrt_neg_one hHBF,
    isMaximalField_henselianPart_of_isMaximalByFinite h hnh, ?_, ?_⟩
  · exact fun hnt ↦
      completeSpace_of_isMaximalByFinite_of_not_isTrivial_henselianPart h hnh hnt
  · exact fun htriv ↦
      isAlmostMaximal_of_isMaximalByFinite_of_isTrivial_henselianPart h hnh htriv

end ValuativeRel

end
