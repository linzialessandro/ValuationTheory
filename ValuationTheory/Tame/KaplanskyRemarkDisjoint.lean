/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KaplanskyRemarkA4Gal

/-!
# Linear disjointness of the `A₄` extension from the `2`-closure

The degree-`12` splitting field of `X⁴ + t X + t` meets the `2`-closure
trivially, hence remains of degree `12` after base change. This produces the
separable extension that violates `(KAP3)` in Kuhlmann, §13.11.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11.
-/

@[expose] public section

open Polynomial
open scoped IntermediateField

noncomputable section

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Identification of the Galois group with the alternating group on the roots. -/
noncomputable def a4GalEquivAlternating :
    (a4SplittingField ≃ₐ[F4t] a4SplittingField) ≃*
      alternatingGroup (a4Poly.rootSet a4SplittingField) :=
  (MonoidHom.ofInjective a4GalRootHom_injective).trans
    (MulEquiv.subgroupCongr range_a4GalRootHom_eq_alternating)

lemma a4_no_intermediate_finrank_two
    (M : IntermediateField F4t a4SplittingField)
    [FiniteDimensional F4t M]
    (hM : Module.finrank F4t M = 2) : False := by
  have hidx : M.fixingSubgroup.index = 2 := by
    have hfin := IntermediateField.finrank_eq_fixingSubgroup_index
      (F := F4t) (E' := a4SplittingField) M
    rw [← hfin, hM]
  let H : Subgroup (alternatingGroup (a4Poly.rootSet a4SplittingField)) :=
    M.fixingSubgroup.map a4GalEquivAlternating.toMonoidHom
  have hH : H.index = 2 := by
    have := Subgroup.index_map_equiv (H := M.fixingSubgroup)
      a4GalEquivAlternating
    exact this.trans hidx
  exact alternating_rootSet_no_index_two H hH

lemma a4_no_normal_finrank_four
    (M : IntermediateField F4t a4SplittingField)
    [FiniteDimensional F4t M] [Normal F4t M]
    (hM : Module.finrank F4t M = 4) : False := by
  have : Algebra.IsSeparable F4t M :=
    Algebra.IsSeparable.of_algHom (F := F4t) (E := M)
      (E' := a4SplittingField) M.val
  have : IsGalois F4t M := ⟨⟩
  have hidx : M.fixingSubgroup.index = 4 := by
    have hfin := IntermediateField.finrank_eq_fixingSubgroup_index
      (F := F4t) (E' := a4SplittingField) M
    rw [← hfin, hM]
  have hcard : Nat.card M.fixingSubgroup = 3 := by
    have hmul := Subgroup.card_mul_index M.fixingSubgroup
    rw [hidx, card_gal_a4SplittingField] at hmul
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) (by omega)
  let H : Subgroup (alternatingGroup (a4Poly.rootSet a4SplittingField)) :=
    M.fixingSubgroup.map a4GalEquivAlternating.toMonoidHom
  have hHcard : Nat.card H = 3 := by
    rw [← hcard]
    exact (Nat.card_congr
      (Subgroup.equivMapOfInjective M.fixingSubgroup
        a4GalEquivAlternating.toMonoidHom
        a4GalEquivAlternating.injective).toEquiv).symm
  have hHnorm : H.Normal :=
    Subgroup.Normal.map inferInstance _
      a4GalEquivAlternating.surjective
  exact alternating_rootSet_no_normal_card_three H hHcard

instance : FiniteDimensional F4t a4SplittingField :=
  IsSplittingField.finiteDimensional a4SplittingField a4Poly

instance : Algebra.IsAlgebraic F4t a4SplittingField :=
  Algebra.IsAlgebraic.of_finite F4t a4SplittingField

/-- Image of the `A₄` splitting field in the algebraic closure. -/
noncomputable def a4Field : IntermediateField F4t f4tAlgClosure :=
  (IsAlgClosed.lift : a4SplittingField →ₐ[F4t] f4tAlgClosure).fieldRange

noncomputable def a4FieldEquiv :
    a4SplittingField ≃ₐ[F4t] a4Field :=
  (IsAlgClosed.lift : a4SplittingField →ₐ[F4t] f4tAlgClosure).equivFieldRange

lemma finrank_a4Field : Module.finrank F4t a4Field = 12 := by
  rw [← a4FieldEquiv.toLinearEquiv.finrank_eq, finrank_a4SplittingField]

instance : FiniteDimensional F4t a4Field :=
  a4FieldEquiv.toLinearEquiv.finiteDimensional

instance : IsGalois F4t a4Field :=
  IsGalois.of_algEquiv a4FieldEquiv

/-- The `2`-closure, viewed as an intermediate field of `𝔽₄(t)`. -/
noncomputable def twoClosureOverF4t : IntermediateField F4t f4tAlgClosure :=
  twoClosure.restrictScalars F4t

lemma two_pow_finrank_of_mem_twoClosure {x : f4tAlgClosure}
    (hx : x ∈ twoClosure) (hsep : IsSeparable F4t x) :
    ∃ n, Module.finrank F4t F4t⟮x⟯ = 2 ^ n := by
  obtain ⟨E, hE, hxE⟩ := exists_twoExtension_of_mem_twoClosure hx
  have := hE.1
  have := hE.2.1
  have hle : f4tPerfect⟮x⟯ ≤ E :=
    IntermediateField.adjoin_simple_le_iff.2 hxE
  have hdvd : Module.finrank f4tPerfect f4tPerfect⟮x⟯ ∣
      Module.finrank f4tPerfect E :=
    IntermediateField.finrank_dvd_of_le_right hle
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 hE.2.2
  have hEfin : Module.finrank f4tPerfect E = 2 ^ n := by
    rwa [← IsGalois.card_aut_eq_finrank]
  obtain ⟨m, _, hm⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).1 (hEfin ▸ hdvd)
  refine ⟨m, ?_⟩
  rwa [← finrank_adjoin_perfect_eq_of_separable hsep]

/-- The `A₄` field meets the `2`-closure only in the base field.
(Kuhlmann, §13.11) -/
lemma a4Field_inf_twoClosure :
    a4Field ⊓ twoClosureOverF4t = ⊥ := by
  classical
  let I : IntermediateField F4t f4tAlgClosure :=
    a4Field ⊓ twoClosureOverF4t
  have : FiniteDimensional F4t I := inferInstance
  have : Algebra.IsSeparable F4t I :=
    Algebra.IsSeparable.of_algHom (F := F4t) (E := I) (E' := a4Field)
      (IntermediateField.inclusion (inf_le_left : I ≤ a4Field))
  by_contra hne
  have hpos : 1 < Module.finrank F4t I := by
    have hne1 : Module.finrank F4t I ≠ 1 :=
      mt IntermediateField.finrank_eq_one_iff.1 hne
    have : 0 < Module.finrank F4t I := Module.finrank_pos
    omega
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F4t I
  have hαK : (α : f4tAlgClosure) ∈ twoClosure :=
    (IntermediateField.mem_restrictScalars _).1
      ((inf_le_right : I ≤ twoClosureOverF4t) α.property)
  have hsep : IsSeparable F4t (α : f4tAlgClosure) :=
    IsSeparable.map I.val I.val.injective
      (Algebra.IsSeparable.isSeparable F4t α)
  obtain ⟨n, hn⟩ := two_pow_finrank_of_mem_twoClosure hαK hsep
  have hdeg : Module.finrank F4t I = 2 ^ n := by
    have hprim : Module.finrank F4t I = (minpoly F4t α).natDegree := by
      rw [← IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := F4t) α), hα,
        IntermediateField.finrank_top']
    have hαdeg :
        (minpoly F4t (α : f4tAlgClosure)).natDegree = 2 ^ n := by
      rw [← IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := F4t)
          (α : f4tAlgClosure))]
      exact hn
    have hmin : minpoly F4t α = minpoly F4t (α : f4tAlgClosure) :=
      (minpoly.algHom_eq I.val I.val.injective α).symm
    rw [hprim, hmin, hαdeg]
  have hdvd12 : Module.finrank F4t I ∣ 12 := by
    have := IntermediateField.finrank_dvd_of_le_right
      (inf_le_left : I ≤ a4Field)
    rwa [finrank_a4Field] at this
  let Ires : IntermediateField F4t a4Field :=
    I.restrict (inf_le_left : I ≤ a4Field)
  let I' : IntermediateField F4t a4SplittingField :=
    Ires.map a4FieldEquiv.symm.toAlgHom
  have hIres : Module.finrank F4t Ires = Module.finrank F4t I :=
    (I.restrictAlgEquiv (inf_le_left : I ≤ a4Field)).toLinearEquiv.finrank_eq.symm
  have hI' : Module.finrank F4t I' = Module.finrank F4t I := by
    rw [← hIres]
    exact (Ires.equivMap a4FieldEquiv.symm.toAlgHom).toLinearEquiv.finrank_eq.symm
  have : Normal F4t a4Field := inferInstance
  have : Normal F4t twoClosureOverF4t := by
    change Normal F4t (twoClosure.restrictScalars F4t)
    infer_instance
  have hNormalI : Normal F4t I := by
    change Normal F4t ↥(a4Field ⊓ twoClosureOverF4t)
    infer_instance
  have hnle : n ≤ 2 ∨ n = 3 := by
    have hle : 2 ^ n ≤ 12 := Nat.le_of_dvd (by decide) (hdeg ▸ hdvd12)
    have : n ≤ 3 := by
      by_contra h
      have : 4 ≤ n := by omega
      have : 16 ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) this
      omega
    omega
  rcases hnle with hn2 | hn3
  · interval_cases n
    · rw [hdeg] at hpos
      simp at hpos
    · have : FiniteDimensional F4t I' := inferInstance
      exact a4_no_intermediate_finrank_two I' (by rw [hI', hdeg]; norm_num)
    · have : FiniteDimensional F4t I' := inferInstance
      have : Normal F4t I := hNormalI
      have : Normal F4t Ires :=
        Normal.of_algEquiv (I.restrictAlgEquiv inf_le_left)
      have : Normal F4t I' :=
        Normal.of_algEquiv (Ires.equivMap a4FieldEquiv.symm.toAlgHom)
      exact a4_no_normal_finrank_four I' (by rw [hI', hdeg]; norm_num)
  · rw [hdeg, hn3] at hdvd12
    exact (by decide : ¬ 8 ∣ 12) hdvd12

/-- A finite Galois extension that meets an algebraic extension trivially is
linearly disjoint from it. -/
lemma linearDisjoint_of_inf_eq_bot
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (A B : IntermediateField F Ω)
    [IsGalois F A] [FiniteDimensional F A] [Algebra.IsAlgebraic F B]
    (hinf : A ⊓ B = ⊥) : A.LinearDisjoint B := by
  classical
  refine IntermediateField.LinearDisjoint.of_basis_left
    (Module.finBasis F A) ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  -- Reduce a dependence over `B` to a finite subextension of `B`.
  let coeffs : Finset Ω := s.image fun j ↦ (g j : Ω)
  have hcoeffB : ∀ x ∈ coeffs, x ∈ B := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
    exact (g j).property
  let C : IntermediateField F Ω := IntermediateField.adjoin F (coeffs : Set Ω)
  have hCB : C ≤ B := IntermediateField.adjoin_le_iff.2 hcoeffB
  have : FiniteDimensional F C :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦
      (Algebra.IsIntegral.isIntegral (R := F)
        (⟨x, hcoeffB x hx⟩ : B)).map
        (IsScalarTower.toAlgHom F B Ω)
  have hinfC : A ⊓ C = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have : x ∈ A ⊓ B := ⟨hx.1, hCB hx.2⟩
    rwa [hinf] at this
  have hLD : A.LinearDisjoint C :=
    IntermediateField.LinearDisjoint.of_inf_eq_bot hinfC
  have hgC : ∀ j ∈ s, (g j : Ω) ∈ C := fun j hj ↦
    IntermediateField.subset_adjoin F _ (Finset.mem_image.2 ⟨j, hj, rfl⟩)
  let gC : Fin (Module.finrank F A) → C := fun j ↦
    if hj : j ∈ s then ⟨g j, hgC j hj⟩ else 0
  have hsum : ∑ j ∈ s, gC j • ((Module.finBasis F A j : A) : Ω) = 0 := by
    have hterm : ∀ j ∈ s,
        gC j • ((Module.finBasis F A j : A) : Ω) =
          (g j : Ω) * ((Module.finBasis F A j : A) : Ω) := by
      intro j hj
      simp [gC, hj, Algebra.smul_def]
    rw [Finset.sum_congr rfl hterm]
    simpa [Algebra.smul_def] using hg
  have hli : LinearIndependent C
      (fun j ↦ ((Module.finBasis F A j : A) : Ω)) :=
    hLD.linearIndependent_left (Module.finBasis F A).linearIndependent
  have hzero : gC i = 0 :=
    (linearIndependent_iff'.1 hli) s gC hsum i hi
  have hgi : (g i : Ω) = (gC i : Ω) := by simp [gC, hi]
  apply Subtype.ext
  rw [hgi, hzero]
  rfl

/-- Adjoining the `A₄` field to the `2`-closure gives a degree-`12` extension.
(Kuhlmann, §13.11) -/
theorem finrank_adjoin_a4Field_twoClosure :
    Module.finrank twoClosure
      (IntermediateField.adjoin twoClosure (a4Field : Set f4tAlgClosure)) =
      12 := by
  have hLD : a4Field.LinearDisjoint twoClosureOverF4t :=
    linearDisjoint_of_inf_eq_bot a4Field twoClosureOverF4t
      a4Field_inf_twoClosure
  have hrank :=
    IntermediateField.LinearDisjoint.adjoin_rank_eq_rank_left_of_isAlgebraic
      hLD (Or.inl inferInstance)
  -- `twoClosure` and `twoClosureOverF4t` have the same carrier, so the
  -- adjunctions and ranks agree.
  have hrank' : Module.rank twoClosure
      (IntermediateField.adjoin twoClosure (a4Field : Set f4tAlgClosure)) =
      (12 : Cardinal) := by
    -- Same carrier as the adjunction over `twoClosureOverF4t`.
    change Module.rank twoClosureOverF4t
      (IntermediateField.adjoin twoClosureOverF4t
        (a4Field : Set f4tAlgClosure)) = 12
    have hrankF : Module.rank F4t a4Field = 12 := by
      rw [← Module.finrank_eq_rank', finrank_a4Field]
      simp
    rw [hrank, hrankF]
  have hlt : Module.rank twoClosure
      (IntermediateField.adjoin twoClosure (a4Field : Set f4tAlgClosure)) <
      Cardinal.aleph0 := by
    rw [hrank']
    exact Cardinal.natCast_lt_aleph0
  have : FiniteDimensional twoClosure
      (IntermediateField.adjoin twoClosure (a4Field : Set f4tAlgClosure)) := by
    rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff]
    exact hlt
  apply Nat.cast_injective (R := Cardinal)
  rw [Module.finrank_eq_rank', hrank']
  simp

end

end
