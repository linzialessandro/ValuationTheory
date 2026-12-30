/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_26Immediacy
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Relative algebraic closedness in Lemma 14.26

If `K0` is relatively algebraically closed in an immediate extension `M`,
and `K/K0` is finite and defectless, then `K` is relatively algebraically
closed in the compositum of `M` and `K`.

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

/-- Common Vandermonde descent for a finite separable defectless extension `K/K0`:
given an intermediate field `A` of `AlgebraicClosure M / K0` containing all elements
separable over `K0` and all `M`-conjugates of `x`, if elements of `M` whose image lies
in `A` come from `K0`, then `x` lies in the image of `K`. (Kuhlmann, Lemma 14.26) -/
theorem mem_image_of_mem_compositum_of_isSeparable_aux
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    [Algebra.IsSeparable K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K)
    (A : IntermediateField K0 (AlgebraicClosure M))
    (hA_sep : ∀ z : AlgebraicClosure M, IsSeparable K0 z → z ∈ A)
    (hA_closed : ∀ y : M,
      algebraMap M (AlgebraicClosure M) y ∈ A → y ∈ Set.range (algebraMap K0 M))
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K)
    (hA_conj : ∀ z : AlgebraicClosure M,
      (∀ f : Polynomial K0, Polynomial.aeval x f = 0 → Polynomial.aeval z f = 0) →
        z ∈ A) :
    ∃ y : K, algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) = x := by
  classical
  let φ := algClosureLift (K0 := K0) M
  let ιM := algebraMap M (AlgebraicClosure M)
  let C := compositumInAlgClosure (K0 := K0) M K
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K0 K
  have hα_int : IsIntegral K0 α := Algebra.IsSeparable.isIntegral K0 α
  let P : Polynomial K0 := minpoly K0 α
  have hP_sep : P.Separable := Algebra.IsSeparable.isSeparable K0 α
  have hP_monic : P.Monic := minpoly.monic hα_int
  have hP_deg : P.natDegree = Module.finrank K0 K := by
    have h1 := IntermediateField.adjoin.finrank hα_int
    have h2 : Module.finrank K0 K0⟮α⟯ = Module.finrank K0 K :=
      ((IntermediateField.equivOfEq hα).trans
        IntermediateField.topEquiv).toLinearEquiv.finrank_eq
    exact h1.symm.trans h2
  let αM : AlgebraicClosure M := φ (α : AlgebraicClosure K0)
  have hαM_mem : αM ∈ C := lift_mem_compositumInAlgClosure (K0 := K0) M K α
  have hαM_int : IsIntegral M αM :=
    (Algebra.IsAlgebraic.isAlgebraic (R := M) αM).isIntegral
  have hC_eq : M⟮αM⟯ = C := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.mpr hαM_mem
    · refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨y, hy, rfl⟩
      let yK : K := ⟨y, hy⟩
      have hadjK : (K0⟮α⟯).toSubalgebra = Algebra.adjoin K0 ({α} : Set K) :=
        IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun _ hz ↦ by
          rw [Set.mem_singleton_iff.mp hz]
          exact hα_int.isAlgebraic
      have hy_mem : yK ∈ Algebra.adjoin K0 ({α} : Set K) := by
        rw [← hadjK]
        change yK ∈ K0⟮α⟯
        rw [hα]
        trivial
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_mem
      obtain ⟨f, hf⟩ := hy_mem
      have hφ_eq : φ y = Polynomial.aeval αM f := by
        change (φ.comp K.val) yK = Polynomial.aeval ((φ.comp K.val) α) f
        have hf' : Polynomial.aeval α f = yK := hf
        rw [← hf', Polynomial.aeval_algHom_apply]
      have hval : (Polynomial.aeval (IntermediateField.AdjoinSimple.gen M αM)
          (f.map (algebraMap K0 M)) : AlgebraicClosure M) = Polynomial.aeval αM f := by
        change M⟮αM⟯.val (Polynomial.aeval (IntermediateField.AdjoinSimple.gen M αM)
          (f.map (algebraMap K0 M))) = Polynomial.aeval αM f
        rw [Polynomial.aeval_algHom_apply]
        rw [Polynomial.aeval_map_algebraMap]
        have hL :
            ((Polynomial.eval₂ (algebraMap K0 M⟮αM⟯)
              (IntermediateField.AdjoinSimple.gen M αM) f : M⟮αM⟯) :
              AlgebraicClosure M) =
            Polynomial.eval₂ (algebraMap K0 (AlgebraicClosure M)) αM f := by
          exact Polynomial.hom_eval₂ f (algebraMap K0 M⟮αM⟯)
            M⟮αM⟯.val.toRingHom (IntermediateField.AdjoinSimple.gen M αM)
        have hR : φ (Polynomial.aeval (α : AlgebraicClosure K0) f) =
            Polynomial.eval₂ (algebraMap K0 (AlgebraicClosure M)) αM f := by
          rw [Polynomial.aeval_def]
          have := Polynomial.hom_eval₂ f (algebraMap K0 (AlgebraicClosure K0))
            φ.toRingHom (α : AlgebraicClosure K0)
          change φ.toRingHom (Polynomial.eval₂
            (algebraMap K0 (AlgebraicClosure K0)) (α : AlgebraicClosure K0) f) = _
          rw [this]
          refine Polynomial.eval₂_congr ?_ ?_ rfl
          · ext a
            change φ (algebraMap K0 (AlgebraicClosure K0) a) =
              algebraMap K0 (AlgebraicClosure M) a
            rw [φ.commutes a]
          · rfl
        exact hL.trans hR.symm
      change φ y ∈ M⟮αM⟯
      rw [hφ_eq, ← hval]
      exact (Polynomial.aeval (IntermediateField.AdjoinSimple.gen M αM)
        (f.map (algebraMap K0 M))).2
  let pb := IntermediateField.adjoin.powerBasis hαM_int
  have hmin_eq : minpoly M αM = P.map (algebraMap K0 M) := by
    have haeval : Polynomial.aeval αM (P.map (algebraMap K0 M)) = 0 := by
      rw [Polynomial.aeval_map_algebraMap]
      change Polynomial.aeval ((φ.comp K.val) α) P = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hdvd : minpoly M αM ∣ P.map (algebraMap K0 M) := minpoly.dvd M αM haeval
    obtain ⟨b, hb⟩ := exists_valuationBasis_in_intermediate (K0 := K0) K hdef
    have hli :=
      linearIndependent_lifted_valuationBasis (K0 := K0) M himm K (fun i ↦ b i) hb
    let bM : Fin (Module.finrank K0 K) → M⟮αM⟯ :=
      fun i ↦ ⟨φ (b i : AlgebraicClosure K0),
        hC_eq ▸ lift_mem_compositumInAlgClosure (K0 := K0) M K (b i)⟩
    have hliM : LinearIndependent M bM :=
      LinearIndependent.of_comp M⟮αM⟯.val.toLinearMap hli
    have hle_deg : P.natDegree ≤ (minpoly M αM).natDegree := by
      have hcard := pb.basis.card_le_card_of_linearIndependent hliM
      simpa [pb, hP_deg] using hcard
    obtain ⟨q, hq⟩ := hdvd
    have hPM_monic : (P.map (algebraMap K0 M)).Monic := hP_monic.map (algebraMap K0 M)
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hPM_monic.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have h1 : (P.map (algebraMap K0 M)).natDegree =
          (minpoly M αM).natDegree + q.natDegree := by
        rw [hq, Polynomial.natDegree_mul (minpoly.ne_zero hαM_int) hq_ne]
      rw [Polynomial.natDegree_map] at h1
      omega
    have hq_eq : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq_lc : q.coeff 0 = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hPM_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
        (minpoly.monic hαM_int).leadingCoeff, one_mul, hq_eq,
        Polynomial.leadingCoeff_C] at hlc
      exact hlc.symm
    rw [hq, hq_eq, hq_lc, map_one, mul_one]
  let xM : M⟮αM⟯ := ⟨x, hC_eq.symm ▸ hx⟩
  let c : Fin pb.dim → M := fun i ↦ pb.basis.repr xM i
  have hxM_eq : xM = ∑ i : Fin pb.dim, c i • pb.gen ^ (i : ℕ) := by
    have h := (pb.basis.sum_repr xM).symm
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [pb.basis_eq_pow]
  have hP_splits : (P.map (algebraMap K0 (AlgebraicClosure M))).Splits :=
    IsAlgClosed.splits _
  have hcard : Fintype.card (P.rootSet (AlgebraicClosure M)) = pb.dim := by
    rw [Polynomial.card_rootSet_eq_natDegree hP_sep hP_splits]
    change P.natDegree = (minpoly M αM).natDegree
    rw [hmin_eq, Polynomial.natDegree_map]
  let e : P.rootSet (AlgebraicClosure M) ≃ Fin pb.dim :=
    Fintype.equivFinOfCardEq hcard
  let β : Fin pb.dim → AlgebraicClosure M := fun j ↦ (e.symm j : AlgebraicClosure M)
  have hβ_inj : Function.Injective β := Subtype.val_injective.comp e.symm.injective
  have hβ_root : ∀ j, Polynomial.aeval (β j) P = 0 :=
    fun j ↦ Polynomial.aeval_eq_zero_of_mem_rootSet (e.symm j).2
  have hβ_sep : ∀ j, IsSeparable K0 (β j) :=
    fun j ↦ hP_sep.of_dvd (minpoly.dvd K0 (β j) (hβ_root j))
  have hβ_min : ∀ j, Polynomial.aeval (β j) (minpoly M pb.gen) = 0 := by
    intro j
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
      hmin_eq, Polynomial.aeval_map_algebraMap]
    exact hβ_root j
  let τ : Fin pb.dim → (M⟮αM⟯ →ₐ[M] AlgebraicClosure M) :=
    fun j ↦ pb.lift (β j) (hβ_min j)
  have hτ_eval : ∀ j, τ j xM = ∑ i : Fin pb.dim, ιM (c i) * (β j) ^ (i : ℕ) := by
    intro j
    conv_lhs => rw [hxM_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Algebra.smul_def, map_pow, PowerBasis.lift_gen]
  have hw_mem : ∀ j, τ j xM ∈ A := by
    intro j
    refine hA_conj (τ j xM) fun f hfx ↦ ?_
    have hfxM : Polynomial.aeval xM (f.map (algebraMap K0 M)) = 0 := by
      apply Subtype.ext
      change M⟮αM⟯.val (Polynomial.aeval xM (f.map (algebraMap K0 M))) = 0
      rw [← Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap]
      exact hfx
    have hτf : Polynomial.aeval (τ j xM) (f.map (algebraMap K0 M)) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hfxM, map_zero]
    rwa [Polynomial.aeval_map_algebraMap] at hτf
  let βA : Fin pb.dim → A := fun j ↦ ⟨β j, hA_sep (β j) (hβ_sep j)⟩
  let wA : Fin pb.dim → A := fun j ↦ ⟨τ j xM, hw_mem j⟩
  let VA : Matrix (Fin pb.dim) (Fin pb.dim) A := Matrix.vandermonde βA
  let V : Matrix (Fin pb.dim) (Fin pb.dim) (AlgebraicClosure M) := Matrix.vandermonde β
  have hV_eq : A.val.toRingHom.mapMatrix VA = V := by
    ext j i
    change A.val (VA j i) = V j i
    simp [VA, V, βA, Matrix.vandermonde_apply]
  let cM : Fin pb.dim → AlgebraicClosure M := fun i ↦ ιM (c i)
  have hV_mulVec : Matrix.mulVec V cM = fun j ↦ τ j xM := by
    ext j
    rw [hτ_eval j]
    simp only [Matrix.mulVec, dotProduct, V, cM, Matrix.vandermonde_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hV_det_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj
  have hdet_val : A.val VA.det = V.det := by
    change A.val.toRingHom VA.det = V.det
    rw [RingHom.map_det, hV_eq]
  have hadj_eq : A.val.toRingHom.mapMatrix VA.adjugate = V.adjugate := by
    rw [RingHom.map_adjugate, hV_eq]
  have hmul : Matrix.mulVec V.adjugate (fun j ↦ τ j xM) = V.det • cM := by
    rw [← hV_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  have hmul_val :
      ∀ i, A.val (Matrix.mulVec VA.adjugate wA i) =
        Matrix.mulVec V.adjugate (fun j ↦ τ j xM) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A.val (VA.adjugate i j) = V.adjugate i j := by
      have := congrFun (congrFun hadj_eq i) j
      simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using this
    rw [hij]
    rfl
  have hc_range : ∀ i : Fin pb.dim, c i ∈ Set.range (algebraMap K0 M) := by
    intro i
    refine hA_closed (c i) ?_
    let a_i : A := Matrix.mulVec VA.adjugate wA i * VA.det⁻¹
    have hcM_eq : cM i = A.val a_i := by
      apply mul_left_cancel₀ hV_det_ne
      have hrow := congrFun hmul i
      simp only [Pi.smul_apply, smul_eq_mul] at hrow
      rw [← hrow, ← hmul_val i]
      rw [show A.val a_i = A.val (Matrix.mulVec VA.adjugate wA i) * V.det⁻¹ by
        simp [a_i, map_mul, map_inv₀, hdet_val]]
      rw [mul_left_comm, mul_inv_cancel₀ hV_det_ne, mul_one]
    change cM i ∈ A
    rw [hcM_eq]
    exact a_i.2
  choose d hd using hc_range
  refine ⟨∑ i : Fin pb.dim, algebraMap K0 K (d i) * α ^ (i : ℕ), ?_⟩
  have hcoe : ((∑ i : Fin pb.dim, algebraMap K0 K (d i) * α ^ (i : ℕ) : K) :
      AlgebraicClosure K0) =
      ∑ i : Fin pb.dim, algebraMap K0 (AlgebraicClosure K0) (d i) *
        (α : AlgebraicClosure K0) ^ (i : ℕ) := by
    change algebraMap K (AlgebraicClosure K0) _ = _
    simp [map_sum, map_mul, map_pow]
  rw [hcoe, map_sum]
  have hx_sum : x = ∑ i : Fin pb.dim, ιM (c i) * αM ^ (i : ℕ) := by
    have h := congrArg M⟮αM⟯.val hxM_eq
    rw [map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [map_smul, Algebra.smul_def, map_pow]
    rfl
  rw [hx_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, map_pow, (algClosureLift (K0 := K0) M).commutes (d i),
    IsScalarTower.algebraMap_apply K0 M (AlgebraicClosure M), hd i]

/-- Separable case of `mem_image_of_isAlgebraic_of_mem_compositum`:
if `K/K0` is finite, separable, and defectless, then every element of the compositum
that is algebraic over `K0` already lies in the image of `K`. (Kuhlmann, Lemma 14.26) -/
theorem mem_image_of_isAlgebraic_of_mem_compositum_of_isSeparable
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (hclosed : ∀ x : M, IsAlgebraic K0 x → x ∈ Set.range (algebraMap K0 M))
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    [Algebra.IsSeparable K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K)
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K)
    (halg : IsAlgebraic K0 x) :
    ∃ y : K, algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) = x := by
  let A : IntermediateField K0 (AlgebraicClosure M) :=
    Subalgebra.IsAlgebraic.toIntermediateField
      (S := integralClosure K0 (AlgebraicClosure M))
      (fun _ hz ↦
        ((mem_integralClosure_iff (R := K0) (A := AlgebraicClosure M)).mp hz).isAlgebraic)
  refine mem_image_of_mem_compositum_of_isSeparable_aux (K0 := K0) M himm K hdef A
    (fun z hz ↦ show z ∈ integralClosure K0 (AlgebraicClosure M) from
      (mem_integralClosure_iff (R := K0) (A := AlgebraicClosure M)).mpr hz.isIntegral)
    (fun y hy ↦ ?_) hx (fun z hz ↦ ?_)
  · refine hclosed y ?_
    have hy_mem :
        algebraMap M (AlgebraicClosure M) y ∈ integralClosure K0 (AlgebraicClosure M) := hy
    have hy_int : IsIntegral K0 (algebraMap M (AlgebraicClosure M) y) :=
      (mem_integralClosure_iff (R := K0) (A := AlgebraicClosure M)).mp hy_mem
    obtain ⟨f, hf0, hfy⟩ := hy_int.isAlgebraic
    refine ⟨f, hf0, (algebraMap M (AlgebraicClosure M)).injective ?_⟩
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂,
      ← IsScalarTower.algebraMap_eq K0 M (AlgebraicClosure M), ← Polynomial.aeval_def]
    exact hfy
  · obtain ⟨f, hf0, hfx⟩ := halg
    have hz_alg : IsAlgebraic K0 z := ⟨f, hf0, hz f hfx⟩
    exact show z ∈ integralClosure K0 (AlgebraicClosure M) from
      (mem_integralClosure_iff (R := K0) (A := AlgebraicClosure M)).mpr hz_alg.isIntegral

/-- Separable-extension case of `mem_image_of_isSeparable_of_mem_compositum`.
(Kuhlmann, Lemma 14.26) -/
theorem mem_image_of_isSeparable_of_mem_compositum_of_isSeparable
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (hclosed : ∀ y : M, IsSeparable K0 y → y ∈ Set.range (algebraMap K0 M))
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    [Algebra.IsSeparable K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K)
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K)
    (hsep : IsSeparable K0 x) :
    ∃ y : K, algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) = x := by
  refine mem_image_of_mem_compositum_of_isSeparable_aux (K0 := K0) M himm K hdef
    (separableClosure K0 (AlgebraicClosure M))
    (fun _ hz ↦ mem_separableClosure_iff.mpr hz)
    (fun y hy ↦ hclosed y (IsSeparable.tower_bot (mem_separableClosure_iff.mp hy)))
    hx (fun z hz ↦ ?_)
  refine mem_separableClosure_iff.mpr ?_
  exact Polynomial.Separable.of_dvd hsep
    (minpoly.dvd K0 z (hz (minpoly K0 x) (minpoly.aeval K0 x)))


end ValuativeRel
