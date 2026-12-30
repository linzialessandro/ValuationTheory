/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PthRootValuation
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Frobenius images of finite subextensions of `K^{1/p}`

The isomorphism `K^{1/p} ≃+* K` sends a finite intermediate field of
`K^{1/p} / K` to a finite intermediate field of `K / K^p`, preserving degree.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The image in `K` of a subset of `K^{1/p}` under Frobenius. (Kuhlmann, Lemma 14.1) -/
def frobeniusImageSet (L : IntermediateField K (AlgebraicClosure K))
    (_hL : L ≤ pthRootField K) : Set K :=
  { y | ∃ x : pthRootField K, (x : AlgebraicClosure K) ∈ L ∧
      pthRootFieldEquiv x = y }

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem mem_frobeniusImageSet {L : IntermediateField K (AlgebraicClosure K)}
    {hL : L ≤ pthRootField K} {y : K} :
    y ∈ frobeniusImageSet L hL ↔
      ∃ x : pthRootField K, (x : AlgebraicClosure K) ∈ L ∧
        pthRootFieldEquiv x = y :=
  Iff.rfl

/-- The Frobenius image of a subextension of `K^{1/p} / K` is a subextension of
`K / K^p`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    IntermediateField (pthPowers K p) K where
  carrier := frobeniusImageSet L hL
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x * y, ?_, ?_⟩
    · exact mul_mem hx hy
    · exact map_mul _ _ _
  one_mem' := ⟨1, one_mem _, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  algebraMap_mem' := by
    intro r
    obtain ⟨c, hc⟩ := (frobeniusEquivPthPowers (K := K) (p := p)).surjective r
    refine ⟨algebraMap K (pthRootField K) c, ?_, ?_⟩
    · exact L.algebraMap_mem c
    · rw [pthRootFieldEquiv_algebraMap, ← hc]
      rfl
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x⁻¹, inv_mem hx, map_inv₀ _ _⟩

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem mem_frobeniusImage {L : IntermediateField K (AlgebraicClosure K)}
    {hL : L ≤ pthRootField K} {y : K} :
    y ∈ frobeniusImage L hL ↔ y ∈ frobeniusImageSet L hL :=
  Iff.rfl

/-- A chosen Frobenius preimage of an element of the image field. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusPreimage
    {L : IntermediateField K (AlgebraicClosure K)}
    {hL : L ≤ pthRootField K} (y : frobeniusImage L hL) : L :=
  ⟨(Classical.choose y.2).1, (Classical.choose_spec y.2).1⟩

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobeniusPreimage_spec
    {L : IntermediateField K (AlgebraicClosure K)}
    {hL : L ≤ pthRootField K} (y : frobeniusImage L hL) :
    pthRootFieldEquiv (Classical.choose y.2) = y.1 :=
  (Classical.choose_spec y.2).2

/-- Frobenius identifies a finite subextension of `K^{1/p}` with its image.
(Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageEquiv
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    L ≃ frobeniusImage L hL where
  toFun x :=
    ⟨pthRootFieldEquiv ⟨x.1, hL x.2⟩, ⟨⟨x.1, hL x.2⟩, x.2, rfl⟩⟩
  invFun := frobeniusPreimage
  left_inv x := by
    apply Subtype.ext
    let y : frobeniusImage L hL :=
      ⟨pthRootFieldEquiv ⟨x.1, hL x.2⟩, ⟨⟨x.1, hL x.2⟩, x.2, rfl⟩⟩
    have hx : pthRootFieldEquiv (Classical.choose y.2) =
        pthRootFieldEquiv ⟨x.1, hL x.2⟩ :=
      frobeniusPreimage_spec y
    have hinj : Classical.choose y.2 = ⟨x.1, hL x.2⟩ :=
      (pthRootFieldEquiv (K := K) (p := p)).injective hx
    exact congrArg (fun z : pthRootField K ↦ (z : AlgebraicClosure K)) hinj
  right_inv y := by
    apply Subtype.ext
    exact frobeniusPreimage_spec y

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobeniusImageEquiv_apply
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) (x : L) :
    ((frobeniusImageEquiv L hL x : frobeniusImage L hL) : K) =
      pthRootFieldEquiv ⟨x.1, hL x.2⟩ :=
  rfl

/-- The image of a `K`-basis of `L ≤ K^{1/p}` under Frobenius. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageBasisFun
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L] :
    Fin (Module.finrank K L) → frobeniusImage L hL :=
  fun i ↦ frobeniusImageEquiv L hL (Module.finBasis K L i)

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobenius_sum_smul
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L]
    (c : Fin (Module.finrank K L) → K) :
    pthRootFieldEquiv
        ⟨((∑ i, c i • Module.finBasis K L i : L) : AlgebraicClosure K),
          hL (∑ i, c i • Module.finBasis K L i).2⟩ =
      ∑ i, c i ^ p *
        ((frobeniusImageBasisFun L hL i : frobeniusImage L hL) : K) := by
  let s : pthRootField K :=
    ⟨((∑ i, c i • Module.finBasis K L i : L) : AlgebraicClosure K),
      hL (∑ i, c i • Module.finBasis K L i).2⟩
  have hs : s = ∑ i, algebraMap K (pthRootField K) (c i) *
      ⟨(Module.finBasis K L i : AlgebraicClosure K),
        hL (Module.finBasis K L i).2⟩ := by
    apply Subtype.ext
    change ((∑ i, c i • Module.finBasis K L i : L) : AlgebraicClosure K) = _
    simp [Algebra.smul_def]
  change pthRootFieldEquiv s = _
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, pthRootFieldEquiv_algebraMap, frobeniusImageBasisFun,
    frobeniusImageEquiv_apply]

/-- The image of a finite subextension of `K^{1/p}` is finite over `K^p`, of the
same degree. (Kuhlmann, Lemma 14.1) -/
theorem finrank_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L] :
    FiniteDimensional (pthPowers K p) (frobeniusImage L hL) ∧
      Module.finrank (pthPowers K p) (frobeniusImage L hL) =
        Module.finrank K L := by
  classical
  let b' := frobeniusImageBasisFun L hL
  have hspan : Submodule.span (pthPowers K p) (Set.range b') = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    let x := (frobeniusImageEquiv L hL).symm y
    let c := (Module.finBasis K L).repr x
    have hx : x = ∑ i, c i • Module.finBasis K L i :=
      ((Module.finBasis K L).sum_repr x).symm
    have hy : y = ∑ i, (⟨c i ^ p, ⟨c i, rfl⟩⟩ : pthPowers K p) • b' i := by
      apply Subtype.ext
      have hyx : (y : K) =
          pthRootFieldEquiv ⟨(x : AlgebraicClosure K), hL x.2⟩ := by
        have := congrArg (fun z : frobeniusImage L hL ↦ (z : K))
          ((frobeniusImageEquiv L hL).apply_symm_apply y)
        exact this.symm
      rw [hyx, hx, frobenius_sum_smul]
      simp [Algebra.smul_def, b']
      rfl
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent (pthPowers K p) b' := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    let c : Fin (Module.finrank K L) → K := fun i ↦
      (frobeniusEquivPthPowers (K := K) (p := p)).symm (d i)
    have hc : ∑ i, c i • Module.finBasis K L i = 0 := by
      apply (frobeniusImageEquiv L hL).injective
      apply Subtype.ext
      have hmap := frobenius_sum_smul L hL c
      have hpow : ∀ j, c j ^ p = (d j : K) := fun j ↦
        congrArg Subtype.val
          ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply (d j))
      have hsum :
          ∑ i, algebraMap (pthPowers K p) K (d i) *
            ((b' i : frobeniusImage L hL) : K) = 0 := by
        have := congrArg (fun z : frobeniusImage L hL ↦ (z : K)) hd
        simpa [Algebra.smul_def] using this
      change pthRootFieldEquiv
          ⟨((∑ i, c i • Module.finBasis K L i : L) : AlgebraicClosure K), _⟩ =
        pthRootFieldEquiv ⟨((0 : L) : AlgebraicClosure K), _⟩
      rw [hmap]
      simp_rw [hpow]
      convert hsum
      · rfl
      · exact map_zero _
    have hci : c i = 0 :=
      (Fintype.linearIndependent_iff.mp
        (Module.finBasis K L).linearIndependent) c hc i
    apply Subtype.ext
    have hpow : c i ^ p = (d i : K) :=
      congrArg Subtype.val
        ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply (d i))
    rw [← hpow, hci, zero_pow (Nat.Prime.ne_zero (Fact.out : p.Prime))]
    rfl
  have hbasis : Module.Basis (Fin (Module.finrank K L)) (pthPowers K p)
      (frobeniusImage L hL) :=
    Module.Basis.mk hli hspan.ge
  refine ⟨Module.Finite.of_basis hbasis, ?_⟩
  rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]

/-- Finite-dimensionality of the Frobenius image. -/
instance finiteDimensional_frobeniusImage
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) [FiniteDimensional K L] :
    FiniteDimensional (pthPowers K p) (frobeniusImage L hL) :=
  (finrank_frobeniusImage L hL).1

/-- The preimage in `K^{1/p}` of a subextension of `K / K^p`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusPreimageField
    (M : IntermediateField (pthPowers K p) K) :
    IntermediateField K (AlgebraicClosure K) where
  carrier :=
    { x | ∃ y : pthRootField K, (y : AlgebraicClosure K) = x ∧
        pthRootFieldEquiv y ∈ M }
  mul_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x * y, rfl, by simpa [map_mul] using mul_mem hx hy⟩
  one_mem' := ⟨1, rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    exact ⟨x + y, rfl, by simpa [map_add] using add_mem hx hy⟩
  zero_mem' := ⟨0, rfl, by simp⟩
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap K (pthRootField K) c, rfl, ?_⟩
    rw [pthRootFieldEquiv_algebraMap]
    exact M.algebraMap_mem ⟨c ^ p, ⟨c, rfl⟩⟩
  inv_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    exact ⟨x⁻¹, rfl, by simpa [map_inv₀] using inv_mem hx⟩

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem frobeniusPreimageField_le_pthRootField
    (M : IntermediateField (pthPowers K p) K) :
    frobeniusPreimageField M ≤ pthRootField K := by
  intro x hx
  obtain ⟨y, rfl, _⟩ := hx
  exact y.2

/-- Helper for Kuhlmann Lemma 14.1. -/
theorem mem_frobeniusPreimageField
    {M : IntermediateField (pthPowers K p) K} {x : AlgebraicClosure K} :
    x ∈ frobeniusPreimageField M ↔
      ∃ y : pthRootField K, (y : AlgebraicClosure K) = x ∧
        pthRootFieldEquiv y ∈ M :=
  Iff.rfl

/-- Frobenius sends the preimage of `M` back onto `M`. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImage_preimageField
    (M : IntermediateField (pthPowers K p) K) :
    frobeniusImage (frobeniusPreimageField M)
        (frobeniusPreimageField_le_pthRootField M) = M := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, hz, hzM⟩ := hx
    have hxz : x = z := Subtype.ext hz.symm
    have : pthRootFieldEquiv z = y := by
      rw [← hxz, hxy]
    rwa [this] at hzM
  · intro hy
    refine ⟨pthRootFieldEquiv.symm y, ?_, ?_⟩
    · exact ⟨pthRootFieldEquiv.symm y, rfl, by
        simpa using hy⟩
    · exact pthRootFieldEquiv.apply_symm_apply y

/-- The preimage of the Frobenius image of `L` is `L`. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusPreimageField_image
    (L : IntermediateField K (AlgebraicClosure K))
    (hL : L ≤ pthRootField K) :
    frobeniusPreimageField (frobeniusImage L hL) = L := by
  ext x
  constructor
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨z, hz, hzy⟩ := hy
    have : y = z := (pthRootFieldEquiv (K := K) (p := p)).injective hzy.symm
    rwa [this]
  · intro hx
    exact ⟨⟨x, hL hx⟩, rfl, ⟨⟨x, hL hx⟩, hx, rfl⟩⟩

/-- A `K^p`-basis of `M` pulls back to a spanning family of the preimage. (Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_frobeniusPreimageField
    (M : IntermediateField (pthPowers K p) K)
    [FiniteDimensional (pthPowers K p) M] :
    FiniteDimensional K (frobeniusPreimageField M) := by
  classical
  let hL := frobeniusPreimageField_le_pthRootField (K := K) (p := p) M
  let b := Module.finBasis (pthPowers K p) M
  let a : Fin (Module.finrank (pthPowers K p) M) → frobeniusPreimageField M :=
    fun i ↦
      ⟨(pthRootFieldEquiv.symm (b i : K) : AlgebraicClosure K),
        ⟨pthRootFieldEquiv.symm (b i : K), rfl, by
          simp [(b i).2]⟩⟩
  have hspan : Submodule.span K (Set.range a) = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨y, hy, hyM⟩ := x.2
    let m : M := ⟨pthRootFieldEquiv y, hyM⟩
    have hm : m = ∑ i, b.repr m i • b i := (b.sum_repr m).symm
    -- Write `y` as a `K`-linear combination of the pulled-back basis.
    have hy_eq : y = ∑ i,
        algebraMap K (pthRootField K)
            ((frobeniusEquivPthPowers (K := K) (p := p)).symm (b.repr m i)) *
          pthRootFieldEquiv.symm (b i : K) := by
      apply (pthRootFieldEquiv (K := K) (p := p)).injective
      have hsum :
          pthRootFieldEquiv
              (∑ i, algebraMap K (pthRootField K)
                  ((frobeniusEquivPthPowers (K := K) (p := p)).symm
                    (b.repr m i)) *
                pthRootFieldEquiv.symm (b i : K)) =
            ∑ i, algebraMap (pthPowers K p) K (b.repr m i) * (b i : K) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, pthRootFieldEquiv_algebraMap,
          pthRootFieldEquiv.apply_symm_apply]
        exact congrArg (fun t : K ↦ t * (b i : K))
          (congrArg Subtype.val
            ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply
              (b.repr m i)))
      rw [hsum]
      have hmK : (m : K) =
          ∑ i, algebraMap (pthPowers K p) K (b.repr m i) * (b i : K) := by
        simpa [Algebra.smul_def] using congrArg Subtype.val hm
      exact (show pthRootFieldEquiv y = (m : K) from rfl).trans hmK
    have hx_eq : x = ∑ i,
        ((frobeniusEquivPthPowers (K := K) (p := p)).symm (b.repr m i)) •
          a i := by
      apply Subtype.ext
      have hxcoe : (x : AlgebraicClosure K) = (y : AlgebraicClosure K) :=
        hy.symm
      rw [hxcoe, hy_eq]
      have hleft :
          ((∑ i, algebraMap K (pthRootField K)
              ((frobeniusEquivPthPowers (K := K) (p := p)).symm
                (b.repr m i)) *
            pthRootFieldEquiv.symm (b i : K) : pthRootField K) :
              AlgebraicClosure K) =
            ∑ i, algebraMap K (AlgebraicClosure K)
                ((frobeniusEquivPthPowers (K := K) (p := p)).symm
                  (b.repr m i)) *
              ((pthRootFieldEquiv.symm (b i : K) : pthRootField K) :
                AlgebraicClosure K) := by
        simp
      have hright :
          ((∑ i, ((frobeniusEquivPthPowers (K := K) (p := p)).symm
              (b.repr m i)) • a i : frobeniusPreimageField M) :
              AlgebraicClosure K) =
            ∑ i, algebraMap K (AlgebraicClosure K)
                ((frobeniusEquivPthPowers (K := K) (p := p)).symm
                  (b.repr m i)) *
              (a i : AlgebraicClosure K) := by
        simp [Algebra.smul_def]
      rw [hleft, hright]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨hspan ▸ Submodule.fg_span (Set.finite_range a)⟩

end ValuativeRel
