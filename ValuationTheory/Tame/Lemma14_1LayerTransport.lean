/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Layer
public import ValuationTheory.Tame.Lemma14_1

/-!
# Transport of defectlessness between consecutive `p`-th root layers

A finite layer over `K^{1/p^{n+1}}` is defectless if and only if its Frobenius
image is defectless over `K^{1/p^n}`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [ValuativeRel K] in
/-- The image of a layer is purely inseparable over `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem isPurelyInseparable_frobeniusLayerImage
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    (hLn : L ≤ pthRootIterate (K := K) (p := p) (n + 2)) :
    IsPurelyInseparable (pthRootIterate (K := K) (p := p) n)
      (frobeniusLayerImage (p := p) n hFL) := by
  let F := pthRootIterate (K := K) (p := p) n
  let Lφ := frobeniusLayerImage (p := p) n hFL
  have : CharP (AlgebraicClosure K) p :=
    charP_algebraicClosure (K := K) (p := p)
  have : ExpChar Lφ p :=
    expChar_of_injective_algebraMap (algebraMap F Lφ).injective p
  rw [isPurelyInseparable_iff_pow_mem F p]
  intro x
  have hx : (x : AlgebraicClosure K) ∈
      pthRootIterate (K := K) (p := p) (n + 1) :=
    frobeniusLayerImage_le_pthRootIterate hFL hLn x.2
  have hpow : (x : AlgebraicClosure K) ^ p ∈ F :=
    pow_mem_pthRootIterate_of_mem_succ hx
  refine ⟨1, ⟨(x : AlgebraicClosure K) ^ p, hpow⟩, ?_⟩
  apply Subtype.ext
  simp

/-- Restricted valuation on a Frobenius layer image. (Kuhlmann, Lemma 14.1) -/
@[instance_reducible]
noncomputable def frobeniusLayerImageValuativeRel
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    letI := algebraicClosureValuativeRel K
    ValuativeRel (frobeniusLayerImage (p := p) n hFL) :=
  letI := algebraicClosureValuativeRel K
  ValuativeRel.comap
    (algebraMap (frobeniusLayerImage (p := p) n hFL)
      (AlgebraicClosure K))

/-- The layer image is a valuative extension of `K^{1/p^n}`. (Kuhlmann, Lemma 14.1) -/
theorem valuativeExtension_frobeniusLayerImage
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel
      (pthRootIterate (K := K) (p := p) n)
    letI := frobeniusLayerImageValuativeRel (p := p) hFL
    ValuativeExtension (pthRootIterate (K := K) (p := p) n)
      (frobeniusLayerImage (p := p) n hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
  let := frobeniusLayerImageValuativeRel (p := p) hFL
  refine ⟨fun a b ↦ ?_⟩
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

omit [ValuativeRel K] in
/-- The layer image is finite over `K^{1/p^n}` when the original layer is finite.
(Kuhlmann, Lemma 14.1) -/
theorem finiteDimensional_frobeniusLayerImage
    {n : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    [FiniteDimensional (pthRootIterate (K := K) (p := p) (n + 1))
      (IntermediateField.extendScalars hFL)] :
    FiniteDimensional (pthRootIterate (K := K) (p := p) n)
      (frobeniusLayerImage (p := p) n hFL) := by
  let F := pthRootIterate (K := K) (p := p) (n + 1)
  let Fφ := frobeniusImageSubfield (p := p) F
  let Lφ := frobeniusImageOver (p := p) hFL
  have : FiniteDimensional Fφ Lφ := (finrank_frobeniusImageOver hFL).1
  let b := Module.finBasis Fφ Lφ
  let e := frobeniusImageIterateEquiv (K := K) (p := p) n
  let b' : Fin (Module.finrank Fφ Lφ) →
      frobeniusLayerImage (p := p) n hFL :=
    fun i ↦ ⟨(b i : AlgebraicClosure K), (b i).2⟩
  have hspan : Submodule.span (pthRootIterate (K := K) (p := p) n)
      (Set.range b') = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    let yφ : Lφ := ⟨y.1, y.2⟩
    have hy : yφ = ∑ i, b.repr yφ i • b i := (b.sum_repr yφ).symm
    have hy' : y = ∑ i, e (b.repr yφ i) • b' i := by
      apply Subtype.ext
      have hcoe := congrArg (fun z : Lφ ↦ (z : AlgebraicClosure K)) hy
      have hsum : (y : AlgebraicClosure K) =
          ∑ i, algebraMap Fφ (AlgebraicClosure K) (b.repr yφ i) *
            ((b i : Lφ) : AlgebraicClosure K) := by
        simpa [Algebra.smul_def] using hcoe
      have hcoeff : ∀ i,
          algebraMap (pthRootIterate (K := K) (p := p) n)
              (AlgebraicClosure K) (e (b.repr yφ i)) =
            algebraMap Fφ (AlgebraicClosure K) (b.repr yφ i) := by
        intro i
        rfl
      have hright :
          ((∑ i, e (b.repr yφ i) • b' i :
              frobeniusLayerImage (p := p) n hFL) :
            AlgebraicClosure K) =
          ∑ i, algebraMap (pthRootIterate (K := K) (p := p) n)
              (AlgebraicClosure K) (e (b.repr yφ i)) *
            ((b i : Lφ) : AlgebraicClosure K) := by
        change algebraMap (frobeniusLayerImage (p := p) n hFL)
            (AlgebraicClosure K)
            (∑ i, e (b.repr yφ i) • b' i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [b', Algebra.smul_def]
      change (y : AlgebraicClosure K) =
        ((∑ i, e (b.repr yφ i) • b' i :
            frobeniusLayerImage (p := p) n hFL) :
          AlgebraicClosure K)
      rw [hsum, hright]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoeff]
    rw [hy']
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact Module.Finite.of_fg_top <|
    (Submodule.fg_def.mpr ⟨Set.range b', Set.finite_range b', hspan⟩)

end ValuativeRel
