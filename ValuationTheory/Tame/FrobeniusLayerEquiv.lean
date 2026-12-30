/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.AlgebraicClosureFrobenius
public import ValuationTheory.Tame.RelativeDefectless

/-!
# Frobenius equivalences of intermediate fields

Frobenius identifies an intermediate field `F` with its image, and identifies a
finite extension `L / F` with the image extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- Frobenius identifies `F` with its image subfield. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageSubfieldEquiv
    (F : IntermediateField K (AlgebraicClosure K)) :
    F ≃+* frobeniusImageSubfield (p := p) F where
  toFun x :=
    ⟨(x : AlgebraicClosure K) ^ p,
      (mem_frobeniusImageSubfield (p := p)).mpr ⟨x, x.2, rfl⟩⟩
  invFun y :=
    ⟨(algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm y.1, by
      have hy : (y : AlgebraicClosure K) ∈
          frobeniusImageSubfield (p := p) F := y.2
      obtain ⟨x, hx, hxy⟩ := (mem_frobeniusImageSubfield (p := p)).mp hy
      have : (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm y.1 =
          x := by
        apply (algebraicClosureFrobeniusEquiv (K := K) (p := p)).injective
        rw [RingEquiv.apply_symm_apply, ← hxy]
        rfl
      rwa [this]⟩
  left_inv x := by
    apply Subtype.ext
    change (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm
        ((x : AlgebraicClosure K) ^ p) = x
    exact (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm_apply_apply x
  right_inv y := by
    apply Subtype.ext
    change ((algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm
        (y : AlgebraicClosure K)) ^ p = y
    exact (algebraicClosureFrobeniusEquiv (K := K) (p := p)).apply_symm_apply y
  map_mul' x y := by
    apply Subtype.ext
    simp [mul_pow]
  map_add' x y := by
    apply Subtype.ext
    have : CharP (AlgebraicClosure K) p :=
      charP_algebraicClosure (K := K) (p := p)
    simp [add_pow_char]

/-- Frobenius identifies `L` with its image over the image of `F`. (Kuhlmann, Lemma 14.1) -/
noncomputable def frobeniusImageOverEquiv
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) :
    L ≃+* frobeniusImageOver (p := p) hFL where
  toFun x :=
    ⟨(x : AlgebraicClosure K) ^ p,
      (mem_frobeniusImageSubfield (p := p)).mpr ⟨x, x.2, rfl⟩⟩
  invFun y :=
    ⟨(algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm y.1, by
      have hy : (y : AlgebraicClosure K) ∈
          frobeniusImageSubfield (p := p) L := y.2
      obtain ⟨x, hx, hxy⟩ := (mem_frobeniusImageSubfield (p := p)).mp hy
      have : (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm y.1 =
          x := by
        apply (algebraicClosureFrobeniusEquiv (K := K) (p := p)).injective
        rw [RingEquiv.apply_symm_apply, ← hxy]
        rfl
      rwa [this]⟩
  left_inv x := by
    apply Subtype.ext
    change (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm
        ((x : AlgebraicClosure K) ^ p) = x
    exact (algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm_apply_apply x
  right_inv y := by
    apply Subtype.ext
    change ((algebraicClosureFrobeniusEquiv (K := K) (p := p)).symm
        (y : AlgebraicClosure K)) ^ p = y
    exact (algebraicClosureFrobeniusEquiv (K := K) (p := p)).apply_symm_apply y
  map_mul' x y := by
    apply Subtype.ext
    simp [mul_pow]
  map_add' x y := by
    apply Subtype.ext
    have : CharP (AlgebraicClosure K) p :=
      charP_algebraicClosure (K := K) (p := p)
    simp [add_pow_char]

/-- The Frobenius equivalences commute with the inclusions. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusImageOverEquiv_inclusion
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) (c : F) :
    frobeniusImageOverEquiv (p := p) hFL (IntermediateField.inclusion hFL c) =
      algebraMap (frobeniusImageSubfield (p := p) F)
        (frobeniusImageOver (p := p) hFL)
        (frobeniusImageSubfieldEquiv (p := p) F c) := by
  apply Subtype.ext
  rfl

/-- Reinterpret an element of `L`, viewed over `F`, as an element of `L`. (Kuhlmann, Lemma 14.1) -/
def extendScalarsElt
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    (x : IntermediateField.extendScalars hFL) : L :=
  ⟨x.1, x.2⟩

/-- Reinterpret an element of `L` as an element of `L` viewed over `F`. (Kuhlmann, Lemma 14.1) -/
def toExtendScalars
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L) (x : L) :
    IntermediateField.extendScalars hFL :=
  ⟨x.1, x.2⟩

/-- The image extension has the same degree as the original extension. (Kuhlmann, Lemma 14.1) -/
theorem finrank_frobeniusImageOver
    {F L : IntermediateField K (AlgebraicClosure K)} (hFL : F ≤ L)
    [FiniteDimensional F (IntermediateField.extendScalars hFL)] :
    FiniteDimensional (frobeniusImageSubfield (p := p) F)
        (frobeniusImageOver (p := p) hFL) ∧
      Module.finrank (frobeniusImageSubfield (p := p) F)
          (frobeniusImageOver (p := p) hFL) =
        Module.finrank F (IntermediateField.extendScalars hFL) := by
  classical
  let L₀ := IntermediateField.extendScalars hFL
  let b := Module.finBasis F L₀
  let b' : Fin (Module.finrank F L₀) → frobeniusImageOver (p := p) hFL :=
    fun i ↦ frobeniusImageOverEquiv (p := p) hFL (extendScalarsElt hFL (b i))
  have hspan : Submodule.span (frobeniusImageSubfield (p := p) F)
      (Set.range b') = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    let x := toExtendScalars hFL
      ((frobeniusImageOverEquiv (p := p) hFL).symm y)
    let c := b.repr x
    have hx : x = ∑ i, c i • b i := (b.sum_repr x).symm
    have hy : y = ∑ i,
        frobeniusImageSubfieldEquiv (p := p) F (c i) • b' i := by
      apply Subtype.ext
      have hyx : (y : AlgebraicClosure K) =
          ((x : L₀) : AlgebraicClosure K) ^ p := by
        have := (frobeniusImageOverEquiv (p := p) hFL).apply_symm_apply y
        exact (congrArg Subtype.val this).symm
      have hcoe : ((x : L₀) : AlgebraicClosure K) =
          ∑ i, ((c i : F) : AlgebraicClosure K) *
            ((b i : L₀) : AlgebraicClosure K) := by
        have := congrArg (fun z : L₀ ↦ (z : AlgebraicClosure K)) hx
        simpa [Algebra.smul_def] using this
      rw [hyx, hcoe]
      have : CharP (AlgebraicClosure K) p :=
        charP_algebraicClosure (K := K) (p := p)
      have hpow := sum_pow_char (p := p) (R := AlgebraicClosure K)
        Finset.univ
        (fun i ↦ ((c i : F) : AlgebraicClosure K) *
          ((b i : L₀) : AlgebraicClosure K))
      rw [hpow]
      have hright :
          ((∑ i, frobeniusImageSubfieldEquiv (p := p) F (c i) • b' i :
              frobeniusImageOver (p := p) hFL) : AlgebraicClosure K) =
            ∑ i, (((c i : F) : AlgebraicClosure K) *
              ((b i : L₀) : AlgebraicClosure K)) ^ p := by
        change (algebraMap (frobeniusImageOver (p := p) hFL)
            (AlgebraicClosure K)
            (∑ i, frobeniusImageSubfieldEquiv (p := p) F (c i) • b' i)) =
          ∑ i, (((c i : F) : AlgebraicClosure K) *
            ((b i : L₀) : AlgebraicClosure K)) ^ p
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hci :
            algebraMap (frobeniusImageSubfield (p := p) F)
                (AlgebraicClosure K)
                (frobeniusImageSubfieldEquiv (p := p) F (c i)) =
              ((c i : F) : AlgebraicClosure K) ^ p :=
          rfl
        simp [b', frobeniusImageOverEquiv, extendScalarsElt,
          Algebra.smul_def, mul_pow, hci]
      rw [hright]
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent (frobeniusImageSubfield (p := p) F) b' := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let gF : Fin (Module.finrank F L₀) → F := fun j ↦
      (frobeniusImageSubfieldEquiv (p := p) F).symm (g j)
    have hsum : ∑ j ∈ s, gF j • b j = 0 := by
      apply Subtype.ext
      have hpow : (∑ j ∈ s, ((gF j : F) : AlgebraicClosure K) *
            ((b j : L₀) : AlgebraicClosure K)) ^ p = 0 := by
        have : CharP (AlgebraicClosure K) p :=
          charP_algebraicClosure (K := K) (p := p)
        rw [sum_pow_char (p := p) s
          (fun j ↦ ((gF j : F) : AlgebraicClosure K) *
            ((b j : L₀) : AlgebraicClosure K))]
        have hg' := congrArg
          (fun z : frobeniusImageOver (p := p) hFL ↦
            (z : AlgebraicClosure K)) hg
        have hterm : ∀ j,
            (((gF j : F) : AlgebraicClosure K) *
              ((b j : L₀) : AlgebraicClosure K)) ^ p =
            algebraMap (frobeniusImageSubfield (p := p) F)
                (AlgebraicClosure K) (g j) *
              ((b' j : frobeniusImageOver (p := p) hFL) :
                AlgebraicClosure K) := by
          intro j
          have hgF : algebraMap (frobeniusImageSubfield (p := p) F)
              (AlgebraicClosure K) (g j) =
              ((gF j : F) : AlgebraicClosure K) ^ p := by
            have := congrArg Subtype.val
              ((frobeniusImageSubfieldEquiv (p := p) F).apply_symm_apply
                (g j))
            change ((g j : frobeniusImageSubfield (p := p) F) :
                AlgebraicClosure K) =
              ((gF j : F) : AlgebraicClosure K) ^ p
            simpa [gF, frobeniusImageSubfieldEquiv] using this.symm
          rw [mul_pow, hgF]
          simp [b', frobeniusImageOverEquiv, extendScalarsElt]
        simp_rw [hterm]
        have hcoe :
            (∑ x ∈ s,
              algebraMap (frobeniusImageSubfield (p := p) F)
                  (AlgebraicClosure K) (g x) *
                ((b' x : frobeniusImageOver (p := p) hFL) :
                  AlgebraicClosure K)) = 0 := by
          simpa [Algebra.smul_def] using hg'
        exact hcoe
      have : CharP (AlgebraicClosure K) p :=
        charP_algebraicClosure (K := K) (p := p)
      have hz : ∑ j ∈ s, ((gF j : F) : AlgebraicClosure K) *
            ((b j : L₀) : AlgebraicClosure K) = 0 :=
        eq_zero_of_pow_eq_zero hpow
      simpa [Algebra.smul_def] using hz
    have := (linearIndependent_iff'.mp b.linearIndependent) s gF hsum i hi
    have hg0 : gF i = 0 := this
    apply (frobeniusImageSubfieldEquiv (p := p) F).symm.injective
    simpa [gF] using hg0
  let b'' := Module.Basis.mk hli (by rw [hspan])
  refine ⟨Module.Finite.of_basis b'', ?_⟩
  rw [Module.finrank_eq_card_basis b'', Module.finrank_eq_card_basis b]
  simp

end ValuativeRel
