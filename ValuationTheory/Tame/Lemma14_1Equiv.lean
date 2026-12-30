/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Full
public import ValuationTheory.Defect.Tower

/-!
# Frobenius layers: degree and inertia

Frobenius sends a finite extension of `K^{1/p^{n+1}}` to a finite extension of
`K^{1/p^n}`. The identity on the underlying elements identifies the two
extensions, so they have the same degree, the same inertia degree, and the
same ramification index. This is the transport used in the inductive step of
Kuhlmann, Lemma 14.1.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Lemma 14.1.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section ValueGroupTransport

variable {A A' : Type*} [Field A] [Field A'] [ValuativeRel A] [ValuativeRel A']

/-- A valuation-preserving ring equivalence sends positive elements to positive
elements. (Kuhlmann, Lemma 14.1) -/
def posSubmonoidMap (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y)
    (s : posSubmonoid A) : posSubmonoid A' :=
  ⟨e s.1, by
    change ¬ e s.1 ≤ᵥ 0
    rw [← map_zero e]
    intro h
    exact s.2 ((hv s.1 0).1 h)⟩

/-- Kuhlmann, Lemma 14.1. -/
theorem posSubmonoidMap_coe (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y)
    (s : posSubmonoid A) :
    (posSubmonoidMap e hv s : A') = e s.1 :=
  rfl

/-- The inverse equivalence preserves the valuative relation as well. (Kuhlmann, Lemma 14.1) -/
theorem ringEquiv_symm_vle (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y)
    (a b : A') :
    e.symm a ≤ᵥ e.symm b ↔ a ≤ᵥ b := by
  simpa [e.apply_symm_apply] using (hv (e.symm a) (e.symm b)).symm

/-- A valuation-preserving ring equivalence induces an isomorphism of value
groups with zero. (Kuhlmann, Lemma 14.1) -/
def valueGroupWithZeroEquiv (e : A ≃+* A') (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) :
    ValueGroupWithZero A ≃* ValueGroupWithZero A' where
  toFun := ValueGroupWithZero.lift
    (fun x s => ValueGroupWithZero.mk (e x) (posSubmonoidMap e hv s))
    (by
      intro x y t s h1 h2
      rw [ValueGroupWithZero.mk_eq_mk]
      constructor
      · have h := (hv (x * ↑t) (y * ↑s)).2 h1
        simpa [map_mul, posSubmonoidMap_coe] using h
      · have h := (hv (y * ↑s) (x * ↑t)).2 h2
        simpa [map_mul, posSubmonoidMap_coe] using h)
  invFun := ValueGroupWithZero.lift
    (fun x s => ValueGroupWithZero.mk (e.symm x)
      (posSubmonoidMap e.symm (ringEquiv_symm_vle e hv) s))
    (by
      intro x y t s h1 h2
      rw [ValueGroupWithZero.mk_eq_mk]
      constructor
      · have h := (ringEquiv_symm_vle e hv (x * ↑t) (y * ↑s)).2 h1
        simpa [map_mul, posSubmonoidMap_coe] using h
      · have h := (ringEquiv_symm_vle e hv (y * ↑s) (x * ↑t)).2 h2
        simpa [map_mul, posSubmonoidMap_coe] using h)
  left_inv γ := by
    induction γ using ValueGroupWithZero.ind with
    | mk x s =>
      simp only [ValueGroupWithZero.lift_mk]
      rw [ValueGroupWithZero.mk_eq_mk]
      constructor
      · simp [posSubmonoidMap_coe, e.symm_apply_apply]
      · simp [posSubmonoidMap_coe, e.symm_apply_apply]
  right_inv γ := by
    induction γ using ValueGroupWithZero.ind with
    | mk x s =>
      simp only [ValueGroupWithZero.lift_mk]
      rw [ValueGroupWithZero.mk_eq_mk]
      constructor
      · simp [posSubmonoidMap_coe, e.apply_symm_apply]
      · simp [posSubmonoidMap_coe, e.apply_symm_apply]
  map_mul' γ δ := by
    induction γ using ValueGroupWithZero.ind with
    | mk x s =>
      induction δ using ValueGroupWithZero.ind with
      | mk y t =>
        simp only [ValueGroupWithZero.mk_mul_mk, ValueGroupWithZero.lift_mk]
        rw [ValueGroupWithZero.mk_eq_mk]
        constructor
        · simp [map_mul, posSubmonoidMap_coe]
        · simp [map_mul, posSubmonoidMap_coe]

/-- Kuhlmann, Lemma 14.1. -/
theorem valueGroupWithZeroEquiv_mk (e : A ≃+* A')
    (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) (x : A) (s : posSubmonoid A) :
    valueGroupWithZeroEquiv e hv (.mk x s) =
      .mk (e x) (posSubmonoidMap e hv s) :=
  rfl

/-- Kuhlmann, Lemma 14.1. -/
theorem valueGroupWithZeroEquiv_valuation (e : A ≃+* A')
    (hv : ∀ x y : A, e x ≤ᵥ e y ↔ x ≤ᵥ y) (x : A) :
    valueGroupWithZeroEquiv e hv (valuation A x) = valuation A' (e x) := by
  change valueGroupWithZeroEquiv e hv (ValueGroupWithZero.mk x 1) =
    ValueGroupWithZero.mk (e x) 1
  rw [valueGroupWithZeroEquiv_mk, ValueGroupWithZero.mk_eq_mk]
  constructor
  · simp [posSubmonoidMap_coe, map_one]
  · simp [posSubmonoidMap_coe, map_one]

variable {B B' : Type*} [Field B] [Field B'] [ValuativeRel B] [ValuativeRel B']
  [Algebra A B] [Algebra A' B'] [ValuativeExtension A B] [ValuativeExtension A' B']

/-- Valuation-preserving equivalences of the base and of the top identify the
induced maps of value groups. (Kuhlmann, Lemma 14.1) -/
theorem valueGroupWithZeroEquiv_mapValueGroupWithZero
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y)
    (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (γ : ValueGroupWithZero A) :
    valueGroupWithZeroEquiv eB hvB (mapValueGroupWithZero A B γ) =
      mapValueGroupWithZero A' B' (valueGroupWithZeroEquiv eA hvA γ) := by
  induction γ using ValueGroupWithZero.ind with
  | mk r s =>
    rw [mapValueGroupWithZero_mk, valueGroupWithZeroEquiv_mk,
      valueGroupWithZeroEquiv_mk, mapValueGroupWithZero_mk]
    congr 1
    · exact hcomm r
    · ext
      exact hcomm s.1

/-- Valuation-preserving equivalences of the base and of the top identify
ramification indices. (Kuhlmann, Lemma 14.1) -/
theorem ramificationIdx_eq_of_ringEquiv
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hvA : ∀ x y : A, eA x ≤ᵥ eA y ↔ x ≤ᵥ y)
    (hvB : ∀ x y : B, eB x ≤ᵥ eB y ↔ x ≤ᵥ y)
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a)) :
    ramificationIdx A B = ramificationIdx A' B' := by
  let eΓA := valueGroupWithZeroEquiv eA hvA
  let eΓB := valueGroupWithZeroEquiv eB hvB
  let eU : (ValueGroupWithZero B)ˣ ≃* (ValueGroupWithZero B')ˣ := Units.mapEquiv eΓB
  rw [ramificationIdx, ramificationIdx]
  have hhom :
      (eΓB : ValueGroupWithZero B →* ValueGroupWithZero B').comp
          (mapValueGroupWithZero A B).toMonoidHom =
        (mapValueGroupWithZero A' B').toMonoidHom.comp eΓA := by
    ext γ
    exact valueGroupWithZeroEquiv_mapValueGroupWithZero eA eB hvA hvB hcomm γ
  have hunits :
      (eU : (ValueGroupWithZero B)ˣ →* (ValueGroupWithZero B')ˣ).comp
          (Units.map (mapValueGroupWithZero A B).toMonoidHom) =
        (Units.map (mapValueGroupWithZero A' B').toMonoidHom).comp
          (Units.mapEquiv eΓA) := by
    ext u
    simpa [eU, eΓA, eΓB, Units.mapEquiv] using congrFun (congrArg DFunLike.coe hhom) u.1
  have hrange :
      ((Units.map (mapValueGroupWithZero A B).toMonoidHom).range.map
          (eU : (ValueGroupWithZero B)ˣ →* (ValueGroupWithZero B')ˣ)) =
        (Units.map (mapValueGroupWithZero A' B').toMonoidHom).range := by
    rw [MonoidHom.map_range, hunits, MonoidHom.range_comp, MulEquiv.range_eq_top,
      Subgroup.map_top]
  exact (Subgroup.index_map_equiv _ eU).symm.trans (congrArg Subgroup.index hrange)

end ValueGroupTransport

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- An intermediate field and its underlying subfield are isomorphic. (Kuhlmann, Lemma 14.1) -/
def intermediateSubfieldEquiv (E : IntermediateField K K̃) : E.toSubfield ≃+* E where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

omit [ValuativeRel K] in
/-- The Frobenius image of a layer and the layer image have the same degree.
(Kuhlmann, Lemma 14.1) -/
theorem finrank_frobeniusLayerImage_eq {n : ℕ}
    {L : IntermediateField K K̃}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    [FiniteDimensional (pthRootIterate (K := K) (p := p) (n + 1))
      (IntermediateField.extendScalars hFL)] :
    Module.finrank (pthRootIterate (K := K) (p := p) n)
        (frobeniusLayerImage (p := p) n hFL) =
      Module.finrank
        (frobeniusImageSubfield (p := p)
          (pthRootIterate (K := K) (p := p) (n + 1)))
        (frobeniusImageOver (p := p) hFL) := by
  classical
  let S := frobeniusImageSubfield (p := p)
    (pthRootIterate (K := K) (p := p) (n + 1))
  let T := pthRootIterate (K := K) (p := p) n
  let eBase : S ≃+* T :=
    (RingEquiv.subfieldCongr (frobeniusImageSubfield_pthRootIterate
      (K := K) (p := p) n)).trans
      (intermediateSubfieldEquiv T)
  let M := frobeniusImageOver (p := p) hFL
  let M' := frobeniusLayerImage (p := p) n hFL
  have : FiniteDimensional S M := (finrank_frobeniusImageOver (p := p) hFL).1
  let b := Module.finBasis S M
  let b' : Fin (Module.finrank S M) → M' := fun i ↦
    ⟨(b i : K̃), by
      have hb : (b i : K̃) ∈ M := (b i).2
      simpa [M', mem_frobeniusLayerImage] using
        (mem_frobeniusImageSubfield (p := p)).mp hb⟩
  have hcoe (c : S) : ((eBase c : T) : K̃) = (c : K̃) := rfl
  have hb' (i) : (b' i : K̃) = (b i : K̃) := rfl
  have hspan : Submodule.span T (Set.range b') = ⊤ := by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have hyS : (y : K̃) ∈ frobeniusImageSubfield (p := p) L :=
      (mem_frobeniusImageSubfield (p := p)).mpr
        ((mem_frobeniusLayerImage (p := p) hFL).mp y.2)
    have hyM : (y : K̃) ∈ M := by
      change (y : K̃) ∈ Subfield.extendScalars _
      rw [Subfield.mem_extendScalars]
      exact hyS
    let yS : M := ⟨y.1, hyM⟩
    have hy : yS = ∑ i, b.repr yS i • b i := (b.sum_repr yS).symm
    have hy' : (y : K̃) =
        ∑ i, ((eBase (b.repr yS i) : T) : K̃) * (b' i : K̃) := by
      calc
        (y : K̃) = algebraMap M K̃ yS := rfl
        _ = algebraMap M K̃ (∑ i, b.repr yS i • b i) :=
              congrArg (algebraMap M K̃) hy
        _ = ∑ i, algebraMap M K̃ (b.repr yS i • b i) := map_sum _ _ _
        _ = ∑ i, (b.repr yS i : K̃) * (b i : K̃) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Algebra.smul_def, map_mul]
              rfl
        _ = ∑ i, ((eBase (b.repr yS i) : T) : K̃) * (b' i : K̃) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hcoe, hb']
    have hyEq : y = ∑ i, eBase (b.repr yS i) • b' i := by
      apply Subtype.ext
      rw [hy']
      simp [Algebra.smul_def]
    rw [hyEq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent T b' := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    let gS : Fin (Module.finrank S M) → S := fun j ↦ eBase.symm (g j)
    have hsum : ∑ j ∈ s, gS j • b j = 0 := by
      apply Subtype.ext
      have hzero := congrArg (algebraMap M' K̃) hg
      have hleft :
          algebraMap M K̃ (∑ j ∈ s, gS j • b j) =
            ∑ j ∈ s, (g j : K̃) * (b' j : K̃) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul]
        have h1 : algebraMap M K̃ (algebraMap S M (gS j)) = (gS j : K̃) := rfl
        have h2 : algebraMap M K̃ (b j) = (b j : K̃) := rfl
        rw [h1, h2, ← hcoe (gS j), hb' j]
        simp [gS]
      have hright :
          algebraMap M' K̃ (∑ j ∈ s, g j • b' j) =
            ∑ j ∈ s, (g j : K̃) * (b' j : K̃) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Algebra.smul_def, map_mul]
        have h1 : algebraMap M' K̃ (algebraMap T M' (g j)) = (g j : K̃) := rfl
        have h2 : algebraMap M' K̃ (b' j) = (b' j : K̃) := rfl
        rw [h1, h2]
      have : algebraMap M K̃ (∑ j ∈ s, gS j • b j) = 0 := by
        rw [hleft, ← hright, hzero, map_zero]
      exact this
    have := (linearIndependent_iff'.mp b.linearIndependent) s gS hsum i hi
    have : gS i = 0 := this
    apply_fun eBase at this
    simpa [gS] using this
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (eq_top_iff.mp hspan)),
    Module.finrank_eq_card_basis b]
  simp

/-- Identity on the underlying element, from the image extension to the layer.
(Kuhlmann, Lemma 14.1) -/
def frobeniusLayerTopEquiv {n : ℕ} {L : IntermediateField K K̃}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    frobeniusImageOver (p := p) hFL ≃+*
      frobeniusLayerImage (p := p) n hFL where
  toFun x := ⟨x.1, by
    have hx : (x : K̃) ∈ frobeniusImageOver (p := p) hFL := x.2
    change (x : K̃) ∈ Subfield.extendScalars _ at hx
    rw [Subfield.mem_extendScalars] at hx
    rw [mem_frobeniusLayerImage]
    exact (mem_frobeniusImageSubfield (p := p)).mp hx⟩
  invFun y := ⟨y.1, by
    change (y : K̃) ∈ Subfield.extendScalars _
    rw [Subfield.mem_extendScalars, mem_frobeniusImageSubfield]
    exact (mem_frobeniusLayerImage (p := p) hFL).mp y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- The identity equivalence preserves the restricted valuative order. (Kuhlmann, Lemma 14.1) -/
theorem frobeniusLayerTopEquiv_vle {n : ℕ} {L : IntermediateField K K̃}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    (x y : frobeniusImageOver (p := p) hFL) :
    letI := algebraicClosureValuativeRel K
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    letI := frobeniusLayerImageValuativeRel (p := p) hFL
    frobeniusLayerTopEquiv (p := p) hFL x ≤ᵥ
        frobeniusLayerTopEquiv (p := p) hFL y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := frobeniusImageOverValuativeRel (p := p) hFL
  let := frobeniusLayerImageValuativeRel (p := p) hFL
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

/-- The Frobenius image of `K^{1/p^{n+1}}` is identical with `K^{1/p^n}` as a
valued field. (Kuhlmann, Lemma 14.1) -/
noncomputable def layerBaseEquiv (n : ℕ) :
    frobeniusImageSubfield (p := p)
        (pthRootIterate (K := K) (p := p) (n + 1)) ≃+*
      pthRootIterate (K := K) (p := p) n :=
  (RingEquiv.subfieldCongr (frobeniusImageSubfield_pthRootIterate
    (K := K) (p := p) n)).trans
    (intermediateSubfieldEquiv (pthRootIterate (K := K) (p := p) n))

/-- Kuhlmann, Lemma 14.1. -/
theorem layerBaseEquiv_vle (n : ℕ)
    (x y : frobeniusImageSubfield (p := p)
      (pthRootIterate (K := K) (p := p) (n + 1))) :
    letI := algebraicClosureValuativeRel K
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p)
      (pthRootIterate (K := K) (p := p) (n + 1)))
    letI := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
    layerBaseEquiv (K := K) (p := p) n x ≤ᵥ
        layerBaseEquiv (K := K) (p := p) n y ↔
      x ≤ᵥ y := by
  let := algebraicClosureValuativeRel K
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p)
    (pthRootIterate (K := K) (p := p) (n + 1)))
  let := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
  rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
  rfl

/-- Frobenius identifies the inertia degree of a layer with that of its image.
(Kuhlmann, Lemma 14.1) -/
theorem inertiaDeg_frobeniusLayerImage_eq {n : ℕ}
    {L : IntermediateField K K̃}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L)
    [FiniteDimensional (pthRootIterate (K := K) (p := p) (n + 1))
      (IntermediateField.extendScalars hFL)] :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
    letI := frobeniusLayerImageValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusLayerImage (p := p) hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p)
      (pthRootIterate (K := K) (p := p) (n + 1)))
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    inertiaDeg (pthRootIterate (K := K) (p := p) n)
        (frobeniusLayerImage (p := p) n hFL) =
      inertiaDeg
        (frobeniusImageSubfield (p := p)
          (pthRootIterate (K := K) (p := p) (n + 1)))
        (frobeniusImageOver (p := p) hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
  let := frobeniusLayerImageValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusLayerImage (p := p) hFL
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p)
    (pthRootIterate (K := K) (p := p) (n + 1)))
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusImageOver hFL
  let eA := (layerBaseEquiv (K := K) (p := p) n).symm
  let eB := (frobeniusLayerTopEquiv (p := p) hFL).symm
  have hvA : ∀ x y, eA x ≤ᵥ eA y ↔ x ≤ᵥ y := by
    intro x y
    simpa [eA] using
      (layerBaseEquiv_vle (K := K) (p := p) n (eA x) (eA y)).symm
  have hvB : ∀ x y, eB x ≤ᵥ eB y ↔ x ≤ᵥ y := by
    intro x y
    simpa [eB] using
      (frobeniusLayerTopEquiv_vle (p := p) hFL (eB x) (eB y)).symm
  have hcomm :=
    AbsoluteIntersection.residueFieldEquivOfRingEquiv_comp eA eB hvA hvB
      (fun c ↦ by
        apply Subtype.ext
        rfl)
  exact Algebra.finrank_eq_of_equiv_equiv
    (AbsoluteIntersection.residueFieldEquivOfRingEquiv eA hvA)
    (AbsoluteIntersection.residueFieldEquivOfRingEquiv eB hvB) hcomm

/-- Frobenius identifies the ramification index of a layer with that of its
image. (Kuhlmann, Lemma 14.1) -/
theorem ramificationIdx_frobeniusLayerImage_eq {n : ℕ}
    {L : IntermediateField K K̃}
    (hFL : pthRootIterate (K := K) (p := p) (n + 1) ≤ L) :
    letI := algebraicClosureValuativeRel K
    letI := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
    letI := frobeniusLayerImageValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusLayerImage (p := p) hFL
    letI := subfieldValuativeRel (frobeniusImageSubfield (p := p)
      (pthRootIterate (K := K) (p := p) (n + 1)))
    letI := frobeniusImageOverValuativeRel (p := p) hFL
    haveI := valuativeExtension_frobeniusImageOver hFL
    ramificationIdx (pthRootIterate (K := K) (p := p) n)
        (frobeniusLayerImage (p := p) n hFL) =
      ramificationIdx
        (frobeniusImageSubfield (p := p)
          (pthRootIterate (K := K) (p := p) (n + 1)))
        (frobeniusImageOver (p := p) hFL) := by
  let := algebraicClosureValuativeRel K
  let := intermediateValuativeRel (pthRootIterate (K := K) (p := p) n)
  let := frobeniusLayerImageValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusLayerImage (p := p) hFL
  let := subfieldValuativeRel (frobeniusImageSubfield (p := p)
    (pthRootIterate (K := K) (p := p) (n + 1)))
  let := frobeniusImageOverValuativeRel (p := p) hFL
  have := valuativeExtension_frobeniusImageOver hFL
  let eA := (layerBaseEquiv (K := K) (p := p) n).symm
  let eB := (frobeniusLayerTopEquiv (p := p) hFL).symm
  have hvA : ∀ x y, eA x ≤ᵥ eA y ↔ x ≤ᵥ y := by
    intro x y
    simpa [eA] using
      (layerBaseEquiv_vle (K := K) (p := p) n (eA x) (eA y)).symm
  have hvB : ∀ x y, eB x ≤ᵥ eB y ↔ x ≤ᵥ y := by
    intro x y
    simpa [eB] using
      (frobeniusLayerTopEquiv_vle (p := p) hFL (eB x) (eB y)).symm
  exact ramificationIdx_eq_of_ringEquiv eA eB hvA hvB (fun _ => Subtype.ext rfl)

end ValuativeRel
