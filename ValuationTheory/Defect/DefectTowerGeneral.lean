/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.Tower

/-!
# General multiplicativity of the defect in towers (Kuhlmann, Lemma 11.4, Cor. 11.14)

This file proves **Kuhlmann, Lemma 11.4** (multiplicativity of the defect in arbitrary towers
`K ≤ E ≤ L` inside `AlgebraicClosure K`, without assuming uniqueness of valuation extensions,
henselianity of `K`, or finite degree `[L : K]`) and **Kuhlmann, Corollary 11.14** (transitivity of
h-defectlessness in h-finite and finite towers).

The key step is transporting the decomposition field (henselization) along an `E`-algebra
equivalence `ψ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K` extending `e.symm : L' ≃ₐ[E] L`,
which identifies `localDegree L' v'` with `[L ⊔ K^h : E ⊔ K^h]` and hence yields
`localDegree L v = localDegree L' v' * localDegree E w`.

## Main results

* `ValuativeRel.localDegree_tower` : multiplicativity of local degrees in arbitrary towers
  `K ≤ E ≤ L` inside `AlgebraicClosure K`.
* `ValuativeRel.localDegree_pos_tower_iff` : **Kuhlmann, Lemma 11.4** (h-finiteness in towers):
  `(L/K, v)` is h-finite (`0 < localDegree L v`) iff both `(L/E, v')` and `(E/K, w)` are h-finite.
* `ValuativeRel.defect_tower` : **Kuhlmann, Lemma 11.4**:
  `d(L/K, v) = d(L/E, v') * d(E/K, w)`.
* `ValuativeRel.defect_eq_one_tower_iff` : **Kuhlmann, Corollary 11.14** (finite case):
  `d(L/K, v) = 1 ↔ d(L/E, v') = 1 ∧ d(E/K, w) = 1`.
* `ValuativeRel.exists_algEquiv_intermediateField_extensions`,
  `ValuativeRel.defect_eq_one_of_le` : existence of the transported upper data `(L', e, v')` inside
  `AlgebraicClosure E` and downward persistence of `defect = 1` in finite towers.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11, §11.1 (Lemma 11.4) and
  §11.2 (Corollary 11.14).
-/

@[expose] public section

open scoped Polynomial ValuativeRel

universe u

namespace ValuativeRel

section TransportHelpers

/-- Transport of `ValuationSubring.decompositionField` along an `E`-algebra equivalence
`ψ : Ω₁ ≃ₐ[E] Ω₂`. -/
private theorem map_decompositionField_of_algEquiv {E Ω₁ Ω₂ : Type*} [Field E] [Field Ω₁]
    [Field Ω₂] [Algebra E Ω₁] [Algebra E Ω₂] (ψ : Ω₁ ≃ₐ[E] Ω₂) (B : ValuationSubring Ω₂) :
    ((B.comap ψ.toRingHom).decompositionField E).map ψ.toAlgHom = B.decompositionField E := by
  ext y
  rw [IntermediateField.mem_map, ValuationSubring.mem_decompositionField_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [ValuationSubring.mem_decompositionField_iff] at hx
    refine ⟨fun τ hτ ↦ ?_, (map_mem_separableClosure_iff ψ.toAlgHom).mpr hx.2⟩
    let σ : Ω₁ ≃ₐ[E] Ω₁ := ψ.trans (τ.trans ψ.symm)
    have hσ : σ ∈ (B.comap ψ.toRingHom).decompositionSubgroup E := by
      rw [ValuationSubring.mem_decompositionSubgroup_iff_forall_mem]
      intro z
      change ψ (σ z) ∈ B ↔ ψ z ∈ B
      have hψσ : ψ (σ z) = τ (ψ z) := by simp [σ]
      rw [hψσ]
      exact (ValuationSubring.mem_decompositionSubgroup_iff_forall_mem.mp hτ) (ψ z)
    have hfix := hx.1 σ hσ
    have hψσ : ψ (σ x) = τ (ψ x) := by simp [σ]
    change τ (ψ x) = ψ x
    rw [← hψσ, hfix]
  · rintro ⟨hfix, hsep⟩
    refine ⟨ψ.symm y, ValuationSubring.mem_decompositionField_iff.mpr ⟨fun σ hσ ↦ ?_, ?_⟩,
      by simp⟩
    · let τ : Ω₂ ≃ₐ[E] Ω₂ := ψ.symm.trans (σ.trans ψ)
      have hτ : τ ∈ B.decompositionSubgroup E := by
        rw [ValuationSubring.mem_decompositionSubgroup_iff_forall_mem]
        intro z
        have h1 := (ValuationSubring.mem_decompositionSubgroup_iff_forall_mem.mp hσ) (ψ.symm z)
        change ψ (σ (ψ.symm z)) ∈ B ↔ ψ (ψ.symm z) ∈ B at h1
        simpa [τ] using h1
      have hty := hfix τ hτ
      exact ψ.injective (by simpa [τ] using hty)
    · exact (map_mem_separableClosure_iff ψ.symm.toAlgHom).mpr hsep

/-- Any `E`-algebra hom `f : Ω₁ →ₐ[E] Ω₂` between algebraically closed algebraic extensions of `E`
is bijective (hence yields an `E`-algebra equivalence). -/
private theorem bijective_of_isAlgClosed_of_isAlgebraic {E Ω₁ Ω₂ : Type*} [Field E] [Field Ω₁]
    [Field Ω₂] [Algebra E Ω₁] [Algebra E Ω₂] [IsAlgClosed Ω₁] [Algebra.IsAlgebraic E Ω₂]
    (f : Ω₁ →ₐ[E] Ω₂) :
    Function.Bijective f := by
  refine ⟨f.injective, fun y ↦ ?_⟩
  have halg : IsAlgebraic E y := Algebra.IsAlgebraic.isAlgebraic y
  let p : E[X] := minpoly E y
  have hp_ne : p ≠ 0 := minpoly.ne_zero halg.isIntegral
  have hsplits : (p.map (algebraMap E Ω₁)).Splits := IsAlgClosed.splits _
  have hmap_eq : (p.map (algebraMap E Ω₁)).map f.toRingHom = p.map (algebraMap E Ω₂) := by
    rw [Polynomial.map_map]
    congr 1
    exact f.comp_algebraMap
  have hroots : y ∈ (p.map (algebraMap E Ω₂)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne), Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval E y
  rw [← hmap_eq, ← Polynomial.roots_map_of_injective_of_card_eq_natDegree f.injective
    (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm, Multiset.mem_map] at hroots
  obtain ⟨x, _, hxy⟩ := hroots
  exact ⟨x, hxy⟩

/-- Extend an `E`-algebra equivalence `e : IntermediateField.extendScalars hEL ≃ₐ[E] L'` to an
`E`-algebra equivalence `ψ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K` sending `L'` onto `L` via
`e.symm`. -/
private theorem exists_algEquiv_algebraicClosure_extending {K : Type u} [Field K]
    {E L : IntermediateField K (AlgebraicClosure K)} (hEL : E ≤ L)
    {L' : IntermediateField E (AlgebraicClosure E)}
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L') :
    ∃ ψ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K,
      ∀ x : L', ψ (x : AlgebraicClosure E) = ((e.symm x : IntermediateField.extendScalars hEL) :
        AlgebraicClosure K) := by
  let L_E : IntermediateField E (AlgebraicClosure K) := IntermediateField.extendScalars hEL
  let : Algebra L' (AlgebraicClosure K) := (L_E.val.comp e.symm.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower E L' (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x ↦ by
    change (x : AlgebraicClosure K) = ((e.symm (algebraMap E L' x) : L_E) : AlgebraicClosure K)
    rw [e.symm.commutes x]
    rfl
  have : Algebra.IsAlgebraic E (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) E (A := AlgebraicClosure K)
  let fL' : AlgebraicClosure E →ₐ[L'] AlgebraicClosure K := IsAlgClosed.lift
  let fE : AlgebraicClosure E →ₐ[E] AlgebraicClosure K := fL'.restrictScalars E
  let ψ : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure K :=
    AlgEquiv.ofBijective fE (bijective_of_isAlgClosed_of_isAlgebraic fE)
  refine ⟨ψ, fun x ↦ ?_⟩
  change fL' (algebraMap L' (AlgebraicClosure E) x) = ((e.symm x : L_E) : AlgebraicClosure K)
  rw [fL'.commutes x]
  rfl

/-- Compatibility of `restrictScalars` with `⊔` for `IntermediateField.extendScalars`. -/
private theorem restrictScalars_sup_extendScalars {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {E L : IntermediateField K Ω} (hEL : E ≤ L)
    (Z : IntermediateField E Ω) :
    (IntermediateField.extendScalars hEL ⊔ Z).restrictScalars K =
      L ⊔ Z.restrictScalars K := by
  apply le_antisymm
  · intro x hx
    let M : IntermediateField E Ω :=
      IntermediateField.extendScalars
        (hEL.trans le_sup_left : E ≤ L ⊔ Z.restrictScalars K)
    have hle : IntermediateField.extendScalars hEL ⊔ Z ≤ M :=
      sup_le (fun a ha ↦ (le_sup_left : L ≤ L ⊔ Z.restrictScalars K) ha)
        (fun a ha ↦ (le_sup_right : Z.restrictScalars K ≤ L ⊔ Z.restrictScalars K) ha)
    exact hle hx
  · exact sup_le
      (fun a ha ↦ (le_sup_left : IntermediateField.extendScalars hEL ≤
        IntermediateField.extendScalars hEL ⊔ Z) ha)
      (fun a ha ↦ (le_sup_right : Z ≤ IntermediateField.extendScalars hEL ⊔ Z) ha)

/-- Multiplicativity of `Module.finrank` across a chain `F₁ ≤ F₂ ≤ F₃` of intermediate fields. -/
private theorem finrank_extendScalars_mul {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {F₁ F₂ F₃ : IntermediateField K Ω} (h12 : F₁ ≤ F₂) (h23 : F₂ ≤ F₃) :
    Module.finrank F₁ (IntermediateField.extendScalars (h12.trans h23)) =
      Module.finrank F₂ (IntermediateField.extendScalars h23) *
        Module.finrank F₁ (IntermediateField.extendScalars h12) := by
  let E₂ : IntermediateField F₁ Ω := IntermediateField.extendScalars h12
  let E₃ : IntermediateField F₁ Ω := IntermediateField.extendScalars (h12.trans h23)
  have hE23 : E₂ ≤ E₃ := h23
  let E₂₃ : IntermediateField E₂ Ω := IntermediateField.extendScalars hE23
  have : Module.Free F₁ E₂ := Module.Free.of_divisionRing F₁ E₂
  have : Module.Free E₂ E₂₃ := Module.Free.of_divisionRing E₂ E₂₃
  have htop : Module.finrank F₁ E₃ = Module.finrank F₁ E₂₃ :=
    Algebra.finrank_eq_of_equiv_equiv (RingEquiv.refl F₁)
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      (by ext x; rfl)
  have hmid : Module.finrank E₂ E₂₃ = Module.finrank F₂ (IntermediateField.extendScalars h23) :=
    Algebra.finrank_eq_of_equiv_equiv
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
      (by ext x; rfl)
  rw [htop, ← Module.finrank_mul_finrank F₁ E₂ E₂₃, hmid, mul_comm]

/-- Transport of `Module.finrank` on `IntermediateField.extendScalars` along a ring equivalence
matching membership of both intermediate fields. -/
private theorem finrank_extendScalars_eq_of_ringEquiv {E K Ω₁ Ω₂ : Type*} [Field E] [Field K]
    [Field Ω₁] [Field Ω₂] [Algebra E Ω₁] [Algebra K Ω₂] (ψ : Ω₁ ≃+* Ω₂)
    {M₁ M₂ : IntermediateField E Ω₁} (hM : M₁ ≤ M₂)
    {F₂ F₃ : IntermediateField K Ω₂} (hF : F₂ ≤ F₃)
    (h1 : ∀ x : Ω₁, x ∈ M₁ ↔ ψ x ∈ F₂) (h2 : ∀ x : Ω₁, x ∈ M₂ ↔ ψ x ∈ F₃) :
    Module.finrank M₁ (IntermediateField.extendScalars hM) =
      Module.finrank F₂ (IntermediateField.extendScalars hF) := by
  let f1 : M₁ ≃+* F₂ :=
    { toFun := fun x ↦ ⟨ψ x.1, (h1 x.1).mp x.2⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, (h1 (ψ.symm y.1)).mpr (by rw [ψ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ψ a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ a.1 b.1) }
  let f2 : IntermediateField.extendScalars hM ≃+* IntermediateField.extendScalars hF :=
    { toFun := fun x ↦ ⟨ψ x.1, (h2 x.1).mp x.2⟩
      invFun := fun y ↦ ⟨ψ.symm y.1, (h2 (ψ.symm y.1)).mpr (by rw [ψ.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (ψ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ψ.apply_symm_apply y.1)
      map_mul' := fun a b ↦ Subtype.ext (map_mul ψ a.1 b.1)
      map_add' := fun a b ↦ Subtype.ext (map_add ψ a.1 b.1) }
  exact Algebra.finrank_eq_of_equiv_equiv f1 f2 (by ext x; rfl)

end TransportHelpers

section GeneralLemma114

variable {K : Type u} [Field K] [ValuativeRel K]

local notation "K̃" => AlgebraicClosure K

/-- Multiplicativity of `localDegree` in an arbitrary tower `K ≤ E ≤ L` inside `K̃`
(without assuming uniqueness of valuation extensions, henselianity of `K`, or finite degree). -/
theorem localDegree_tower {E L : IntermediateField K K̃} (hEL : E ≤ L)
    (v : extensions K L) (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L')
    (hv' : @ValuativeRel.comap (IntermediateField.extendScalars hEL) L' _ _ v'.1 e.toRingHom =
      v.1) :
    localDegree L v = (letI := w.1; localDegree L' v') * localDegree E w := by
  let L_E : IntermediateField E K̃ := IntermediateField.extendScalars hEL
  let u : extensions K K̃ := chooseExtensionToAlgClosure L v
  have huL : @ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃) = v.1 :=
    comap_chooseExtensionToAlgClosure L v
  have huE : @ValuativeRel.comap E K̃ _ _ u.1 (algebraMap E K̃) = w.1 := by
    rw [← hw, ← huL]
    ext a b
    rw [@comap_vle_iff E L _ _ (@ValuativeRel.comap L K̃ _ _ u.1 (algebraMap L K̃)),
      @comap_vle_iff L K̃ _ _ u.1, @comap_vle_iff E K̃ _ _ u.1]
    rfl
  let Kh := henselization u
  have hlocL : localDegree L v =
      Module.finrank Kh (IntermediateField.extendScalars (le_sup_right : Kh ≤ L ⊔ Kh)) :=
    localDegree_eq_of_comap_eq L v u huL
  have hlocE : localDegree E w =
      Module.finrank Kh (IntermediateField.extendScalars (le_sup_right : Kh ≤ E ⊔ Kh)) :=
    localDegree_eq_of_comap_eq E w u huE
  obtain ⟨ψ, hψ_L'⟩ := exists_algEquiv_algebraicClosure_extending hEL e
  let := w.1
  let wAE : ValuativeRel (AlgebraicClosure E) := @ValuativeRel.comap _ K̃ _ _ u.1 ψ.toRingHom
  let uE : extensions E (AlgebraicClosure E) := ⟨wAE, ⟨fun a b ↦ by
    rw [@comap_vle_iff (AlgebraicClosure E) K̃ _ _ u.1 ψ.toRingHom]
    change u.1.vle (ψ (algebraMap E (AlgebraicClosure E) a))
      (ψ (algebraMap E (AlgebraicClosure E) b)) ↔ w.1.vle a b
    rw [ψ.commutes, ψ.commutes, ← huE, @comap_vle_iff E K̃ _ _ u.1]⟩⟩
  have huEL' : @ValuativeRel.comap L' (AlgebraicClosure E) _ _ uE.1 (algebraMap L' _) = v'.1 := by
    ext x y
    rw [@comap_vle_iff L' (AlgebraicClosure E) _ _ uE.1,
      @comap_vle_iff (AlgebraicClosure E) K̃ _ _ u.1 ψ.toRingHom]
    change u.1.vle (ψ (x : AlgebraicClosure E)) (ψ (y : AlgebraicClosure E)) ↔ v'.1.vle x y
    rw [hψ_L', hψ_L']
    have h2 : v'.1.vle (e (e.symm x)) (e (e.symm y)) ↔
        (@ValuativeRel.comap L_E L' _ _ v'.1 e.toRingHom).vle (e.symm x) (e.symm y) :=
      (@comap_vle_iff L_E L' _ _ v'.1 e.toRingHom (e.symm x) (e.symm y)).symm
    rw [e.apply_symm_apply, e.apply_symm_apply, hv'] at h2
    have h3 : u.1.vle ((e.symm x : L_E) : K̃) ((e.symm y : L_E) : K̃) ↔
        v.1.vle (e.symm x) (e.symm y) := by
      rw [← huL]
      exact (@comap_vle_iff L K̃ _ _ u.1 (algebraMap L K̃)
        ⟨(e.symm x).1, (e.symm x).2⟩ ⟨(e.symm y).1, (e.symm y).2⟩).symm
    exact h3.trans h2.symm
  have hlocL' : localDegree L' v' =
      Module.finrank (henselization uE)
        (IntermediateField.extendScalars
          (le_sup_right : henselization uE ≤ L' ⊔ henselization uE)) :=
    localDegree_eq_of_comap_eq L' v' uE huEL'
  let Eh : IntermediateField K K̃ := E ⊔ Kh
  let Lh : IntermediateField K K̃ := L ⊔ Kh
  have hEh_le_Lh : Eh ≤ Lh := sup_le_sup_right hEL Kh
  have hKh_le_Eh : Kh ≤ Eh := le_sup_right
  have hmap_Kh : (henselization uE).map ψ.toAlgHom =
      (letI := u.1; decompositionField E (L := K̃)) := by
    let := u.1
    change (((ValuativeRel.valuation (AlgebraicClosure E)).valuationSubring).decompositionField
      E).map ψ.toAlgHom = (ValuativeRel.valuation K̃).valuationSubring.decompositionField E
    have hB : (@ValuativeRel.valuation (AlgebraicClosure E) _ wAE).valuationSubring =
        (ValuativeRel.valuation K̃).valuationSubring.comap ψ.toRingHom :=
      ValuativeRel.valuationSubring_comap ψ.toRingHom
    rw [hB]
    exact map_decompositionField_of_algEquiv ψ (ValuativeRel.valuation K̃).valuationSubring
  have hZE_eq : (letI := u.1; decompositionField E (L := K̃)).restrictScalars K = Eh :=
    decompositionField_intermediateField_eq_sup_henselization u E
  have hmem_Eh : ∀ x : AlgebraicClosure E, x ∈ henselization uE ↔ ψ x ∈ Eh := fun x ↦ by
    rw [← hZE_eq]
    change x ∈ henselization uE ↔ ψ x ∈ (letI := u.1; decompositionField E (L := K̃))
    rw [← hmap_Kh, IntermediateField.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ ψ.injective hzx ▸ hz⟩
  have hmap_L' : L'.map ψ.toAlgHom = L_E := by
    ext z
    rw [IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ψ (⟨x, hx⟩ : L') ∈ L_E
      rw [hψ_L' ⟨x, hx⟩]
      exact (e.symm ⟨x, hx⟩).2
    · intro hz
      refine ⟨(e ⟨z, hz⟩ : AlgebraicClosure E), (e ⟨z, hz⟩).2, ?_⟩
      change ψ (e ⟨z, hz⟩ : AlgebraicClosure E) = z
      rw [hψ_L' (e ⟨z, hz⟩), e.symm_apply_apply]
  have hsup : ((L' ⊔ henselization uE).map ψ.toAlgHom).restrictScalars K = Lh := by
    rw [IntermediateField.map_sup, hmap_L', hmap_Kh, restrictScalars_sup_extendScalars hEL,
      hZE_eq, ← sup_assoc, sup_eq_left.mpr hEL]
  have hmem_Lh : ∀ x : AlgebraicClosure E, x ∈ L' ⊔ henselization uE ↔ ψ x ∈ Lh := fun x ↦ by
    rw [← hsup]
    change x ∈ L' ⊔ henselization uE ↔ ψ x ∈ (L' ⊔ henselization uE).map ψ.toAlgHom
    rw [IntermediateField.mem_map]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ ψ.injective hzx ▸ hz⟩
  have hfin_L' :
      Module.finrank (henselization uE)
          (IntermediateField.extendScalars
            (le_sup_right : henselization uE ≤ L' ⊔ henselization uE)) =
        Module.finrank Eh (IntermediateField.extendScalars hEh_le_Lh) :=
    finrank_extendScalars_eq_of_ringEquiv ψ.toRingEquiv
      (le_sup_right : henselization uE ≤ L' ⊔ henselization uE) hEh_le_Lh hmem_Eh hmem_Lh
  rw [hlocL, hlocE, hlocL', hfin_L']
  exact finrank_extendScalars_mul hKh_le_Eh hEh_le_Lh

/-- **Kuhlmann, Lemma 11.4** (h-finiteness in towers): in any tower `K ≤ E ≤ L` inside `K̃`,
`(L/K, v)` is h-finite (`0 < localDegree L v`) if and only if both `(L/E, v')` and `(E/K, w)` are
h-finite. -/
theorem localDegree_pos_tower_iff {E L : IntermediateField K K̃} (hEL : E ≤ L)
    (v : extensions K L) (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L')
    (hv' : @ValuativeRel.comap (IntermediateField.extendScalars hEL) L' _ _ v'.1 e.toRingHom =
      v.1) :
    0 < localDegree L v ↔
      (letI := w.1; 0 < localDegree L' v') ∧ 0 < localDegree E w := by
  rw [localDegree_tower hEL v w hw L' e v' hv']
  exact ⟨fun h ↦ ⟨Nat.pos_of_mul_pos_right h, Nat.pos_of_mul_pos_left h⟩,
    fun ⟨h1, h2⟩ ↦ Nat.mul_pos h1 h2⟩

/-- **Kuhlmann, Lemma 11.4**: for any tower `K ≤ E ≤ L` inside `AlgebraicClosure K` (without
assuming uniqueness of valuation extensions, henselianity of `K`, or finite degree `[L : K]`),
`d(L/K, v) = d(L/E, v') * d(E/K, w)`. -/
theorem defect_tower {E L : IntermediateField K K̃} (hEL : E ≤ L)
    (v : extensions K L) (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L')
    (hv' : @ValuativeRel.comap (IntermediateField.extendScalars hEL) L' _ _ v'.1 e.toRingHom =
      v.1) :
    defect L v = (letI := w.1; defect L' v') * defect E w := by
  let L_E : IntermediateField E K̃ := IntermediateField.extendScalars hEL
  let : ValuativeRel E := w.1
  let : ValuativeRel L_E := v.1
  have : ValuativeExtension K E := w.2
  have : ValuativeExtension K L_E := v.2
  have : ValuativeExtension E L_E := ⟨fun a b ↦ by
    change v.1.vle (IntermediateField.inclusion hEL a) (IntermediateField.inclusion hEL b) ↔
      w.1.vle a b
    rw [← hw, @comap_vle_iff E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom]
    rfl⟩
  have he_L : extensionRamificationIdx v =
      extensionRamificationIdx w * @extensionRamificationIdx E L' _ _ _ w.1 v' := by
    have h1 : extensionRamificationIdx v = ValuativeExtension.ramificationIdx K L_E := rfl
    have h2 : @extensionRamificationIdx E L' _ _ _ w.1 v' =
        ValuativeExtension.ramificationIdx E L_E := by
      let := v'.1
      have : ValuativeExtension E L' := v'.2
      exact (ValuativeExtension.ramificationIdx_eq_of_algEquiv e hv').symm
    rw [h1, h2]
    exact (ValuativeExtension.ramificationIdx_mul_ramificationIdx (K := K) (F := E) (L := L_E)).symm
  have hf_L : extensionInertiaDeg v =
      extensionInertiaDeg w * @extensionInertiaDeg E L' _ _ _ w.1 v' := by
    have h1 : extensionInertiaDeg v = ValuativeExtension.inertiaDeg K L_E := rfl
    have h2 : @extensionInertiaDeg E L' _ _ _ w.1 v' =
        ValuativeExtension.inertiaDeg E L_E := by
      let := v'.1
      have : ValuativeExtension E L' := v'.2
      exact (ValuativeExtension.inertiaDeg_eq_of_algEquiv e hv').symm
    rw [h1, h2]
    exact (ValuativeExtension.inertiaDeg_mul_inertiaDeg (K := K) (F := E) (L := L_E)).symm
  have hloc := localDegree_tower hEL v w hw L' e v' hv'
  rw [defect, defect, defect, hloc, he_L, hf_L]
  push_cast
  rw [div_mul_div_comm]
  congr 1
  ring

/-- **Kuhlmann, Corollary 11.14** (finite case): in an arbitrary finite tower `K ≤ E ≤ L` inside
`AlgebraicClosure K`, `(L/K, v)` is h-defectless (`defect = 1`) if and only if both `(L/E, v')`
and `(E/K, w)` are h-defectless. -/
theorem defect_eq_one_tower_iff {E L : IntermediateField K K̃} (hEL : E ≤ L)
    [FiniteDimensional K L]
    (v : extensions K L) (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1)
    (L' : IntermediateField E (AlgebraicClosure E))
    (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
    (v' : letI := w.1; extensions E L')
    (hv' : @ValuativeRel.comap (IntermediateField.extendScalars hEL) L' _ _ v'.1 e.toRingHom =
      v.1) :
    defect L v = 1 ↔ (letI := w.1; defect L' v' = 1) ∧ defect E w = 1 := by
  let L_E : IntermediateField E K̃ := IntermediateField.extendScalars hEL
  let eqL : L_E ≃ₐ[K] L :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : FiniteDimensional K L_E := eqL.symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional K E := FiniteDimensional.left K E L_E
  have : FiniteDimensional E L_E := FiniteDimensional.right K E L_E
  have : FiniteDimensional E L' := e.toLinearEquiv.finiteDimensional
  have hmul := defect_tower hEL v w hw L' e v' hv'
  have h1 : (1 : ℚ) ≤ (letI := w.1; defect L' v') := by
    let := w.1
    exact one_le_defect L' v'
  have h2 : (1 : ℚ) ≤ defect E w := one_le_defect E w
  constructor
  · intro h
    rw [h] at hmul
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hL', hE⟩
    rw [hmul, hL', hE, mul_one]

/-- Given a tower `K ≤ E ≤ L` inside `K̃` and compatible extensions `v` on `L` and `w` on `E`,
construct an `E`-isomorphic copy `L' ≤ AlgebraicClosure E` of `L` together with the transported
valuation extension `v' : extensions E L'` matching `localDegree_tower` and `defect_tower`. -/
theorem exists_algEquiv_intermediateField_extensions {E L : IntermediateField K K̃} (hEL : E ≤ L)
    (v : extensions K L) (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1) :
    ∃ (L' : IntermediateField E (AlgebraicClosure E))
      (e : IntermediateField.extendScalars hEL ≃ₐ[E] L')
      (v' : letI := w.1; extensions E L'),
      @ValuativeRel.comap (IntermediateField.extendScalars hEL) L' _ _ v'.1 e.toRingHom =
        v.1 := by
  let L_E : IntermediateField E K̃ := IntermediateField.extendScalars hEL
  have : Algebra.IsAlgebraic E K̃ := Algebra.IsAlgebraic.tower_top (K := K) E (A := K̃)
  let φ : L_E →ₐ[E] AlgebraicClosure E := IsAlgClosed.lift
  let L' : IntermediateField E (AlgebraicClosure E) := φ.fieldRange
  let e : L_E ≃ₐ[E] L' := AlgEquiv.ofInjectiveField φ
  let : ValuativeRel E := w.1
  let : ValuativeRel L_E := v.1
  let vE : extensions E L_E := ⟨v.1, ⟨fun a b ↦ by
    change v.1.vle (IntermediateField.inclusion hEL a) (IntermediateField.inclusion hEL b) ↔
      w.1.vle a b
    rw [← hw, @comap_vle_iff E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom]
    rfl⟩⟩
  let v' : extensions E L' := extensionsEquivOfAlgEquiv e vE
  refine ⟨L', e, v', ?_⟩
  ext x y
  rw [@comap_vle_iff L_E L' _ _ v'.1 e.toRingHom, coe_extensionsEquivOfAlgEquiv_apply,
    @comap_vle_iff L' L_E _ _ vE.1 e.symm.toRingHom]
  change v.1.vle (e.symm (e x)) (e.symm (e y)) ↔ v.1.vle x y
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- **Kuhlmann, Corollary 11.14** (downward h-defectlessness, finite case): if `K ≤ E ≤ L` inside
`K̃` with `L / K` finite and `defect L v = 1`, and `w` is the restriction of `v` to `E`, then
`defect E w = 1`. -/
theorem defect_eq_one_of_le {E L : IntermediateField K K̃} (hEL : E ≤ L)
    [FiniteDimensional K L] (v : extensions K L) (hd : defect L v = 1)
    (w : extensions K E)
    (hw : @ValuativeRel.comap E L _ _ v.1 (IntermediateField.inclusion hEL).toRingHom = w.1) :
    defect E w = 1 := by
  obtain ⟨L', e, v', hv'⟩ := exists_algEquiv_intermediateField_extensions hEL v w hw
  exact ((defect_eq_one_tower_iff hEL v w hw L' e v' hv').mp hd).2

end GeneralLemma114

end ValuativeRel
