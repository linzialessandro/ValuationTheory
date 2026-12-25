/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Ramification.ResidueSurjective

/-!
# Structure of the inertia field (Kuhlmann, Theorem 7.13)

Let `L/K` be a normal algebraic extension of valued fields (of arbitrary degree, rank, and
characteristic, separable or inseparable), with decomposition field `Z = decompositionField K`
and inertia field `T = inertiaField K`. Building on `residueAutHom_surjective` and Lemma 7.14
from `ResidueSurjective.lean` and Lemma 7.12 (`isImmediate_decompositionField`) from
`Henselian/Immediate.lean`, this file proves the core parts of **Kuhlmann, Theorem 7.13**:

* `ValuativeExtension.inertiaFieldGalEquiv` : the Galois group isomorphism
  `(T ≃ₐ[Z] T) ≃* (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L])`.
* `ValuativeExtension.isPurelyInseparable_residueField_inertiaField` : `𝓀[L] / 𝓀[T]` is purely
  inseparable.
* `ValuativeExtension.finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField`,
  `ValuativeExtension.ramificationIdx_eq_one_of_finite_normal_le_inertiaField`,
  `ValuativeExtension.isGalois_residueField_of_finite_normal_le_inertiaField` : for any `K₀` with
  `Z ≤ K₀` and any finite normal subextension `E/K₀` inside `T`, `[E : K₀] = f(E/K₀)`,
  `e(E/K₀) = 1`, and `𝓀[E] / 𝓀[K₀]` is Galois.
* `ValuativeExtension.mapValueGroupWithZero_inertiaField_surjective` : `vT = vK`
  (`mapValueGroupWithZero K T` is surjective).
* `ValuativeExtension.isSeparable_residueField_inertiaField` and
  `ValuativeExtension.fieldRange_residueField_inertiaField_eq_separableClosure` : `𝓀[T]` is the
  relative separable algebraic closure of `𝓀[K]` in `𝓀[L]`.

The degree formula `[K₁ : K₀] = [𝓀[K₁] : 𝓀[K₀]]` for arbitrary finite `K₁ / K₀`
between `Z` and `T` is in `ValuationTheory.Ramification.InertiaDegree`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.4, Theorem 7.13.
-/

@[expose] public section

open scoped Pointwise ValuativeRel

namespace ValuativeExtension

section Helpers

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- Equipping an intermediate field `E` of `L/K` with `ValuativeRel.comap (algebraMap E L)` makes
`E/K` a `ValuativeExtension`. -/
theorem valuativeExtension_of_intermediateField (E : IntermediateField K L) :
    letI := ValuativeRel.comap (algebraMap E L)
    ValuativeExtension K E := by
  let := ValuativeRel.comap (algebraMap E L)
  exact ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ← IsScalarTower.algebraMap_apply K E L,
      ← IsScalarTower.algebraMap_apply K E L, ValuativeExtension.vle_iff_vle]⟩

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Equipping `E ≤ F` with `ValuativeRel.comap` makes `IntermediateField.extendScalars hEF` a
`ValuativeExtension` of `E`. -/
theorem valuativeExtension_extendScalars {E F : IntermediateField K L} (hEF : E ≤ F) :
    letI := ValuativeRel.comap (algebraMap E L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hEF) L)
    ValuativeExtension E (IntermediateField.extendScalars hEF) := by
  let := ValuativeRel.comap (algebraMap E L)
  let := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hEF) L)
  exact ⟨fun _ _ ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩

end Helpers

section InertiaField

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
  [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]

/-- **Kuhlmann, Theorem 7.13** (`Gal(T/Z) ≃* Aut(𝓀[L]/𝓀[K])`): the Galois group of the
inertia field `T` over the decomposition field `Z` is canonically isomorphic to
`𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]`. -/
noncomputable def inertiaFieldGalEquiv :
    (IntermediateField.extendScalars
        (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L)) ≃ₐ[
          ValuativeRel.decompositionField K (L := L)]
      IntermediateField.extendScalars
        (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))) ≃*
      (𝓀[L] ≃ₐ[𝓀[K]] 𝓀[L]) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let Z := ValuativeRel.decompositionField K (L := L)
  let T := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := L))
  haveI : IsGalois Z T := ValuationSubring.isGalois_inertiaField_over_decompositionField B
  have hZfix : Z.fixingSubgroup = B.decompositionSubgroup K :=
    ValuationSubring.fixingSubgroup_decompositionField B
  let eDZ : B.decompositionSubgroup K ≃* (L ≃ₐ[Z] L) :=
    (MulEquiv.subgroupCongr hZfix.symm).trans Z.fixingSubgroupEquiv
  let res : B.decompositionSubgroup K →* (T ≃ₐ[Z] T) :=
    (AlgEquiv.restrictNormalHom T).comp eDZ.toMonoidHom
  have hres_surj : Function.Surjective res :=
    (AlgEquiv.restrictNormalHom_surjective L).comp eDZ.surjective
  have hres_ker : res.ker = B.inertiaSubgroup K := by
    ext g
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, AlgEquiv.ext_iff,
      ← ValuationSubring.subgroupOf_inertiaGroup_decompositionSubgroup B, Subgroup.mem_subgroupOf,
      ← ValuationSubring.fixingSubgroup_inertiaField B, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have h1 := congrArg Subtype.val (h ⟨x, hx⟩)
      have hcomm := AlgEquiv.restrictNormal_commutes (eDZ g) T ⟨x, hx⟩
      change ((AlgEquiv.restrictNormalHom T (eDZ g)) ⟨x, hx⟩ : L) = (eDZ g) x at hcomm
      have heDZ : (eDZ g) x = g.1 x := rfl
      rw [← heDZ, ← hcomm]
      exact h1
    · intro h y
      apply Subtype.ext
      have hcomm := AlgEquiv.restrictNormal_commutes (eDZ g) T y
      change ((AlgEquiv.restrictNormalHom T (eDZ g)) y : L) = (eDZ g) y.1 at hcomm
      have heDZ : (eDZ g) y.1 = g.1 y.1 := rfl
      rw [hcomm, heDZ]
      exact h y.1 y.2
  exact ((QuotientGroup.quotientMulEquivOfEq hres_ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective res hres_surj)).symm.trans
      (decompositionQuotientInertiaEquiv (K := K) (L := L))

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.13** (`𝓀[L] / 𝓀[T]` is purely inseparable): for any normal algebraic
valuative extension `L/K`, the residue field `𝓀[L]` is purely inseparable over `𝓀[T]`. -/
theorem isPurelyInseparable_residueField_inertiaField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    IsPurelyInseparable 𝓀[ValuativeRel.inertiaField K (L := L)] 𝓀[L] := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let T := ValuativeRel.inertiaField K (L := L)
  let := ValuativeRel.comap (algebraMap T L)
  have : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have htriv : ∀ τ : 𝓀[L] ≃ₐ[𝓀[T]] 𝓀[L], τ = 1 := fun τ ↦ by
    obtain ⟨g, rfl⟩ := residueAutHom_surjective (K := T) (L := L) τ
    have hg_fix : (T.fixingSubgroupEquiv.symm g.1).1 ∈ B.inertiaGroup K := by
      rw [← ValuationSubring.fixingSubgroup_inertiaField B]
      exact (T.fixingSubgroupEquiv.symm g.1).2
    have hg_i : g.1 ∈ B.inertiaGroup T :=
      (ValuationSubring.mem_inertiaGroup_intermediateField_iff B T g.1).mpr hg_fix
    have hg_ker : g ∈ (residueAutHom T L).ker := by
      rw [ker_residueAutHom, ← ValuationSubring.subgroupOf_inertiaGroup_decompositionSubgroup B]
      exact hg_i
    exact MonoidHom.mem_ker.mp hg_ker
  let S := separableClosure 𝓀[T] 𝓀[L]
  have hS_bot : S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hfix : ∀ ρ : Gal(S/𝓀[T]), ρ ⟨x, hx⟩ = ⟨x, hx⟩ := fun ρ ↦ by
      let ρL : 𝓀[L] ≃ₐ[𝓀[T]] 𝓀[L] := ρ.liftNormal 𝓀[L]
      have h1 : ρL = 1 := htriv ρL
      apply Subtype.ext
      calc (ρ ⟨x, hx⟩ : 𝓀[L]) = ρL x :=
            (AlgEquiv.liftNormal_commutes ρ 𝓀[L] ⟨x, hx⟩).symm
        _ = x := by simp [h1]
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (⟨x, hx⟩ : S)).mpr hfix)
    exact IntermediateField.mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩
  let q := ringExpChar 𝓀[T]
  have : ExpChar S q := expChar_of_injective_ringHom (algebraMap 𝓀[T] S).injective q
  rw [isPurelyInseparable_iff_pow_mem 𝓀[T] q]
  intro ζ
  obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem S q ζ
  have hy_bot : y.1 ∈ (⊥ : IntermediateField 𝓀[T] 𝓀[L]) := hS_bot ▸ y.2
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hy_bot
  exact ⟨n, c, hc.trans hy⟩

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- Core finite-normal step of **Kuhlmann, Theorem 7.13**: for any `K₀` with `Z ≤ K₀` and any
finite normal intermediate field `E` of `L / K₀` contained in `T`,
`[E : K₀] = f(E/K₀)`, `e(E/K₀) = 1`, and `𝓀[E] / 𝓀[K₀]` is Galois. -/
private theorem inertiaField_finite_normal_properties
    {K₀ E : IntermediateField K L} (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀E : K₀ ≤ E) (hET : E ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀E)]
    [Normal K₀ (IntermediateField.extendScalars hK₀E)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀E) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀E) :=
      valuativeExtension_extendScalars hK₀E
    Module.finrank K₀ (IntermediateField.extendScalars hK₀E) =
        inertiaDeg K₀ (IntermediateField.extendScalars hK₀E) ∧
      ramificationIdx K₀ (IntermediateField.extendScalars hK₀E) = 1 ∧
      IsGalois 𝓀[K₀] 𝓀[IntermediateField.extendScalars hK₀E] := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let E₀ : IntermediateField K₀ L := IntermediateField.extendScalars hK₀E
  let := ValuativeRel.comap (algebraMap K₀ L)
  let := ValuativeRel.comap (algebraMap E₀ L)
  have : ValuativeExtension K₀ E₀ := valuativeExtension_extendScalars hK₀E
  have hBE₀ : (ValuativeRel.valuation E₀).valuationSubring = B.comap (algebraMap E₀ L) :=
    ValuativeRel.valuationSubring_comap (algebraMap E₀ L)
  have hE₀_sep : Algebra.IsSeparable K₀ E₀ := ⟨fun x ↦ by
    have hxK : IsSeparable K (x.1 : L) :=
      (ValuationSubring.mem_inertiaField_iff.mp (hET x.2)).2
    have hxK₀ : IsSeparable K₀ (x.1 : L) := IsSeparable.tower_top K₀ hxK
    change (minpoly K₀ x).Separable
    rwa [← minpoly.algHom_eq E₀.val E₀.val.injective x]⟩
  have hE₀_gal : IsGalois K₀ E₀ := ⟨⟩
  have hGdL : B.decompositionSubgroup K₀ = ⊤ :=
    (ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top
      (B := B) rfl).mp
      ((ValuationSubring.subsingleton_lyingOver_iff_decompositionField_le B K₀).mpr hZK₀)
  have hGdE₀ :
      (ValuativeRel.valuation E₀).valuationSubring.decompositionSubgroup K₀ = ⊤ := by
    rw [hBE₀, ← ValuationSubring.map_restrictNormalHom_decompositionSubgroup B E₀, hGdL,
      Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective L)]
  have hGiE₀ : (ValuativeRel.valuation E₀).valuationSubring.inertiaGroup K₀ = ⊥ := by
    rw [hBE₀, ← ValuationSubring.map_restrictNormalHom_inertiaGroup B E₀, eq_bot_iff]
    rintro _ ⟨σ, hσ, rfl⟩
    rw [Subgroup.mem_bot]
    ext y
    have hcomm := AlgEquiv.restrictNormal_commutes σ E₀ y
    change ((AlgEquiv.restrictNormalHom E₀ σ) y : L) = σ y.1 at hcomm
    have hσK : (K₀.fixingSubgroupEquiv.symm σ).1 ∈ B.inertiaGroup K :=
      (ValuationSubring.mem_inertiaGroup_intermediateField_iff B K₀ σ).mp hσ
    have hfix : (K₀.fixingSubgroupEquiv.symm σ).1 y.1 = y.1 :=
      (ValuationSubring.mem_inertiaField_iff.mp (hET y.2)).1 _ hσK
    rw [congrFun (K₀.coe_fixingSubgroupEquiv_symm_apply σ) y.1] at hfix
    exact hcomm.trans hfix
  have hker_bot : (residueAutHom K₀ E₀).ker = ⊥ := by
    rw [ker_residueAutHom,
      ← ValuationSubring.subgroupOf_inertiaGroup_decompositionSubgroup
        (ValuativeRel.valuation E₀).valuationSubring,
      hGiE₀]
    ext g
    simp
  have hbij : Function.Bijective (residueAutHom K₀ E₀) :=
    ⟨(MonoidHom.ker_eq_bot_iff _).mp hker_bot, residueAutHom_surjective⟩
  have hcard_dom :
      Nat.card ((ValuativeRel.valuation E₀).valuationSubring.decompositionSubgroup K₀) =
        Module.finrank K₀ E₀ := by
    rw [hGdE₀, Nat.card_congr (Subgroup.topEquiv (G := E₀ ≃ₐ[K₀] E₀)).toEquiv,
      IsGalois.card_aut_eq_finrank K₀ E₀]
  have hcard_res : Nat.card (𝓀[E₀] ≃ₐ[𝓀[K₀]] 𝓀[E₀]) = Module.finrank K₀ E₀ :=
    (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans hcard_dom
  have hfin_res : FiniteDimensional 𝓀[K₀] 𝓀[E₀] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := K₀) (L := E₀))
  have hcard_le : Nat.card (𝓀[E₀] ≃ₐ[𝓀[K₀]] 𝓀[E₀]) ≤ inertiaDeg K₀ E₀ := by
    change Nat.card (𝓀[E₀] ≃ₐ[𝓀[K₀]] 𝓀[E₀]) ≤
      Module.finrank 𝓀[K₀] 𝓀[E₀]
    have hinj :
        Function.Injective (fun f : 𝓀[E₀] ≃ₐ[𝓀[K₀]] 𝓀[E₀] ↦ f.toAlgHom) :=
      fun _ _ h ↦ AlgEquiv.ext fun x ↦ AlgHom.congr_fun h x
    exact (Nat.card_le_card_of_injective _ hinj).trans
      (card_algHom_le_finrank 𝓀[K₀] 𝓀[E₀] 𝓀[E₀])
  have hfund : ramificationIdx K₀ E₀ * inertiaDeg K₀ E₀ ≤ Module.finrank K₀ E₀ :=
    ramificationIdx_mul_inertiaDeg_le_finrank (K := K₀) (L := E₀)
  have he_ge : 1 ≤ ramificationIdx K₀ E₀ := one_le_ramificationIdx (K := K₀) (L := E₀)
  have hf_pos : 0 < inertiaDeg K₀ E₀ := inertiaDeg_pos (K := K₀) (L := E₀)
  have hf_eq : Module.finrank K₀ E₀ = inertiaDeg K₀ E₀ := by nlinarith
  have he_eq : ramificationIdx K₀ E₀ = 1 := by nlinarith
  have hgal_res : IsGalois 𝓀[K₀] 𝓀[E₀] :=
    IsGalois.of_card_aut_eq_finrank (F := 𝓀[K₀]) (E := 𝓀[E₀]) (hcard_res.trans hf_eq)
  exact ⟨hf_eq, he_eq, hgal_res⟩

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.13** (`[E : K₀] = f(E/K₀)` for finite normal `E/K₀` in `T`): for any
`K₀` with `Z ≤ K₀` and any finite normal intermediate field `E` of `L/K₀` contained in `T`,
`Module.finrank K₀ E = inertiaDeg K₀ E`. -/
theorem finrank_eq_inertiaDeg_of_finite_normal_le_inertiaField
    {K₀ E : IntermediateField K L} (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀E : K₀ ≤ E) (hET : E ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀E)]
    [Normal K₀ (IntermediateField.extendScalars hK₀E)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀E) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀E) :=
      valuativeExtension_extendScalars hK₀E
    Module.finrank K₀ (IntermediateField.extendScalars hK₀E) =
      inertiaDeg K₀ (IntermediateField.extendScalars hK₀E) :=
  (inertiaField_finite_normal_properties hZK₀ hK₀E hET).1

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.13** (`e(E/K₀) = 1` for finite normal `E/K₀` in `T`): for any `K₀`
with `Z ≤ K₀` and any finite normal intermediate field `E` of `L/K₀` contained in `T`,
`ramificationIdx K₀ E = 1`. -/
theorem ramificationIdx_eq_one_of_finite_normal_le_inertiaField
    {K₀ E : IntermediateField K L} (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀E : K₀ ≤ E) (hET : E ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀E)]
    [Normal K₀ (IntermediateField.extendScalars hK₀E)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀E) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀E) :=
      valuativeExtension_extendScalars hK₀E
    ramificationIdx K₀ (IntermediateField.extendScalars hK₀E) = 1 :=
  (inertiaField_finite_normal_properties hZK₀ hK₀E hET).2.1

omit [ValuativeRel K] [ValuativeExtension K L] in
/-- **Kuhlmann, Theorem 7.13** (`𝓀[E]/𝓀[K₀]` Galois for finite normal `E/K₀` in `T`). -/
theorem isGalois_residueField_of_finite_normal_le_inertiaField
    {K₀ E : IntermediateField K L} (hZK₀ : ValuativeRel.decompositionField K (L := L) ≤ K₀)
    (hK₀E : K₀ ≤ E) (hET : E ≤ ValuativeRel.inertiaField K (L := L))
    [FiniteDimensional K₀ (IntermediateField.extendScalars hK₀E)]
    [Normal K₀ (IntermediateField.extendScalars hK₀E)] :
    letI := ValuativeRel.comap (algebraMap K₀ L)
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars hK₀E) L)
    haveI : ValuativeExtension K₀ (IntermediateField.extendScalars hK₀E) :=
      valuativeExtension_extendScalars hK₀E
    IsGalois 𝓀[K₀] 𝓀[IntermediateField.extendScalars hK₀E] :=
  (inertiaField_finite_normal_properties hZK₀ hK₀E hET).2.2

omit [ValuativeRel K] [ValuativeExtension K L] in
private theorem exists_finite_normal_mem_inertiaField (x : ValuativeRel.inertiaField K (L := L)) :
    ∃ (E : IntermediateField K L) (hZE : ValuativeRel.decompositionField K (L := L) ≤ E),
      E ≤ ValuativeRel.inertiaField K (L := L) ∧ x.1 ∈ E ∧
      FiniteDimensional (ValuativeRel.decompositionField K (L := L))
        (IntermediateField.extendScalars hZE) ∧
      Normal (ValuativeRel.decompositionField K (L := L))
        (IntermediateField.extendScalars hZE) := by
  let B := (ValuativeRel.valuation L).valuationSubring
  let Z := ValuativeRel.decompositionField K (L := L)
  let T := ValuativeRel.inertiaField K (L := L)
  let TZ : IntermediateField Z L :=
    IntermediateField.extendScalars (ValuativeRel.decompositionField_le_inertiaField (K := K))
  let F : IntermediateField Z L := IntermediateField.adjoin Z ({x.1} : Set L)
  let E₀ : IntermediateField Z L := IntermediateField.normalClosure Z F L
  have : FiniteDimensional Z F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic x.1).isIntegral
  have hfin : FiniteDimensional Z E₀ := normalClosure.is_finiteDimensional Z F L
  have hnorm : Normal Z E₀ := normalClosure.normal Z F L
  have hE₀_le : E₀ ≤ TZ := by
    change (⨆ f : F →ₐ[Z] L, f.fieldRange) ≤ TZ
    refine iSup_le fun f ↦ ?_
    rintro y ⟨a, rfl⟩
    let σ : L ≃ₐ[Z] L :=
      AlgEquiv.ofBijective (f.liftNormal L) (Normal.toIsAlgebraic.algHom_bijective _)
    have hσa : f a = σ a.1 := (AlgHom.liftNormal_commutes f L a).symm
    let σ' : Z.fixingSubgroup := Z.fixingSubgroupEquiv.symm σ
    have hσ'_d : σ'.1 ∈ B.decompositionSubgroup K := by
      rw [← ValuationSubring.fixingSubgroup_decompositionField B]
      exact σ'.2
    have hB : σ'.1 • B = B := MulAction.mem_stabilizer_iff.mp hσ'_d
    have hT_map : T.map σ'.1.toAlgHom = T := by
      change (B.inertiaField K).map σ'.1.toAlgHom = B.inertiaField K
      rw [← ValuationSubring.inertiaField_smul σ'.1 B, hB]
    have hF_le : F ≤ TZ := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr x.2)
    have hmem : σ'.1 a.1 ∈ T.map σ'.1.toAlgHom :=
      (IntermediateField.mem_map _).mpr ⟨a.1, hF_le a.2, rfl⟩
    rw [hT_map] at hmem
    change f a ∈ T
    rw [hσa, ← congrFun (Z.coe_fixingSubgroupEquiv_symm_apply σ) a.1]
    exact hmem
  let E : IntermediateField K L := E₀.restrictScalars K
  have hZE : Z ≤ E := fun z hz ↦ E₀.algebraMap_mem ⟨z, hz⟩
  have hET : E ≤ T := hE₀_le
  have hxE : x.1 ∈ E := IntermediateField.le_normalClosure F
    (IntermediateField.mem_adjoin_simple_self Z x.1)
  have hE_eq : IntermediateField.extendScalars hZE = E₀ := IntermediateField.ext fun _ ↦ Iff.rfl
  refine ⟨E, hZE, hET, hxE, ?_, ?_⟩
  · exact (IntermediateField.equivOfEq hE_eq).symm.toLinearEquiv.finiteDimensional
  · exact Normal.of_algEquiv (IntermediateField.equivOfEq hE_eq).symm

/-- **Kuhlmann, Theorem 7.13** (`vT = vK`): the value group of the inertia field `T` coincides
with the value group of `K`, i.e. `mapValueGroupWithZero K T` is surjective. -/
theorem mapValueGroupWithZero_inertiaField_surjective :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    haveI : ValuativeExtension K (ValuativeRel.inertiaField K (L := L)) :=
      valuativeExtension_of_intermediateField _
    Function.Surjective (mapValueGroupWithZero K (ValuativeRel.inertiaField K (L := L))) := by
  let Z := ValuativeRel.decompositionField K (L := L)
  let T := ValuativeRel.inertiaField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  let := ValuativeRel.comap (algebraMap T L)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have hTL : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have himmZ : IsImmediate K Z := ValuativeRel.isImmediate_decompositionField (K := K) (L := L)
  intro α
  obtain ⟨x, rfl⟩ := ValuativeRel.valuation_surjective (K := T) α
  obtain ⟨E, hZE, hET, hxE, hfinE, hnormE⟩ := exists_finite_normal_mem_inertiaField x
  let E₀ : IntermediateField Z L := IntermediateField.extendScalars hZE
  let := ValuativeRel.comap (algebraMap E₀ L)
  have : ValuativeExtension Z E₀ := valuativeExtension_extendScalars hZE
  have : ValuativeExtension E₀ L := ValuativeExtension.of_comap E₀ L
  have he1 : ramificationIdx Z E₀ = 1 :=
    ramificationIdx_eq_one_of_finite_normal_le_inertiaField le_rfl hZE hET
  have hsurjZE₀ : Function.Surjective (mapValueGroupWithZero Z E₀) :=
    (ramificationIdx_eq_one_iff (K := Z) (L := E₀)).mp he1
  obtain ⟨γZ, hγZ⟩ := hsurjZE₀ (ValuativeRel.valuation E₀ ⟨x.1, hxE⟩)
  obtain ⟨γK, hγK⟩ := himmZ.1 γZ
  obtain ⟨k, rfl⟩ := ValuativeRel.valuation_surjective (K := K) γK
  refine ⟨ValuativeRel.valuation K k, ?_⟩
  apply (mapValueGroupWithZero_strictMono (A := T) (B := L)).injective
  rw [mapValueGroupWithZero_valuation (A := K) (B := T),
    mapValueGroupWithZero_valuation (A := T) (B := L),
    mapValueGroupWithZero_valuation (A := T) (B := L),
    ← IsScalarTower.algebraMap_apply K T L]
  have h1 := congrArg (mapValueGroupWithZero E₀ L) hγZ
  rw [← hγK, mapValueGroupWithZero_valuation (A := K) (B := Z),
    mapValueGroupWithZero_valuation (A := Z) (B := E₀),
    mapValueGroupWithZero_valuation (A := E₀) (B := L),
    mapValueGroupWithZero_valuation (A := E₀) (B := L)] at h1
  exact h1

/-- **Kuhlmann, Theorem 7.13** (`𝓀[T] / 𝓀[K]` is separable): the residue field of the inertia
field `T` is separable algebraic over `𝓀[K]`. -/
theorem isSeparable_residueField_inertiaField :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    haveI : ValuativeExtension K (ValuativeRel.inertiaField K (L := L)) :=
      valuativeExtension_of_intermediateField _
    Algebra.IsSeparable 𝓀[K] 𝓀[ValuativeRel.inertiaField K (L := L)] := by
  let Z := ValuativeRel.decompositionField K (L := L)
  let T := ValuativeRel.inertiaField K (L := L)
  let := ValuativeRel.comap (algebraMap Z L)
  let := ValuativeRel.comap (algebraMap T L)
  have hKZ : ValuativeExtension K Z := valuativeExtension_of_intermediateField Z
  have hKT : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have himmZ : IsImmediate K Z := ValuativeRel.isImmediate_decompositionField (K := K) (L := L)
  have hsurjKZ : Function.Surjective (algebraMap 𝓀[K] 𝓀[Z]) := himmZ.2
  refine ⟨fun ζ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective ζ
  obtain ⟨E, hZE, hET, hxE, hfinE, hnormE⟩ := exists_finite_normal_mem_inertiaField x.1
  let E₀ : IntermediateField Z L := IntermediateField.extendScalars hZE
  let := ValuativeRel.comap (algebraMap E₀ L)
  have hZE₀ : ValuativeExtension Z E₀ := valuativeExtension_extendScalars hZE
  have hgalE₀ : IsGalois 𝓀[Z] 𝓀[E₀] :=
    isGalois_residueField_of_finite_normal_le_inertiaField le_rfl hZE hET
  let ιET : E₀ →+* T :=
    { toFun := fun y ↦ ⟨y.1, hET y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hι_vle (a b : E₀) : ιET a ≤ᵥ ιET b ↔ a ≤ᵥ b := by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl
  let ιO : 𝒪[E₀] →+* 𝒪[T] :=
    { toFun := fun y ↦ ⟨ιET y.1, by
        change ValuativeRel.valuation T (ιET y.1) ≤ 1
        rw [← map_one (ValuativeRel.valuation T), ← (ValuativeRel.valuation T).vle_iff_le,
          ← map_one ιET, hι_vle, (ValuativeRel.valuation E₀).vle_iff_le, map_one]
        exact y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hιO_local : IsLocalHom ιO := ⟨fun y hy ↦ by
    by_contra hnu
    have hlt : ValuativeRel.valuation E₀ y.1 < 1 := by
      have h1 : y.1 ∈ (ValuativeRel.valuation E₀).valuationSubring.nonunits := by
        let e := integerEquivValuationSubring E₀
        have hu : IsUnit y ↔ IsUnit (e y) :=
          ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
        change ((e y : (ValuativeRel.valuation E₀).valuationSubring) : E₀) ∈
          (ValuativeRel.valuation E₀).valuationSubring.nonunits
        rw [ValuationSubring.coe_mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
          mem_nonunits_iff, ← hu]
        exact hnu
      exact ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mp h1
    have hltT : ValuativeRel.valuation T (ιO y).1 < 1 := by
      rw [← map_one (ValuativeRel.valuation T), ← (ValuativeRel.valuation T).vlt_iff_lt,
        ← ValuativeRel.not_vle]
      intro hge
      change (1 : T) ≤ᵥ ιET y.1 at hge
      have hge' : (1 : E₀) ≤ᵥ y.1 := (hι_vle 1 y.1).mp (by simpa using hge)
      rw [(ValuativeRel.valuation E₀).vle_iff_le, map_one] at hge'
      exact hlt.not_ge hge'
    have hnuT : ιO y ∈ IsLocalRing.maximalIdeal 𝒪[T] := by
      have h1 : (ιO y).1 ∈ (ValuativeRel.valuation T).valuationSubring.nonunits :=
        ValuativeRel.mem_nonunits_valuationSubring_iff_valuation_lt_one.mpr hltT
      let e := integerEquivValuationSubring T
      have hu : IsUnit (ιO y) ↔ IsUnit (e (ιO y)) :=
        ⟨fun h ↦ h.map e.toRingHom, fun h ↦ by simpa [e] using h.map e.symm.toRingHom⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu, ← mem_nonunits_iff,
        ← IsLocalRing.mem_maximalIdeal]
      exact ValuationSubring.coe_mem_nonunits_iff.mp h1
    exact hnuT hy⟩
  let fRes : 𝓀[E₀] →+* 𝓀[T] := IsLocalRing.ResidueField.map ιO
  let eKZ : 𝓀[K] ≃+* 𝓀[Z] := RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[Z])
    ⟨(algebraMap 𝓀[K] 𝓀[Z]).injective, hsurjKZ⟩
  have hfRes_comm (c : 𝓀[K]) :
      fRes (algebraMap 𝓀[Z] 𝓀[E₀] (eKZ c)) = algebraMap 𝓀[K] 𝓀[T] c := by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    change fRes (algebraMap 𝓀[Z] 𝓀[E₀]
        (algebraMap 𝓀[K] 𝓀[Z] (IsLocalRing.residue 𝒪[K] a))) = _
    rw [IsLocalRing.ResidueField.algebraMap_residue, IsLocalRing.ResidueField.algebraMap_residue,
      IsLocalRing.ResidueField.algebraMap_residue]
    exact IsLocalRing.ResidueField.map_residue ιO _
  have hxE₀_int : (⟨x.1.1, hxE⟩ : E₀) ∈ 𝒪[E₀] := by
    change ValuativeRel.valuation E₀ ⟨x.1.1, hxE⟩ ≤ 1
    rw [← map_one (ValuativeRel.valuation E₀), ← (ValuativeRel.valuation E₀).vle_iff_le,
      ← hι_vle, map_one, (ValuativeRel.valuation T).vle_iff_le, map_one]
    exact x.2
  let ζ₀ : 𝓀[E₀] := IsLocalRing.residue 𝒪[E₀] ⟨⟨x.1.1, hxE⟩, hxE₀_int⟩
  have hζ_eq : fRes ζ₀ = IsLocalRing.residue 𝒪[T] x :=
    IsLocalRing.ResidueField.map_residue ιO ⟨⟨x.1.1, hxE⟩, hxE₀_int⟩
  have hsepZ : IsSeparable 𝓀[Z] ζ₀ := Algebra.IsSeparable.isSeparable 𝓀[Z] ζ₀
  let pK : Polynomial 𝓀[K] := (minpoly 𝓀[Z] ζ₀).map eKZ.symm.toRingHom
  have hpK_sep : pK.Separable :=
    (Polynomial.separable_map eKZ.symm.toRingHom).mpr hsepZ
  have hpK_aeval : Polynomial.aeval (IsLocalRing.residue 𝒪[T] x) pK = 0 := by
    rw [← hζ_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap 𝓀[K] 𝓀[T]).comp eKZ.symm.toRingHom =
        fRes.comp (algebraMap 𝓀[Z] 𝓀[E₀]) := by
      ext z
      obtain ⟨c, rfl⟩ := eKZ.surjective z
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.symm_apply_apply]
      exact (hfRes_comm c).symm
    rw [hcomp, ← Polynomial.hom_eval₂]
    change fRes (Polynomial.aeval ζ₀ (minpoly 𝓀[Z] ζ₀)) = 0
    rw [minpoly.aeval, map_zero]
  exact hpK_sep.of_dvd (minpoly.dvd 𝓀[K] _ hpK_aeval)

/-- **Kuhlmann, Theorem 7.13** (`𝓀[T]` is the relative separable closure of `𝓀[K]` in
`𝓀[L]`): the image of `𝓀[T]` in `𝓀[L]` equals `separableClosure 𝓀[K] 𝓀[L]`. -/
theorem fieldRange_residueField_inertiaField_eq_separableClosure :
    letI := ValuativeRel.comap (algebraMap (ValuativeRel.inertiaField K (L := L)) L)
    haveI : ValuativeExtension K (ValuativeRel.inertiaField K (L := L)) :=
      valuativeExtension_of_intermediateField _
    haveI : ValuativeExtension (ValuativeRel.inertiaField K (L := L)) L :=
      ValuativeExtension.of_comap _ L
    (IsScalarTower.toAlgHom 𝓀[K] 𝓀[ValuativeRel.inertiaField K (L := L)] 𝓀[L]).fieldRange =
      separableClosure 𝓀[K] 𝓀[L] := by
  let T := ValuativeRel.inertiaField K (L := L)
  let := ValuativeRel.comap (algebraMap T L)
  have : ValuativeExtension K T := valuativeExtension_of_intermediateField T
  have : ValuativeExtension T L := ValuativeExtension.of_comap T L
  have hsepT : Algebra.IsSeparable 𝓀[K] 𝓀[T] :=
    isSeparable_residueField_inertiaField (K := K) (L := L)
  have hpi : IsPurelyInseparable 𝓀[T] 𝓀[L] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := L)
  ext α
  rw [AlgHom.mem_fieldRange, mem_separableClosure_iff]
  constructor
  · rintro ⟨β, rfl⟩
    have hβ := hsepT.isSeparable 𝓀[K] β
    rwa [IsSeparable, ← minpoly.algHom_eq (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T] 𝓀[L])
      (IsScalarTower.toAlgHom 𝓀[K] 𝓀[T] 𝓀[L]).injective β] at hβ
  · intro hα_sep
    have hα_sepT : IsSeparable 𝓀[T] α := IsSeparable.tower_top 𝓀[T] hα_sep
    have hdeg1 : (minpoly 𝓀[T] α).natDegree = 1 := by
      let q := ringExpChar 𝓀[T]
      obtain ⟨n, a, ha⟩ := IsPurelyInseparable.pow_mem 𝓀[T] q α
      have hX : Polynomial.aeval α (Polynomial.X ^ (q ^ n) - Polynomial.C a) = 0 := by
        simp [ha]
      have hdvd : minpoly 𝓀[T] α ∣ Polynomial.X ^ (q ^ n) - Polynomial.C a :=
        minpoly.dvd 𝓀[T] α hX
      have hmap : (Polynomial.X ^ (q ^ n) - Polynomial.C a : Polynomial 𝓀[T]).map
          (algebraMap 𝓀[T] 𝓀[L]) = (Polynomial.X - Polynomial.C α) ^ (q ^ n) := by
        have : ExpChar 𝓀[L] q :=
          expChar_of_injective_ringHom (algebraMap 𝓀[T] 𝓀[L]).injective q
        rw [sub_pow_expChar_pow (p := q)]
        simp [ha]
      have hmin_dvd : (minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L]) ∣
          (Polynomial.X - Polynomial.C α) ^ (q ^ n) := by
        rw [← hmap]
        exact Polynomial.map_dvd (algebraMap 𝓀[T] 𝓀[L]) hdvd
      have hnodup : ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots.Nodup :=
        Polynomial.nodup_roots (Polynomial.Separable.map hα_sepT)
      have hsplits : ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).Splits :=
        ((Polynomial.Splits.X_sub_C α).pow _).of_dvd
          (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)) hmin_dvd
      have hcard : ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots.card =
          (minpoly 𝓀[T] α).natDegree := by
        rw [Polynomial.splits_iff_card_roots.mp hsplits,
          Polynomial.natDegree_map_eq_of_injective (algebraMap 𝓀[T] 𝓀[L]).injective]
      have hroots_sub :
          ∀ r ∈ ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots, r = α := by
        intro r hr
        have hr_pow : r ∈ ((Polynomial.X - Polynomial.C α) ^ (q ^ n)).roots :=
          Multiset.mem_of_le (Polynomial.roots.le_of_dvd
            (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero α)) hmin_dvd) hr
        rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.mem_nsmul] at hr_pow
        exact Multiset.mem_singleton.mp hr_pow.2
      have hle1 : ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots.card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨r₁, r₂, hr₁, hr₂, hne⟩ :
            ∃ r₁ r₂,
              r₁ ∈ ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots ∧
              r₂ ∈ ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots ∧
              r₁ ≠ r₂ := by
          classical
          have hcard_fs :
              ((minpoly 𝓀[T] α).map (algebraMap 𝓀[T] 𝓀[L])).roots.toFinset.card > 1 := by
            rwa [Multiset.toFinset_card_of_nodup hnodup]
          obtain ⟨r₁, hr₁, r₂, hr₂, hne⟩ := Finset.one_lt_card.mp hcard_fs
          exact ⟨r₁, r₂, Multiset.mem_toFinset.mp hr₁,
            Multiset.mem_toFinset.mp hr₂, hne⟩
        exact hne ((hroots_sub r₁ hr₁).trans (hroots_sub r₂ hr₂).symm)
      have hpos : 0 < (minpoly 𝓀[T] α).natDegree :=
        minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := 𝓀[T]) α).isIntegral
      omega
    have hmon : (minpoly 𝓀[T] α).Monic :=
      minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := 𝓀[T]) α).isIntegral
    have hlin :
        minpoly 𝓀[T] α = Polynomial.X + Polynomial.C ((minpoly 𝓀[T] α).coeff 0) := by
      have hdeg_le : (minpoly 𝓀[T] α).degree ≤ 1 :=
        Polynomial.degree_le_of_natDegree_le hdeg1.le
      have heq := Polynomial.eq_X_add_C_of_degree_le_one hdeg_le
      have hlc : (minpoly 𝓀[T] α).coeff 1 = 1 := by
        rw [← hdeg1]
        exact hmon.leadingCoeff
      simpa [hlc] using heq
    refine ⟨-(minpoly 𝓀[T] α).coeff 0, ?_⟩
    have haeval := minpoly.aeval 𝓀[T] α
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
    change algebraMap 𝓀[T] 𝓀[L] (-(minpoly 𝓀[T] α).coeff 0) = α
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left haeval).symm

end InertiaField

end ValuativeExtension
