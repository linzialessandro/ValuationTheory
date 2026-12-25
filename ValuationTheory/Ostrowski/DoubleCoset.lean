/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.GroupTheory.DoubleCoset

/-!
# Double cosets and compositum degrees (Kuhlmann, Lemma 7.46)

This file formalizes Kuhlmann's Lemma 7.46 (§7.9), which relates the degree `[L : K]` of a finite
extension `L/K` to the degrees `[ι L ⊔ K' : K']` over an algebraic extension `K'/K`, indexed by the
double cosets `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)` inside `K̃ = AlgebraicClosure K`.

## Main results

* `ValuativeRel.doubleCoset_mk_eq_iff_exists_fixing`,
  `ValuativeRel.doubleCoset_mk_eq_iff_exists_algEquiv` : **Kuhlmann, Lemma 7.46(a)** — two
  automorphisms `ι₁, ι₂ ∈ Gal(K̃/K)` lie in the same double coset if and only if `ι₂ ∘ ι₁⁻¹` on
  `ι₁ L` extends to a `K'`-algebra isomorphism `ι₁ L ⊔ K' ≃ₐ[K'] ι₂ L ⊔ K'`.
* `ValuativeRel.finrank_compositum_eq_of_doubleCoset_mk_eq` : the degree `[ι L ⊔ K' : K']` depends
  only on the double coset of `ι`.
* `ValuativeRel.fixingSubgroup_lift_separableClosure` : `Gal(K̃ / K_s) = Gal(K̃ / L)`.
* `ValuativeRel.sum_finrank_compositum_of_isSeparable` : **Kuhlmann, Lemma 7.46(b)/(c)** for
  separable `L/K`, equation (7.23).
* `ValuativeRel.instFiniteDoubleCosetFixingSubgroup` : finiteness of the double coset space for
  finite `L/K`.

The extension of Lemma 7.46(c) to arbitrary finite `L/K` and separable `K'/K` (equation (7.22)
with `q_i = 1`) lives in `ValuationTheory.Ostrowski.LocalDegree`, alongside Lemma 7.47 and
Corollary 7.48.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.9 (“The fundamental inequality”),
  Lemma 7.46, equations (7.22)–(7.23).
-/

@[expose] public section

universe u

namespace ValuativeRel

section Lemma746

variable {K : Type u} [Field K]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, Lemma 7.46(a)** (group-action form): `ι₁, ι₂ ∈ Gal(K̃/K)` represent the same double
coset in `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)` if and only if there is `σ ∈ Gal(K̃/K')` agreeing with
`ι₂ ∘ ι₁⁻¹` on `ι₁ L`, i.e., `ι₂ x = σ (ι₁ x)` for all `x ∈ L`. -/
theorem doubleCoset_mk_eq_iff_exists_fixing (K' L : IntermediateField K K̃)
    (ι₁ ι₂ : K̃ ≃ₐ[K] K̃) :
    DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₁ =
        DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₂ ↔
      ∃ σ ∈ K'.fixingSubgroup, ∀ x ∈ L, ι₂ x = σ (ι₁ x) := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨σ, hσ, τ, hτ, rfl⟩
    refine ⟨σ, hσ, fun x hx ↦ ?_⟩
    have hτx : τ x = x := (L.mem_fixingSubgroup_iff τ).mp hτ x hx
    simp [AlgEquiv.mul_apply, hτx]
  · rintro ⟨σ, hσ, h⟩
    refine ⟨σ, hσ, ι₁⁻¹ * σ⁻¹ * ι₂, (L.mem_fixingSubgroup_iff _).mpr fun x hx ↦ ?_, ?_⟩
    · simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
      rw [h x hx, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
    · simp [mul_assoc]

/-- **Kuhlmann, Lemma 7.46(a)** (isomorphism form): `ι₁, ι₂ ∈ Gal(K̃/K)` represent the same double
coset in `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)` if and only if `ι₂ ∘ ι₁⁻¹ : ι₁ L → ι₂ L` extends to a
`K'`-algebra equivalence `ι₁ L ⊔ K' ≃ₐ[K'] ι₂ L ⊔ K'`. -/
theorem doubleCoset_mk_eq_iff_exists_algEquiv (K' L : IntermediateField K K̃)
    (ι₁ ι₂ : K̃ ≃ₐ[K] K̃) :
    DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₁ =
        DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₂ ↔
      ∃ φ : IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₁.toAlgHom ⊔ K') ≃ₐ[K']
          IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₂.toAlgHom ⊔ K'),
        ∀ x : L,
          (φ ⟨ι₁ x.1, (le_sup_left : L.map ι₁.toAlgHom ≤ L.map ι₁.toAlgHom ⊔ K')
            ⟨x.1, x.2, rfl⟩⟩ : K̃) = ι₂ x.1 := by
  rw [doubleCoset_mk_eq_iff_exists_fixing]
  constructor
  · rintro ⟨σ, hσ, h⟩
    have hmap : (L.map ι₁.toAlgHom ⊔ K').map σ.toAlgHom = L.map ι₂.toAlgHom ⊔ K' := by
      rw [IntermediateField.map_sup]
      congr 1
      · ext y
        simp only [IntermediateField.mem_map, AlgEquiv.coe_toAlgHom]
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, h x hx⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨ι₁ x, ⟨x, hx, rfl⟩, (h x hx).symm⟩
      · ext y
        simp only [IntermediateField.mem_map, AlgEquiv.coe_toAlgHom]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rwa [(K'.mem_fixingSubgroup_iff σ).mp hσ x hx]
        · intro hy
          exact ⟨y, hy, (K'.mem_fixingSubgroup_iff σ).mp hσ y hy⟩
    let φ : IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₁.toAlgHom ⊔ K') ≃ₐ[K']
        IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₂.toAlgHom ⊔ K') :=
      { toFun := fun z ↦ ⟨σ z.1, by
          change σ z.1 ∈ L.map ι₂.toAlgHom ⊔ K'
          rw [← hmap]
          exact ⟨z.1, z.2, rfl⟩⟩
        invFun := fun z ↦ ⟨σ.symm z.1, by
          have hz : z.1 ∈ (L.map ι₁.toAlgHom ⊔ K').map σ.toAlgHom := hmap.symm ▸ z.2
          obtain ⟨w, hw, hwz⟩ := (IntermediateField.mem_map _).mp hz
          simpa [← hwz] using hw⟩
        left_inv := fun z ↦ Subtype.ext (σ.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (σ.apply_symm_apply z.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul σ _ _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add σ _ _)
        commutes' := fun c ↦ Subtype.ext ((K'.mem_fixingSubgroup_iff σ).mp hσ c.1 c.2) }
    exact ⟨φ, fun x ↦ (h x.1 x.2).symm⟩
  · rintro ⟨φ, hφ⟩
    let M₁ := IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₁.toAlgHom ⊔ K')
    let M₂ := IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₂.toAlgHom ⊔ K')
    let ψ : M₁ →ₐ[K'] K̃ := M₂.val.comp φ.toAlgHom
    let σ' : K̃ ≃ₐ[K'] K̃ :=
      AlgEquiv.ofBijective (ψ.liftNormal K̃) (Normal.toIsAlgebraic.algHom_bijective _)
    let σ : K̃ ≃ₐ[K] K̃ := (K'.fixingSubgroupEquiv.symm σ').1
    have hσ_mem : σ ∈ K'.fixingSubgroup := (K'.fixingSubgroupEquiv.symm σ').2
    have hσ_apply (y : K̃) : σ y = σ' y := congrFun (K'.coe_fixingSubgroupEquiv_symm_apply σ') y
    refine ⟨σ, hσ_mem, fun x hx ↦ ?_⟩
    rw [hσ_apply]
    have hcomm := AlgHom.liftNormal_commutes ψ K̃
      (⟨ι₁ x, (le_sup_left : L.map ι₁.toAlgHom ≤ L.map ι₁.toAlgHom ⊔ K')
        ⟨x, hx, rfl⟩⟩ : M₁)
    exact (hφ ⟨x, hx⟩).symm.trans hcomm.symm

/-- The compositum degree `[ι L ⊔ K' : K']` depends only on the double coset of `ι` in
`Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)`. -/
theorem finrank_compositum_eq_of_doubleCoset_mk_eq (K' L : IntermediateField K K̃)
    {ι₁ ι₂ : K̃ ≃ₐ[K] K̃}
    (h : DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₁ =
      DoubleCoset.mk K'.fixingSubgroup L.fixingSubgroup ι₂) :
    Module.finrank K'
        (IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₁.toAlgHom ⊔ K')) =
      Module.finrank K'
        (IntermediateField.extendScalars (le_sup_right : K' ≤ L.map ι₂.toAlgHom ⊔ K')) := by
  obtain ⟨φ, -⟩ := (doubleCoset_mk_eq_iff_exists_algEquiv K' L ι₁ ι₂).mp h
  exact φ.toLinearEquiv.finrank_eq

/-- The fixing subgroup in `Gal(K̃/K)` of the separable closure of `K` in `L` equals `Gal(K̃/L)`. -/
theorem fixingSubgroup_lift_separableClosure (L : IntermediateField K K̃) :
    (IntermediateField.lift (separableClosure K L)).fixingSubgroup = L.fixingSubgroup := by
  let Ks := IntermediateField.lift (separableClosure K L)
  apply le_antisymm
  · intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
    intro x hx
    let p := ringExpChar (separableClosure K L)
    obtain ⟨n, a, ha⟩ :=
      IsPurelyInseparable.pow_mem (separableClosure K L) p (⟨x, hx⟩ : L)
    have hq_mem : x ^ p ^ n ∈ Ks := by
      have hval : (a.1 : K̃) = x ^ p ^ n := by
        simpa [p] using congrArg (fun y : L ↦ (y : K̃)) ha
      rw [← hval]
      exact (IntermediateField.mem_lift a.1).mpr a.2
    have hpow : (τ x) ^ p ^ n = x ^ p ^ n := by
      rw [← map_pow, hτ _ hq_mem]
    have : ExpChar K̃ p :=
      expChar_of_injective_ringHom (algebraMap (separableClosure K L) K̃).injective p
    have hsub : (τ x - x) ^ p ^ n = 0 := by
      rw [sub_pow_expChar_pow (p := p), hpow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  · intro τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
    exact fun x hx ↦ hτ x (IntermediateField.lift_le _ hx)

/-- If `y ∈ E` is a root of `minpoly F x` in a normal extension `E/F`, then some `σ : E ≃ₐ[F] E`
maps `x` to `y`. -/
private theorem exists_algEquiv_apply_eq_of_aeval_minpoly {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Normal F E] {x y : E} (hy : Polynomial.aeval y (minpoly F x) = 0) :
    ∃ σ : E ≃ₐ[F] E, σ x = y := by
  have hx : IsIntegral F x := (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have hy_int : IsIntegral F y := (Algebra.IsAlgebraic.isAlgebraic (R := F) y).isIntegral
  have hmin : minpoly F x = minpoly F y :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hx) hy (minpoly.monic hx)
  let pb₁ := IntermediateField.adjoin.powerBasis hx
  let pb₂ := IntermediateField.adjoin.powerBasis hy_int
  have hmin_pb : minpoly F pb₁.gen = minpoly F pb₂.gen := by
    have h1 : minpoly F pb₁.gen = minpoly F x := by
      have := minpoly.algebraMap_eq (A := F)
        (algebraMap (IntermediateField.adjoin F {x}) E).injective pb₁.gen
      simpa [pb₁, IntermediateField.adjoin.powerBasis_gen] using this.symm
    have h2 : minpoly F pb₂.gen = minpoly F y := by
      have := minpoly.algebraMap_eq (A := F)
        (algebraMap (IntermediateField.adjoin F {y}) E).injective pb₂.gen
      simpa [pb₂, IntermediateField.adjoin.powerBasis_gen] using this.symm
    rw [h1, h2, hmin]
  let e : IntermediateField.adjoin F {x} ≃ₐ[F] IntermediateField.adjoin F {y} :=
    pb₁.equivOfMinpoly pb₂ hmin_pb
  have he_gen : (e pb₁.gen : E) = y := by
    have h := PowerBasis.equivOfMinpoly_gen pb₁ pb₂ hmin_pb
    exact congrArg Subtype.val h
  let ψ : IntermediateField.adjoin F {x} →ₐ[F] E :=
    (IntermediateField.adjoin F {y}).val.comp e.toAlgHom
  let σ : E ≃ₐ[F] E :=
    AlgEquiv.ofBijective (ψ.liftNormal E) (Normal.toIsAlgebraic.algHom_bijective _)
  refine ⟨σ, ?_⟩
  have hcomm : ψ.liftNormal E (pb₁.gen : E) = ψ pb₁.gen := AlgHom.liftNormal_commutes ψ E pb₁.gen
  have hgen_val : (pb₁.gen : E) = x := by
    simp [pb₁, IntermediateField.adjoin.powerBasis_gen]
  rw [hgen_val] at hcomm
  exact hcomm.trans he_gen

/-- If `y ∈ K̃` is a root of `minpoly K' x`, then some `σ ∈ K'.fixingSubgroup` maps `x` to `y`. -/
private theorem exists_fixing_apply_eq_of_aeval_minpoly (K' : IntermediateField K K̃)
    {x y : K̃} (hy : Polynomial.aeval y (minpoly K' x) = 0) :
    ∃ σ ∈ K'.fixingSubgroup, σ x = y := by
  obtain ⟨σ', hσ'⟩ := exists_algEquiv_apply_eq_of_aeval_minpoly (F := K') (E := K̃) hy
  let σ : K̃ ≃ₐ[K] K̃ := (K'.fixingSubgroupEquiv.symm σ').1
  refine ⟨σ, (K'.fixingSubgroupEquiv.symm σ').2, ?_⟩
  rw [congrFun (K'.coe_fixingSubgroupEquiv_symm_apply σ') x]
  exact hσ'

/-- For a separable element `x ∈ K̃` over `K'`, the set of roots of `minpoly K' x` in `K̃` has
cardinality `[K'(x) : K']`. -/
private theorem card_roots_toFinset_eq_finrank_adjoin [DecidableEq K̃]
    (K' : IntermediateField K K̃) {x : K̃} (hsep : IsSeparable K' x) :
    ((minpoly K' x).map (algebraMap K' K̃)).roots.toFinset.card =
      Module.finrank K' (IntermediateField.adjoin K' {x}) := by
  have hx : IsIntegral K' x := (Algebra.IsAlgebraic.isAlgebraic (R := K') x).isIntegral
  have hmap_sep : ((minpoly K' x).map (algebraMap K' K̃)).Separable :=
    Polynomial.Separable.map hsep
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hmap_sep),
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ (algebraMap K' K̃).injective,
    IntermediateField.adjoin.finrank hx]

/-- For a finite separable intermediate field `E` of `K̃/K` and an arbitrary intermediate field
`K'`, the double coset space `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/E)` is finite and the degrees
`[ι E ⊔ K' : K']` sum to `[E : K]` (Kuhlmann, Lemma 7.46, equation (7.23)). -/
theorem sum_finrank_compositum_of_isSeparable (K' E : IntermediateField K K̃)
    [FiniteDimensional K E] [Algebra.IsSeparable K E] :
    ∃ _ : Finite (DoubleCoset.Quotient
        (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (E.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))),
      ∀ [Fintype (DoubleCoset.Quotient
        (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (E.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)))],
        ∑ q : DoubleCoset.Quotient
            (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (E.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)),
          Module.finrank K'
            (IntermediateField.extendScalars
              (le_sup_right : K' ≤ E.map q.out.toAlgHom ⊔ K')) =
          Module.finrank K E := by
  classical
  obtain ⟨b, hb⟩ := Field.exists_primitive_element K E
  let b₀ : K̃ := b.1
  have hE_eq : IntermediateField.adjoin K ({b₀} : Set K̃) = E := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact b.2
    · intro x hx
      have hx' : (⟨x, hx⟩ : E) ∈ IntermediateField.adjoin K ({b} : Set E) := hb.symm ▸ trivial
      have hmap : IntermediateField.adjoin K ({b₀} : Set K̃) =
          (IntermediateField.adjoin K ({b} : Set E)).map E.val := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
        rfl
      rw [hmap]
      exact ⟨⟨x, hx⟩, hx', rfl⟩
  let f : Polynomial K := minpoly K b₀
  have hb₀_int : IsIntegral K b₀ := (Algebra.IsAlgebraic.isAlgebraic (R := K) b₀).isIntegral
  have hb₀_sep : IsSeparable K b₀ := by
    have hsep : IsSeparable K b := Algebra.IsSeparable.isSeparable K b
    have hmin : minpoly K b₀ = minpoly K b :=
      minpoly.algebraMap_eq (algebraMap E K̃).injective b
    rwa [IsSeparable, hmin]
  let S : Finset K̃ := (f.map (algebraMap K K̃)).roots.toFinset
  have hmemS (r : K̃) : r ∈ S ↔ Polynomial.aeval r f = 0 := by
    rw [Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hb₀_int)),
      Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def]
  have hScard : S.card = Module.finrank K E := by
    have hf_sep : (f.map (algebraMap K K̃)).Separable := Polynomial.Separable.map hb₀_sep
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hf_sep),
      IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ (algebraMap K K̃).injective,
      ← IntermediateField.adjoin.finrank hb₀_int, hE_eq]
  have hex_ι : ∀ r : S, ∃ ι : K̃ ≃ₐ[K] K̃, ι b₀ = r.1 := fun r ↦
    exists_algEquiv_apply_eq_of_aeval_minpoly (F := K) (E := K̃) ((hmemS r.1).mp r.2)
  let Q := DoubleCoset.Quotient
    (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (E.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))
  let π : S → Q := fun r ↦ DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup (hex_ι r).choose
  have hπ_eq (r : S) (ι : K̃ ≃ₐ[K] K̃) (hι : ι b₀ = r.1) :
      π r = DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup ι := by
    change DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup (hex_ι r).choose =
      DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup ι
    rw [doubleCoset_mk_eq_iff_exists_fixing]
    refine ⟨1, Subgroup.one_mem _, fun x hx ↦ ?_⟩
    have hfix : (hex_ι r).choose⁻¹ * ι ∈ E.fixingSubgroup := by
      rw [← hE_eq, IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hle : IntermediateField.adjoin K ({b₀} : Set K̃) ≤
          IntermediateField.fixedField (Subgroup.zpowers ((hex_ι r).choose⁻¹ * ι)) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro g hg
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        clear hg
        have h1 : ((hex_ι r).choose⁻¹ * ι) b₀ = b₀ := by
          simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, hι]
          exact (AlgEquiv.symm_apply_eq _).mpr (hex_ι r).choose_spec.symm
        induction n using Int.induction_on with
        | zero => simp
        | succ k ih =>
          rw [zpow_add_one, AlgEquiv.mul_apply, h1, ih]
        | pred k ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have h1' : ((hex_ι r).choose⁻¹ * ι)⁻¹ b₀ = b₀ := by
            rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]; exact h1.symm
          rw [h1', ih]
      exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hy) _ (Subgroup.mem_zpowers _)
    have h1 := (E.mem_fixingSubgroup_iff _).mp hfix x hx
    simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv] at h1
    simpa using congrArg (hex_ι r).choose h1
  have hπ_surj : Function.Surjective π := by
    intro q
    let ι := q.out
    have hmem : ι b₀ ∈ S := by
      rw [hmemS, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    refine ⟨⟨ι b₀, hmem⟩, ?_⟩
    rw [hπ_eq ⟨ι b₀, hmem⟩ ι rfl]
    exact DoubleCoset.out_eq' q
  have hQfin : Finite Q := Finite.of_surjective π hπ_surj
  refine ⟨hQfin, fun [Fintype Q] ↦ ?_⟩
  rw [← hScard, ← Fintype.card_coe S, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := π) (s := Finset.univ) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let ι := q.out
  have hsep_K' : IsSeparable K' (ι b₀) := by
    have h1 : IsSeparable K (ι b₀) := by
      have : f = minpoly K (ι b₀) :=
        minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hb₀_int)
          (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])
          (minpoly.monic hb₀_int)
      rw [IsSeparable, ← this]
      exact hb₀_sep
    exact h1.tower_top K'
  let Rq : Finset K̃ := ((minpoly K' (ι b₀)).map (algebraMap K' K̃)).roots.toFinset
  have hRq_sub : Rq ⊆ S := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots
      (Polynomial.map_ne_zero (minpoly.ne_zero
        (Algebra.IsAlgebraic.isAlgebraic (R := K') (ι b₀)).isIntegral)),
      Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
    rw [hmemS]
    have hdvd : minpoly K' (ι b₀) ∣ f.map (algebraMap K K') := by
      refine minpoly.dvd K' (ι b₀) ?_
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    obtain ⟨g, hg⟩ := hdvd
    have h0 := congrArg (Polynomial.aeval r) hg
    rw [Polynomial.aeval_map_algebraMap, map_mul, hr, zero_mul] at h0
    exact h0
  have hfiber_card :
      (Finset.univ.filter (fun r : S ↦ π r = q)).card = Rq.card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [← DoubleCoset.out_eq' q] at hr
      have hmk : DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup (hex_ι r).choose =
          DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup ι := hr
      rw [doubleCoset_mk_eq_iff_exists_fixing] at hmk
      obtain ⟨σ, hσ, h⟩ := hmk
      have hr_eq : r.1 = σ⁻¹ (ι b₀) := by
        have hbE : b₀ ∈ E := b.2
        have h1 := h b₀ hbE
        rw [(hex_ι r).choose_spec] at h1
        rw [h1]
        simp
      have hσ_inv : σ⁻¹ ∈ K'.fixingSubgroup := Subgroup.inv_mem _ hσ
      let σ' : K̃ ≃ₐ[K'] K̃ := K'.fixingSubgroupEquiv ⟨σ⁻¹, hσ_inv⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.map_ne_zero (minpoly.ne_zero
          (Algebra.IsAlgebraic.isAlgebraic (R := K') (ι b₀)).isIntegral)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def, hr_eq]
      have : σ⁻¹ (ι b₀) = σ' (ι b₀) := rfl
      rw [this, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    · intro r₁ _ r₂ _ h
      exact Subtype.ext h
    · intro r hr
      have hrS : r ∈ S := hRq_sub hr
      refine ⟨⟨r, hrS⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Multiset.mem_toFinset, Polynomial.mem_roots
        (Polynomial.map_ne_zero (minpoly.ne_zero
          (Algebra.IsAlgebraic.isAlgebraic (R := K') (ι b₀)).isIntegral)),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hr
      obtain ⟨σ, hσ, hσr⟩ := exists_fixing_apply_eq_of_aeval_minpoly K' hr
      have h1 : (σ * ι) b₀ = r := by simpa [AlgEquiv.mul_apply] using hσr
      rw [hπ_eq ⟨r, hrS⟩ (σ * ι) h1,
        show DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup (σ * ι) =
          DoubleCoset.mk K'.fixingSubgroup E.fixingSubgroup ι from
          DoubleCoset.mk_mem_mul ⟨σ, hσ⟩ ι,
        DoubleCoset.out_eq' q]
  rw [hfiber_card, card_roots_toFinset_eq_finrank_adjoin K' hsep_K']
  have hadj_eq : IntermediateField.adjoin K' ({ι b₀} : Set K̃) =
      IntermediateField.extendScalars (le_sup_right : K' ≤ E.map ι.toAlgHom ⊔ K') := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact (le_sup_left : E.map ι.toAlgHom ≤ E.map ι.toAlgHom ⊔ K') ⟨b₀, b.2, rfl⟩
    · intro y hy
      change y ∈ (IntermediateField.adjoin K' ({ι b₀} : Set K̃)).restrictScalars K
      have hle : E.map ι.toAlgHom ⊔ K' ≤
          (IntermediateField.adjoin K' ({ι b₀} : Set K̃)).restrictScalars K := by
        refine sup_le ?_ ?_
        · rw [← hE_eq, IntermediateField.adjoin_map, Set.image_singleton,
            IntermediateField.adjoin_le_iff]
          rintro _ rfl
          exact IntermediateField.mem_adjoin_simple_self K' (ι b₀)
        · intro c hc
          exact (IntermediateField.adjoin K' ({ι b₀} : Set K̃)).algebraMap_mem ⟨c, hc⟩
      exact hle hy
  rw [hadj_eq]

/-- For a finite intermediate field `L` of `K̃/K` and an arbitrary intermediate field `K'`, the
double coset space `Gal(K̃/K') \ Gal(K̃/K) / Gal(K̃/L)` is finite (Kuhlmann, Lemma 7.46). -/
instance instFiniteDoubleCosetFixingSubgroup (K' L : IntermediateField K K̃)
    [FiniteDimensional K L] :
    Finite (DoubleCoset.Quotient
      (K'.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃)) (L.fixingSubgroup : Set (K̃ ≃ₐ[K] K̃))) := by
  let Ks := IntermediateField.lift (separableClosure K L)
  have hKs_le : Ks ≤ L := IntermediateField.lift_le _
  have : FiniteDimensional K Ks :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hKs_le).toLinearMap
      (IntermediateField.inclusion hKs_le).injective
  have : Algebra.IsSeparable K Ks := by
    have e : separableClosure K L ≃ₐ[K] Ks :=
      { toFun := fun x ↦ ⟨x.1.1, (IntermediateField.mem_lift x.1).mpr x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hKs_le y.2⟩,
          (IntermediateField.mem_lift ⟨y.1, hKs_le y.2⟩).mp y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    exact AlgEquiv.Algebra.isSeparable e
  rw [← fixingSubgroup_lift_separableClosure L]
  exact (sum_finrank_compositum_of_isSeparable K' Ks).1

end Lemma746

end ValuativeRel
