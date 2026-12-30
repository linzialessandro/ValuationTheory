/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary13_49Convex
public import ValuationTheory.Tame.Corollary13_41

/-!
# Function-field extension and cofinality helpers for Corollary 13.49

Basis-span construction, extension of finite-rank function field reductions along a subfield
enlargement `K₀ ≤ K₀'`, and cofinality of `vK₀'` in `vF₀'` when adjoining an element outside a
convex subgroup, used in `ValuationTheory.Tame.Corollary13_49`.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

/-- Given a finite basis `b₀` of `F₀ / K₀(t)` and a subfield `M ≤ F` containing `K₀(t)`, the
`M`-linear span of `b₀` in `F` is a subfield `A ≤ F` containing both `M` and `F₀`.
(Kuhlmann, Corollary 13.49) -/
lemma subfield_span_of_basis
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    {K₀ : Subfield K} {F₀ : Subfield F} (hKF : K₀.map (algebraMap K F) ≤ F₀)
    {ι : Type*} {t : ι → F} (htF : Set.range t ⊆ F₀)
    {d : ℕ} (M : Subfield F)
    (b₀ : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
          let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
          Module.Basis (Fin d) (IntermediateField.adjoin K₀ (Set.range t₀)) F₀)
    (hK₀T₀M : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
             let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
             ∀ z ∈ IntermediateField.adjoin K₀ (Set.range t₀), (z : F) ∈ M) :
    ∃ A : Subfield F, M ≤ A ∧ F₀ ≤ A ∧
      ∀ x ∈ A, ∃ c : Fin d → M, ∑ i, (c i : F) * (b₀ i).1 = x := by
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let ψ : (Fin d → M) →ₗ[M] F :=
    { toFun := fun c ↦ ∑ i, (c i : F) * (b₀ i).1
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        change ∑ i, ((r • c) i : F) * (b₀ i).1 = (r : F) * ∑ i, (c i : F) * (b₀ i).1
        simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum] }
  have hsum_val : ∀ x : F₀, ∑ i, ((b₀.repr x) i : F₀).1 * (b₀ i).1 = x.1 := fun x ↦ by
    have h := congrArg F₀.subtype (b₀.sum_repr x)
    rw [map_sum] at h
    simpa [Algebra.smul_def] using h
  have hF₀_span : ∀ x : F₀, x.1 ∈ Set.range ψ := fun x ↦
    ⟨fun i ↦ ⟨(b₀.repr x i : F₀).1, hK₀T₀M _ (b₀.repr x i).2⟩, hsum_val x⟩
  let A_alg : Subalgebra M F :=
    { carrier := Set.range ψ, one_mem' := hF₀_span 1, zero_mem' := ⟨0, map_zero ψ⟩
      add_mem' := by rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩; exact ⟨cx + cy, map_add ψ cx cy⟩
      mul_mem' := by
        rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun k ↦ ∑ i, ∑ j, cx i * cy j *
          ⟨(b₀.repr (b₀ i * b₀ j) k : F₀).1, hK₀T₀M _ (b₀.repr (b₀ i * b₀ j) k).2⟩, ?_⟩
        calc ∑ k, ((∑ i, ∑ j, cx i * cy j *
              (⟨(b₀.repr (b₀ i * b₀ j) k : F₀).1, _⟩ : M) : M) : F) * (b₀ k).1
            _ = ∑ k, ∑ i, ∑ j, (cx i : F) * (cy j : F) *
                  (b₀.repr (b₀ i * b₀ j) k : F₀).1 * (b₀ k).1 :=
                Finset.sum_congr rfl fun _ _ ↦ by push_cast; simp only [Finset.sum_mul]
            _ = ∑ i, ∑ j, (cx i : F) * (cy j : F) *
                  ∑ k, (b₀.repr (b₀ i * b₀ j) k : F₀).1 * (b₀ k).1 := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                simp only [Finset.mul_sum, mul_assoc]
            _ = (∑ i, (cx i : F) * (b₀ i).1) * (∑ j, (cy j : F) * (b₀ j).1) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hsum_val (b₀ i * b₀ j), MulMemClass.coe_mul]; ring
      algebraMap_mem' := fun a ↦ by
        obtain ⟨c, hc⟩ := hF₀_span 1
        exact ⟨a • c, by rw [map_smul, hc, Algebra.smul_def, OneMemClass.coe_one, mul_one]⟩ }
  have : FiniteDimensional M A_alg := Module.Finite.of_surjective
    (ψ.codRestrict A_alg.toSubmodule fun c ↦ ⟨c, rfl⟩) fun ⟨_, c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩
  let A : Subfield F :=
    { carrier := A_alg.carrier, zero_mem' := zero_mem A_alg, one_mem' := one_mem A_alg
      add_mem' := fun hx hy ↦ A_alg.add_mem hx hy, neg_mem' := fun hx ↦ A_alg.neg_mem hx
      mul_mem' := fun hx hy ↦ A_alg.mul_mem hx hy
      inv_mem' := fun {x} hx ↦ by
        rcases eq_or_ne x 0 with rfl | hx0; · rw [inv_zero]; exact zero_mem A_alg
        have hinj : Function.Injective (LinearMap.mulLeft M (⟨x, hx⟩ : A_alg)) := fun _ _ h ↦
          Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
        obtain ⟨y, hy⟩ := LinearMap.injective_iff_surjective.mp hinj 1
        exact (mul_left_cancel₀ hx0
          ((congrArg Subtype.val hy).trans (mul_inv_cancel₀ hx0).symm)) ▸ y.2 }
  exact ⟨A, fun x hx ↦ A_alg.algebraMap_mem ⟨x, hx⟩, fun x hx ↦ hF₀_span ⟨x, hx⟩, fun _ hx ↦ hx⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Extending a subfield `K₀ ≤ K₀'` and setting `F₀' = K₀' · F₀` preserves the transcendence
basis `t`, the compositum property `K · F₀' = F`, the degree `[F₀' : K₀'(t)] = [F : K(t)]`, and
separability of `F / K(t)`. (Kuhlmann, Corollary 13.49) -/
lemma extend_functionField_of_le
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F)
    {K₀ K₀' : Subfield K} {F₀ : Subfield F}
    (hK₀K₀' : K₀ ≤ K₀') (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀)
    (htop : IntermediateField.adjoin K (F₀ : Set F) = ⊤)
    (hfd₀ : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
            let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
            FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀)
    (hrank : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
             let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
             Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
               Module.finrank (IntermediateField.adjoin K (Set.range t)) F)
    (hsep : letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
            let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
            Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
              Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀) :
    let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
    have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
      rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
    have htF' : Set.range t ⊆ F₀' := htF.trans fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
    letI : Algebra K₀' F₀' := subfieldAlgebra K₀' F₀' hKF'
    let t₀' : ι → F₀' := fun i ↦ ⟨t i, htF' ⟨i, rfl⟩⟩
    IsTranscendenceBasis K₀' t₀' ∧ IntermediateField.adjoin K (F₀' : Set F) = ⊤ ∧
    FiniteDimensional (IntermediateField.adjoin K₀' (Set.range t₀')) F₀' ∧
    Module.finrank (IntermediateField.adjoin K₀' (Set.range t₀')) F₀' =
      Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
    (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
      Algebra.IsSeparable (IntermediateField.adjoin K₀' (Set.range t₀')) F₀') := by
  classical
  let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
  have hF₀F₀' : F₀ ≤ F₀' := fun _ hx ↦ Subfield.subset_closure (Or.inr hx)
  have hKF' : K₀'.map (algebraMap K F) ≤ F₀' := by
    rintro _ ⟨a, ha, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩)
  have htF' : Set.range t ⊆ F₀' := htF.trans hF₀F₀'
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let : Algebra K₀' F₀' := subfieldAlgebra K₀' F₀' hKF'
  let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
  let t₀' : ι → F₀' := fun i ↦ ⟨t i, htF' ⟨i, rfl⟩⟩
  let KT := IntermediateField.adjoin K (Set.range t)
  let K₀T₀ := IntermediateField.adjoin K₀ (Set.range t₀)
  let K₀'T₀' := IntermediateField.adjoin K₀' (Set.range t₀')
  have := hfd; have := hfd₀
  have : Module.Free K₀T₀ F₀ := Module.Free.of_divisionRing K₀T₀ F₀
  let d : ℕ := Module.finrank KT F
  let b₀ : Module.Basis (Fin d) K₀T₀ F₀ := (Module.finBasis K₀T₀ F₀).reindex (finCongr hrank)
  let b' : Fin d → F₀' := fun i ↦ ⟨(b₀ i).1, hF₀F₀' (b₀ i).2⟩
  have hK₀T₀_le : ∀ z ∈ K₀T₀, (⟨z.1, hF₀F₀' z.2⟩ : F₀') ∈ K₀'T₀' := by
    let M : IntermediateField K₀ F₀ :=
      { carrier := { z : F₀ | (⟨z.1, hF₀F₀' z.2⟩ : F₀') ∈ K₀'T₀' }
        mul_mem' := fun hx hy ↦ K₀'T₀'.mul_mem hx hy
        add_mem' := fun hx hy ↦ K₀'T₀'.add_mem hx hy
        algebraMap_mem' := fun c ↦ IntermediateField.algebraMap_mem K₀'T₀' ⟨c.1, hK₀K₀' c.2⟩
        inv_mem' := fun _ hx ↦ K₀'T₀'.inv_mem hx }
    exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K₀' (Set.range t₀') ⟨i, rfl⟩ : K₀T₀ ≤ M) hz
  have hK₀'T₀'_le : ∀ z ∈ K₀'T₀', (z : F) ∈ KT := by
    let M : IntermediateField K₀' F₀' :=
      { carrier := { z : F₀' | (z : F) ∈ KT }
        mul_mem' := fun hx hy ↦ KT.mul_mem hx hy, add_mem' := fun hx hy ↦ KT.add_mem hx hy
        algebraMap_mem' := fun c ↦ KT.algebraMap_mem c.1, inv_mem' := fun _ hx ↦ KT.inv_mem hx }
    exact fun _ hz ↦ (IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ IntermediateField.subset_adjoin K (Set.range t) ⟨i, rfl⟩ : K₀'T₀' ≤ M) hz
  let M' : Subfield F :=
    { carrier := { x : F | ∃ hx : x ∈ F₀', (⟨x, hx⟩ : F₀') ∈ K₀'T₀' }
      zero_mem' := ⟨zero_mem F₀', zero_mem K₀'T₀'⟩, one_mem' := ⟨one_mem F₀', one_mem K₀'T₀'⟩
      add_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨add_mem hx hy, add_mem hx' hy'⟩
      neg_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨neg_mem hx, neg_mem hx'⟩
      mul_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨mul_mem hx hy, mul_mem hx' hy'⟩
      inv_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨inv_mem hx, inv_mem hx'⟩ }
  obtain ⟨A', hM'A', hF₀A', hA'span⟩ := subfield_span_of_basis hKF htF M' b₀
    fun z hz ↦ ⟨hF₀F₀' z.2, hK₀T₀_le z hz⟩
  have hF₀'A' : F₀' ≤ A' := Subfield.closure_le.mpr <| Set.union_subset
    (by rintro _ ⟨a, ha, rfl⟩; exact hM'A' ⟨hKF' ⟨a, ha, rfl⟩,
      IntermediateField.algebraMap_mem K₀'T₀' ⟨a, ha⟩⟩) hF₀A'
  let φ' : (Fin d → K₀'T₀') →ₗ[K₀'T₀'] F₀' :=
    { toFun := fun c ↦ ∑ i, c i • b' i
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ'_surj : Function.Surjective φ' := fun z ↦ by
    obtain ⟨c, hc⟩ := hA'span z.1 (hF₀'A' z.2)
    refine ⟨fun i ↦ ⟨⟨(c i : F), (c i).2.1⟩, (c i).2.2⟩, Subtype.ext ?_⟩
    change F₀'.subtype (∑ i, _ • b' i) = z.1; rw [map_sum]; exact hc
  obtain ⟨AKT, hKTAKT, hF₀AKT, hAKTspan⟩ := subfield_span_of_basis hKF htF KT.toSubfield b₀
    fun z hz ↦ hK₀'T₀'_le _ (hK₀T₀_le z hz)
  have hAKT_top : ∀ x : F, x ∈ AKT := fun x ↦ by
    let M : IntermediateField K F :=
      { carrier := AKT.carrier, mul_mem' := fun hx hy ↦ AKT.mul_mem hx hy
        add_mem' := fun hx hy ↦ AKT.add_mem hx hy
        algebraMap_mem' := fun a ↦ hKTAKT (KT.algebraMap_mem a)
        inv_mem' := fun _ hx ↦ AKT.inv_mem hx }
    exact (htop ▸ IntermediateField.adjoin_le_iff.mpr hF₀AKT :
      (⊤ : IntermediateField K F) ≤ M) trivial
  let ψKT : (Fin d → KT) →ₗ[KT] F :=
    { toFun := fun c ↦ ∑ i, (c i : F) * (b₀ i).1
      map_add' := fun _ _ ↦ by
        simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        change ∑ i, ((r • c) i : F) * (b₀ i).1 = (r : F) * ∑ i, (c i : F) * (b₀ i).1
        simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum] }
  have hψKT_inj : Function.Injective ψKT := by
    let eF : F ≃ₗ[KT] (Fin d → KT) := (Module.finBasis KT F).equivFun
    have hsurj : Function.Surjective (eF.toLinearMap.comp ψKT) :=
      eF.surjective.comp (show Function.Surjective ψKT from fun x ↦ hAKTspan x (hAKT_top x))
    have hinj := LinearMap.injective_iff_surjective.mpr hsurj
    exact fun c₁ c₂ h ↦ hinj (by simp [h])
  have hφ'_inj : Function.Injective φ' := fun c₁ c₂ h ↦ by
    have h' : ψKT (fun i ↦ ⟨(c₁ i : F₀').1, hK₀'T₀'_le _ (c₁ i).2⟩) =
        ψKT (fun i ↦ ⟨(c₂ i : F₀').1, hK₀'T₀'_le _ (c₂ i).2⟩) := by
      have hsub := congrArg F₀'.subtype h
      change F₀'.subtype (∑ i, c₁ i • b' i) = F₀'.subtype (∑ i, c₂ i • b' i) at hsub
      rw [map_sum, map_sum] at hsub; exact hsub
    have hval : ∀ i, (c₁ i : F₀').1 = (c₂ i : F₀').1 := fun i ↦
      congrArg (Subtype.val : KT → F) (congrFun (hψKT_inj h') i)
    exact funext fun i ↦ Subtype.ext (Subtype.ext (hval i))
  let e' : (Fin d → K₀'T₀') ≃ₗ[K₀'T₀'] F₀' := LinearEquiv.ofBijective φ' ⟨hφ'_inj, hφ'_surj⟩
  have hfd₀' : FiniteDimensional K₀'T₀' F₀' := e'.finiteDimensional
  have htb₀' : IsTranscendenceBasis K₀' t₀' := by
    have hind : AlgebraicIndependent K₀' t₀' :=
      hT.1.of_ringHom_of_comp_eq K₀'.subtype F₀'.subtype Subtype.val_injective
        (RingHom.ext fun _ ↦ rfl)
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin K₀' (Set.range t₀')) K₀'T₀' F₀'
  have hsep' : Algebra.IsSeparable KT F → Algebra.IsSeparable K₀'T₀' F₀' := fun hsepKT ↦ by
    have hsep₀ := hsep hsepKT
    let emb : K₀T₀ →+* K₀'T₀' :=
      { toFun := fun z ↦ ⟨⟨z.1.1, hF₀F₀' z.1.2⟩, hK₀T₀_le z.1 z.2⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hb'_sep : ∀ i : Fin d, IsSeparable K₀'T₀' (b' i) := fun i ↦
      isSeparable_of_separable_aeval ((Polynomial.separable_map emb).mpr
        (hsep₀.isSeparable K₀T₀ (b₀ i))) (Subtype.ext <| by
          change F₀'.subtype (Polynomial.aeval (b' i) ((minpoly K₀T₀ (b₀ i)).map emb)) = 0
          rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
          have hcomp : (F₀'.subtype.comp (algebraMap K₀'T₀' F₀')).comp emb =
              F₀.subtype.comp (algebraMap K₀T₀ F₀) := RingHom.ext fun _ ↦ rfl
          rw [hcomp]
          rw [show F₀'.subtype (b' i) = F₀.subtype (b₀ i) from rfl, ← Polynomial.hom_eval₂,
            ← Polynomial.aeval_def, minpoly.aeval, map_zero])
    refine (separableClosure.eq_top_iff K₀'T₀' F₀').mp (eq_top_iff.mpr fun z _ ↦ ?_)
    obtain ⟨c, rfl⟩ := hφ'_surj z
    change ∑ i, c i • b' i ∈ separableClosure K₀'T₀' F₀'
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ (c i))
        (mem_separableClosure_iff.mpr (hb'_sep i))
  exact ⟨htb₀',
    eq_top_iff.mpr (htop ▸ IntermediateField.adjoin_le_iff.mpr
      (fun x hx ↦ subset_adjoin K (F₀' : Set F) (hF₀F₀' hx))),
    hfd₀', by rw [← e'.finrank_eq, Module.finrank_fin_fun], hsep'⟩

/-- If `vF₀ ⊆ H` for a convex subgroup `H` of `vF`, `c₁ ∈ K₀'` has valuation `> 1` outside `H`,
and `K₀'` is algebraic over `K₀(c₁)`, then `vK₀'` is cofinal in `v(K₀' · F₀)`.
(Kuhlmann, Corollary 13.49) -/
lemma cofinal_of_out_convexHull
    {K F : Type u} [Field K] [Field F] [Algebra K F] [ValuativeRel F]
    {K₀ K₀' : Subfield K} {F₀ : Subfield F} {c₁ : K}
    (hc₁0 : c₁ ≠ 0) (hc₁K₀' : c₁ ∈ K₀') (hKF : K₀.map (algebraMap K F) ≤ F₀)
    (hK₀'_alg : ∀ a ∈ K₀', IsAlgebraic (Subfield.closure ((K₀ : Set K) ∪ {c₁})) a)
    {H : Subgroup (ValueGroupWithZero F)ˣ} (hHconv : IsConvexSubgroup H)
    (hF₀H : ∀ (x : F₀) (hx : x ≠ 0), Units.mk0 (valuation F x.1)
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hx (Subtype.ext h0)) ∈ H)
    (hu₁1 : 1 < Units.mk0 (valuation F (algebraMap K F c₁))
      ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0)))
    (hu₁H : Units.mk0 (valuation F (algebraMap K F c₁))
      ((valuation F).ne_zero_iff.mpr (by simpa using hc₁0)) ∉ H) :
    let F₀' : Subfield F := Subfield.closure ((algebraMap K F '' (K₀' : Set K)) ∪ (F₀ : Set F))
    ∀ x : F₀', x ≠ 0 →
      ∃ a : K₀', a ≠ 0 ∧ valuation F (x : F) ≤ valuation F (algebraMap K F (a : K)) := by
  intro F₀'; let c₁F : F := algebraMap K F c₁
  have hc₁F0 : c₁F ≠ 0 := by simpa [c₁F] using hc₁0
  let u₁ := Units.mk0 (valuation F c₁F) ((valuation F).ne_zero_iff.mpr hc₁F0)
  have hH_lt : ∀ h ∈ H, h < u₁ := fun h hh ↦ by
    by_contra hle; push Not at hle; exact hu₁H (hHconv h hh u₁ hu₁1.le hle)
  have hpoly : ∀ p : F₀[X], p ≠ 0 → ∃ (v : (ValueGroupWithZero F)ˣ) (i : ℕ), v ∈ H ∧
      valuation F (Polynomial.aeval c₁F p) =
        (v : ValueGroupWithZero F) * (u₁ ^ i : ValueGroupWithZero F) := by
    intro p hp0; let term : ℕ → F := fun i ↦ (p.coeff i : F) * c₁F ^ i
    have hdist : ∀ i ∈ p.support, ∀ j ∈ p.support, i ≠ j →
        valuation F (term i) ≠ valuation F (term j) := fun i hi j hj hij hval ↦ by
      have haux : ∀ {r s : ℕ}, r ∈ p.support → s ∈ p.support → s < r →
          valuation F (term r) ≠ valuation F (term s) := fun {r s} hr hs hsr heq ↦ by
        have hcr := Polynomial.mem_support_iff.mp hr; have hcs := Polynomial.mem_support_iff.mp hs
        let vr := Units.mk0 (valuation F (p.coeff r : F))
          ((valuation F).ne_zero_iff.mpr fun h0 ↦ hcr (Subtype.ext h0))
        let vs := Units.mk0 (valuation F (p.coeff s : F))
          ((valuation F).ne_zero_iff.mpr fun h0 ↦ hcs (Subtype.ext h0))
        have hu_eq : vr * u₁ ^ r = vs * u₁ ^ s := by
          apply Units.ext; simpa [vr, vs, u₁, term] using heq
        have hpow : u₁ ^ (r - s) = vs * vr⁻¹ := by
          apply mul_right_cancel (b := u₁ ^ s); rw [← pow_add, Nat.sub_add_cancel hsr.le]
          apply mul_left_cancel (a := vr)
          rw [hu_eq, ← mul_assoc, mul_left_comm vr vs vr⁻¹, mul_inv_cancel, mul_one]
        exact hu₁H (mem_of_pow_mem_of_isConvex hHconv (Nat.sub_ne_zero_of_lt hsr)
          (hpow ▸ H.mul_mem (hF₀H _ hcs) (H.inv_mem (hF₀H _ hcr))))
      rcases lt_or_gt_of_ne hij with h | h
      · exact haux hj hi h hval.symm
      · exact haux hi hj h hval
    obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image p.support
      (fun i ↦ valuation F (term i)) (Polynomial.support_nonempty.mpr hp0)
    have hval_eq : valuation F (Polynomial.aeval c₁F p) = valuation F (term i₀) := by
      have hsum : Polynomial.aeval c₁F p = ∑ i ∈ p.support, term i := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]; rfl
      rw [hsum]; exact Valuation.map_sum_eq_of_lt (valuation F) hi₀ fun j hj ↦ by
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
        exact lt_of_le_of_ne (hi₀_max j hj.1) (hdist j hj.1 i₀ hi₀ hj.2)
    have hci₀ := Polynomial.mem_support_iff.mp hi₀
    let v₀ := Units.mk0 (valuation F (p.coeff i₀ : F))
      ((valuation F).ne_zero_iff.mpr fun h0 ↦ hci₀ (Subtype.ext h0))
    exact ⟨v₀, i₀, hF₀H _ hci₀, by rw [hval_eq]; simp [v₀, u₁, term]⟩
  have hpoly_ne : ∀ p : F₀[X], p ≠ 0 → Polynomial.aeval c₁F p ≠ 0 := fun p hp0 h0 ↦ by
    obtain ⟨v, i, -, hv⟩ := hpoly p hp0; rw [h0, map_zero] at hv
    exact (mul_ne_zero v.ne_zero (pow_ne_zero i u₁.ne_zero)) hv.symm
  let E : Subfield F := Subfield.closure ((F₀ : Set F) ∪ {c₁F})
  have hpow_ge1 : ∀ (u : (ValueGroupWithZero F)ˣ) (k : ℕ), 1 ≤ u → 1 ≤ u ^ k := fun u k hu ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ]; exact one_le_mul ih hu
  have hE_bound : ∀ y ∈ E, y ≠ 0 → ∃ m : ℕ, valuation F y ≤ valuation F (c₁F ^ m) := by
    let Q : Subfield F :=
      { carrier := { y : F | ∃ p q : F₀[X], q ≠ 0 ∧
          y = Polynomial.aeval c₁F p / Polynomial.aeval c₁F q }
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩, one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by
            simp only [map_add, map_mul]
            rw [div_add_div _ _ (hpoly_ne q₁ hq₁) (hpoly_ne q₂ hq₂)]⟩
        neg_mem' := by rintro _ ⟨p, q, hq, rfl⟩; exact ⟨-p, q, hq, by simp [neg_div]⟩
        mul_mem' := by
          rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
          exact ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, by simp [div_mul_div_comm]⟩
        inv_mem' := by
          rintro _ ⟨p, q, hq, rfl⟩; by_cases hp : p = 0
          · exact ⟨0, 1, one_ne_zero, by simp [hp]⟩
          · exact ⟨q, p, hp, by simp [inv_div]⟩ }
    have hEQ : E ≤ Q := Subfield.closure_le.mpr <| Set.union_subset
      (fun x hx ↦ ⟨Polynomial.C ⟨x, hx⟩, 1, one_ne_zero, by simp; rfl⟩)
      (by rintro _ rfl; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩)
    intro y hy hy0; obtain ⟨p, q, hq, rfl⟩ := hEQ hy
    obtain ⟨vp, ip, hvp, hval_p⟩ := hpoly p (fun h0 ↦ hy0 (by simp [h0]))
    obtain ⟨vq, iq, hvq, hval_q⟩ := hpoly q hq
    refine ⟨ip + 1, ?_⟩
    have h1 : (vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹ ≤ u₁ ^ (ip + 1) :=
      calc (vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹
          _ ≤ (vp * vq⁻¹) * u₁ ^ ip * 1 := (mul_le_mul_iff_left _).mpr
              (by simpa using inv_le_inv_of_le (hpow_ge1 u₁ iq hu₁1.le))
          _ = (vp * vq⁻¹) * u₁ ^ ip := mul_one _
          _ ≤ u₁ * u₁ ^ ip := (mul_le_mul_iff_right _).mpr
              (hH_lt _ (H.mul_mem hvp (H.inv_mem hvq))).le
          _ = u₁ ^ (ip + 1) := (pow_succ' u₁ ip).symm
    change valuation F (Polynomial.aeval c₁F p / Polynomial.aeval c₁F q) ≤
      valuation F (c₁F ^ (ip + 1))
    rw [map_div₀, hval_p, hval_q, map_pow]
    have hlhs : ((vp : ValueGroupWithZero F) * (u₁ ^ ip : ValueGroupWithZero F)) /
        ((vq : ValueGroupWithZero F) * (u₁ ^ iq : ValueGroupWithZero F)) =
        (((vp * vq⁻¹) * u₁ ^ ip * (u₁ ^ iq)⁻¹ : (ValueGroupWithZero F)ˣ) :
          ValueGroupWithZero F) := by
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    rw [hlhs]; exact h1
  let K₁' : Subfield K := Subfield.closure ((K₀ : Set K) ∪ {c₁})
  have hK₁'E : K₁'.map (algebraMap K F) ≤ E := by
    rintro _ ⟨a, ha, rfl⟩
    exact (Subfield.closure_le.mpr <| Set.union_subset
      (fun b hb ↦ Subfield.subset_closure (Or.inl (hKF ⟨b, hb, rfl⟩)))
      (by rintro _ rfl; exact Subfield.subset_closure (Or.inr rfl)) :
      K₁' ≤ E.comap (algebraMap K F)) ha
  have hF₀'_alg : F₀' ≤ subfieldRelAlgClosure E := Subfield.closure_le.mpr <| Set.union_subset
    (by
      rintro _ ⟨a, ha, rfl⟩; obtain ⟨p, hp0, hpa⟩ := hK₀'_alg a ha
      let f : K₁' →+* E :=
        { toFun := fun z ↦ ⟨algebraMap K F z.1, hK₁'E ⟨z.1, z.2, rfl⟩⟩
          map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
          map_zero' := Subtype.ext (map_zero _)
          map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
      refine ⟨p.map f, (Polynomial.map_ne_zero_iff f.injective).mpr hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap E F).comp f = (algebraMap K F).comp (algebraMap K₁' K) :=
        RingHom.ext fun _ ↦ rfl
      rw [hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpa, map_zero])
    (fun x hx ↦ isAlgebraic_algebraMap (⟨x, Subfield.subset_closure (Or.inl hx)⟩ : E))
  intro x hx0; have hxF0 : (x : F) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
  obtain ⟨n, hn, y, hy0, hval_y⟩ := exists_pow_val_eq_of_isAlgebraic E hxF0 (hF₀'_alg x.2)
  obtain ⟨m, hm⟩ := hE_bound y.1 y.2 (fun h0 ↦ hy0 (Subtype.ext h0))
  refine ⟨⟨c₁ ^ m, K₀'.pow_mem hc₁K₀' m⟩,
    fun h0 ↦ pow_ne_zero m hc₁0 (congrArg Subtype.val h0), ?_⟩
  let ux := Units.mk0 (valuation F x.1) ((valuation F).ne_zero_iff.mpr hxF0)
  have huxn : ux ^ n ≤ (u₁ ^ m) ^ n := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h1 : ux ^ (t + 1) ≤ u₁ ^ m := by
      change (ux ^ (t + 1) : ValueGroupWithZero F) ≤ (u₁ ^ m : ValueGroupWithZero F)
      simpa [ux, u₁, map_pow] using hval_y.trans_le hm
    have ht : 1 ≤ (u₁ ^ m) ^ t := hpow_ge1 (u₁ ^ m) t (hpow_ge1 u₁ m hu₁1.le)
    exact h1.trans (by rw [pow_succ']; exact le_mul_of_one_le_right' ht)
  have hle : ux ≤ u₁ ^ m := by
    by_contra hlt; push Not at hlt; obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hgt : ∀ s : ℕ, (u₁ ^ m) ^ (s + 1) < ux ^ (s + 1) := fun s ↦ by
      induction s with
      | zero => simpa using hlt
      | succ s ih =>
        rw [pow_succ (u₁ ^ m) (s + 1), pow_succ ux (s + 1)]
        exact ((mul_lt_mul_iff_right _).mpr ih).trans ((mul_lt_mul_iff_left _).mpr hlt)
    exact not_le_of_gt (hgt t) huxn
  simpa [ux, u₁, c₁F, map_pow] using
    (show (ux : ValueGroupWithZero F) ≤ (u₁ ^ m : ValueGroupWithZero F) from hle)

end ValuativeRel

end
