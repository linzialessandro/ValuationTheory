/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma13_40
public import ValuationTheory.Tame.Corollary13_41Helpers
public import ValuationTheory.Tame.FiniteRankConvex
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Finite-rank reduction for valued function fields over tame fields (Kuhlmann, Corollary 13.41)

This file formalizes **Kuhlmann, §13.9, Corollary 13.41**: for every valued function field
`F` with given transcendence basis `T` over a tame field `(K, v)`, there exists a tame
subfield `K₀` of `K` of finite rank with `𝓀[K₀] = 𝓀[K]` and `vK₀` pure in `vK`, and a
function field `F₀` with transcendence basis `T` over `K₀` such that `F = K · F₀` (13.9)
and `[F₀ : K₀(T)] = [F : K(T)]` (13.10).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9, Corollary 13.41.
-/

@[expose] public section

noncomputable section

open scoped ValuativeRel Polynomial
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Reusable finite-rank reduction for valued function fields (core of **Kuhlmann, §13.9,
Corollary 13.41**): without assuming tameness, constructs a relatively algebraically closed
subfield `K₀ ≤ K` of finite rank containing `S_extra` with `𝓀[K] / 𝓀[K₀]` algebraic, and a
function field `F₀ ≤ F` with transcendence basis `t` over `K₀` satisfying `F = K · F₀` (13.9),
`[F₀ : K₀(T)] = [F : K(T)]` (13.10), and preserving separability of `F / K(T)`. -/
theorem exists_finiteRank_subfield_functionField
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F)
    (S_extra : Finset K) :
    ∃ (K₀ : Subfield K) (F₀ : Subfield F)
      (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀),
      (S_extra : Set K) ⊆ K₀ ∧
      (∀ x : K, IsAlgebraic K₀ x → x ∈ Set.range (algebraMap K₀ K)) ∧
      (letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
       letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
       Algebra.IsAlgebraic 𝓀[K₀] 𝓀[K] ∧
       { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite) ∧
      (letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
       let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
       IsTranscendenceBasis K₀ t₀ ∧
       IntermediateField.adjoin K (F₀ : Set F) = ⊤ ∧
       FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ ∧
       Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
         Module.finrank (IntermediateField.adjoin K (Set.range t)) F ∧
       (Algebra.IsSeparable (IntermediateField.adjoin K (Set.range t)) F →
         Algebra.IsSeparable (IntermediateField.adjoin K₀ (Set.range t₀)) F₀)) := by
  classical
  have := hfd; let KT : IntermediateField K F := IntermediateField.adjoin K (Set.range t)
  let d : ℕ := Module.finrank KT F; let b : Module.Basis (Fin d) KT F := Module.finBasis KT F
  choose S_mul hS_mul using fun i j k : Fin d ↦
    exists_finset_mem_closure_adjoin t (b.repr (b i * b j) k).2
  choose S_one hS_one using fun k : Fin d ↦ exists_finset_mem_closure_adjoin t (b.repr 1 k).2
  choose S_min hS_min using fun (i : Fin d) (m : ℕ) ↦
    exists_finset_mem_closure_adjoin t ((minpoly KT (b i)).coeff m).2
  let S₁ : Finset K :=
    S_extra ∪ Finset.univ.biUnion (fun i : Fin d ↦ Finset.univ.biUnion fun j : Fin d ↦
        Finset.univ.biUnion fun k : Fin d ↦ S_mul i j k) ∪
    Finset.univ.biUnion (fun k : Fin d ↦ S_one k) ∪ Finset.univ.biUnion (fun i : Fin d ↦
      (Finset.range ((minpoly KT (b i)).natDegree + 1)).biUnion fun m ↦ S_min i m)
  obtain ⟨K₀, hS₁K₀, hrel, hresAlg, hfinK₀⟩ := exists_finiteRank_relAlgClosed S₁
  have hS_extra : (S_extra : Set K) ⊆ K₀ := fun _ ha ↦ hS₁K₀ (Finset.mem_coe.mpr
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ha))))
  let K₀T : Subfield F := Subfield.closure ((algebraMap K F '' (K₀ : Set K)) ∪ Set.range t)
  have hcl : ∀ {S : Finset K}, (S : Set K) ⊆ K₀ →
      Subfield.closure ((algebraMap K F '' (S : Set K)) ∪ Set.range t) ≤ K₀T := fun hSK₀ ↦
    Subfield.closure_le.mpr
      ((Set.union_subset_union_left _ (Set.image_mono hSK₀)).trans Subfield.subset_closure)
  have hK₀T_le : K₀T ≤ KT.toSubfield := Subfield.closure_le.mpr <| Set.union_subset
    (by rintro _ ⟨a, _, rfl⟩; exact KT.algebraMap_mem a)
    (fun _ hx ↦ IntermediateField.subset_adjoin K (Set.range t) hx)
  have hmul_mem : ∀ i j k : Fin d, (b.repr (b i * b j) k : F) ∈ K₀T := fun i j k ↦
    hcl (fun _ ha ↦ hS₁K₀ (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ha⟩⟩⟩)))))) (hS_mul i j k)
  have hone_mem : ∀ k : Fin d, (b.repr 1 k : F) ∈ K₀T := fun k ↦
    hcl (fun _ ha ↦ hS₁K₀ (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ha⟩))))) (hS_one k)
  have hmin_mem : ∀ (i : Fin d) (m : ℕ), ((minpoly KT (b i)).coeff m : F) ∈ K₀T := fun i m ↦ by
    by_cases hm : m < (minpoly KT (b i)).natDegree + 1
    · exact hcl (fun _ ha ↦ hS₁K₀ (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, ha⟩⟩)))) (hS_min i m)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hm))]
      exact zero_mem K₀T
  let A : Subalgebra K₀T F :=
    { carrier := { x : F | ∃ c : Fin d → K₀T, ∑ i, (c i : F) * b i = x }
      one_mem' := ⟨fun k ↦ ⟨(b.repr 1 k : F), hone_mem k⟩, b.sum_repr 1⟩
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        exact ⟨cx + cy, by
          simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]⟩
      mul_mem' := by
        rintro _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun k ↦ ∑ i, ∑ j, cx i * cy j * ⟨(b.repr (b i * b j) k : F), hmul_mem i j k⟩, ?_⟩
        calc ∑ k, ((∑ i, ∑ j, cx i * cy j *
                (⟨(b.repr (b i * b j) k : F), hmul_mem i j k⟩ : K₀T) : K₀T) : F) * b k
            _ = ∑ k, ∑ i, ∑ j, (cx i : F) * (cy j : F) * (b.repr (b i * b j) k : F) * b k :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  push_cast; simp only [Finset.sum_mul]
            _ = ∑ i, ∑ j, (cx i : F) * (cy j : F) * ∑ k, (b.repr (b i * b j) k : F) * b k := by
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
                simp only [Finset.mul_sum, mul_assoc]
            _ = (∑ i, (cx i : F) * b i) * (∑ j, (cy j : F) * b j) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [show ∑ k, (b.repr (b i * b j) k : F) * b k = b i * b j from
                  b.sum_repr (b i * b j)]; ring
      algebraMap_mem' := fun a ↦ ⟨fun k ↦ a * ⟨(b.repr 1 k : F), hone_mem k⟩, by
        simp only [MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum]
        rw [show ∑ k, (b.repr 1 k : F) * b k = 1 from b.sum_repr 1, mul_one]; rfl⟩ }
  let φA : (Fin d → K₀T) →ₗ[K₀T] A :=
    { toFun := fun c ↦ ⟨∑ i, (c i : F) * b i, ⟨c, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Pi.add_apply, AddMemClass.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ Subtype.ext <| by
        change ∑ i, ((r • c) i : F) * b i = (r : F) * ∑ i, (c i : F) * b i
        simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul, mul_assoc, ← Finset.mul_sum] }
  have hφA_surj : Function.Surjective φA := by
    rintro ⟨_, c, hc⟩; exact ⟨c, Subtype.ext hc⟩
  have : FiniteDimensional K₀T A := Module.Finite.of_surjective φA hφA_surj
  let F₀ : Subfield F :=
    { carrier := A.carrier, zero_mem' := zero_mem A, one_mem' := one_mem A
      add_mem' := fun hx hy ↦ A.add_mem hx hy
      neg_mem' := fun hx ↦ A.neg_mem hx
      mul_mem' := fun hx hy ↦ A.mul_mem hx hy
      inv_mem' := by
        intro x hx; rcases eq_or_ne x 0 with rfl | hx0
        · rw [inv_zero]; exact zero_mem A
        · have hinj : Function.Injective (LinearMap.mulLeft K₀T (⟨x, hx⟩ : A)) := fun _ _ h ↦
            Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
          obtain ⟨yA, hyA⟩ := LinearMap.injective_iff_surjective.mp hinj 1
          exact (mul_left_cancel₀ hx0
            ((congrArg Subtype.val hyA).trans (mul_inv_cancel₀ hx0).symm)) ▸ yA.2 }
  have hK₀T_F₀ : K₀T ≤ F₀ := fun x hx ↦ A.algebraMap_mem ⟨x, hx⟩
  have hKF : K₀.map (algebraMap K F) ≤ F₀ := by
    rintro _ ⟨a, ha, rfl⟩; exact hK₀T_F₀ (Subfield.subset_closure (Or.inl ⟨a, ha, rfl⟩))
  have htF : Set.range t ⊆ F₀ := fun _ hx ↦ hK₀T_F₀ (Subfield.subset_closure (Or.inr hx))
  let : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
  let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
  let K₀T₀ : IntermediateField K₀ F₀ := IntermediateField.adjoin K₀ (Set.range t₀)
  have hK₀T₀_le : ∀ z ∈ K₀T₀, (z : F) ∈ K₀T := by
    let M₀ : IntermediateField K₀ F₀ :=
      { carrier := { z : F₀ | (z : F) ∈ K₀T }
        mul_mem' := fun hx hy ↦ K₀T.mul_mem hx hy, add_mem' := fun hx hy ↦ K₀T.add_mem hx hy
        algebraMap_mem' := fun c ↦ Subfield.subset_closure (Or.inl ⟨c.1, c.2, rfl⟩)
        inv_mem' := fun _ hx ↦ K₀T.inv_mem hx }
    have hle : K₀T₀ ≤ M₀ := IntermediateField.adjoin_le_iff.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    exact fun _ hz ↦ hle hz
  have hK₀T_to_K₀T₀ : ∀ (x : F) (hx : x ∈ K₀T), (⟨x, hK₀T_F₀ hx⟩ : F₀) ∈ K₀T₀ := by
    let M₁ : Subfield F :=
      { carrier := { x : F | ∃ hx : x ∈ F₀, (⟨x, hx⟩ : F₀) ∈ K₀T₀ }
        zero_mem' := ⟨zero_mem F₀, zero_mem K₀T₀⟩, one_mem' := ⟨one_mem F₀, one_mem K₀T₀⟩
        add_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨add_mem hx hy, add_mem hx' hy'⟩
        neg_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨neg_mem hx, neg_mem hx'⟩
        mul_mem' := by rintro _ _ ⟨hx, hx'⟩ ⟨hy, hy'⟩; exact ⟨mul_mem hx hy, mul_mem hx' hy'⟩
        inv_mem' := by rintro _ ⟨hx, hx'⟩; exact ⟨inv_mem hx, inv_mem hx'⟩ }
    have hle : K₀T ≤ M₁ := Subfield.closure_le.mpr <| Set.union_subset
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨hKF ⟨a, ha, rfl⟩,
        IntermediateField.algebraMap_mem K₀T₀ (⟨a, ha⟩ : K₀)⟩)
      (by rintro _ ⟨i, rfl⟩; exact ⟨htF ⟨i, rfl⟩,
        IntermediateField.subset_adjoin K₀ (Set.range t₀) ⟨i, rfl⟩⟩)
    exact fun _ hx ↦ (hle hx).2
  have hb_mem : ∀ i : Fin d, b i ∈ F₀ := fun i ↦
    ⟨fun j ↦ if j = i then 1 else 0, by
      rw [Finset.sum_eq_single i]
      · simp
      · intro _ _ hji; simp [hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim⟩
  let φ : (Fin d → K₀T₀) →ₗ[K₀T₀] F₀ :=
    { toFun := fun c ↦ ∑ i, c i • ⟨b i, hb_mem i⟩
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
    have h0 : ∑ i, (⟨((c₁ i - c₂ i : K₀T₀) : F₀).1,
        hK₀T_le (hK₀T₀_le _ (c₁ i - c₂ i).2)⟩ : KT) • b i = 0 := by
      have hsub := congrArg F₀.subtype (sub_eq_zero.mpr h)
      rw [← map_sub, map_zero] at hsub
      change F₀.subtype (∑ i, (c₁ i - c₂ i) • (⟨b i, hb_mem i⟩ : F₀)) = 0 at hsub
      rw [map_sum] at hsub; exact hsub
    funext i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i
    have hi' : (((c₁ i - c₂ i : K₀T₀) : F₀) : F) = 0 := congrArg (Subtype.val : KT → F) hi
    exact sub_eq_zero.mp (Subtype.ext (Subtype.ext hi'))
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨c, hc⟩ := z.2
    refine ⟨fun i ↦ ⟨⟨(c i : F), hK₀T_F₀ (c i).2⟩, hK₀T_to_K₀T₀ (c i : F) (c i).2⟩, Subtype.ext ?_⟩
    change F₀.subtype
      (∑ i, (⟨⟨(c i : F), hK₀T_F₀ (c i).2⟩, _⟩ : K₀T₀) • (⟨b i, hb_mem i⟩ : F₀)) = z.1
    rw [map_sum]; exact hc
  let e : (Fin d → K₀T₀) ≃ₗ[K₀T₀] F₀ := LinearEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
  have hfd₀ : FiniteDimensional K₀T₀ F₀ := e.finiteDimensional
  have hrank : Module.finrank K₀T₀ F₀ = d := by rw [← e.finrank_eq, Module.finrank_fin_fun]
  have hind₀ : AlgebraicIndependent K₀ t₀ :=
    hT.1.of_ringHom_of_comp_eq K₀.subtype F₀.subtype Subtype.val_injective (RingHom.ext fun _ ↦ rfl)
  have htb₀ : IsTranscendenceBasis K₀ t₀ := by
    rw [hind₀.isTranscendenceBasis_iff_isAlgebraic]
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin K₀ (Set.range t₀)) K₀T₀ F₀
  have htop : IntermediateField.adjoin K (F₀ : Set F) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hKT_le : KT ≤ IntermediateField.adjoin K (F₀ : Set F) :=
      IntermediateField.adjoin_le_iff.mpr (htF.trans (subset_adjoin K (F₀ : Set F)))
    rw [← b.sum_repr x]
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (hKT_le (b.repr x i).2) (subset_adjoin K (F₀ : Set F) (hb_mem i))
  have hsep : Algebra.IsSeparable KT F → Algebra.IsSeparable K₀T₀ F₀ := fun hsepKT ↦ by
    let : Algebra K₀T₀ KT := RingHom.toAlgebra
      { toFun := fun z ↦ ⟨(z.1 : F), hK₀T_le (hK₀T₀_le z.1 z.2)⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hb_sep : ∀ i : Fin d, IsSeparable K₀T₀ (⟨b i, hb_mem i⟩ : F₀) := fun i ↦ by
      let x₀ : F₀ := ⟨b i, hb_mem i⟩
      obtain ⟨p₀, hp₀_map⟩ := lem13_40_exists_map_eq_of_coeff_mem_range (K := K₀T₀) (L := KT)
        (minpoly KT (b i)) fun m ↦ ⟨⟨⟨((minpoly KT (b i)).coeff m : F), hK₀T_F₀ (hmin_mem i m)⟩,
          hK₀T_to_K₀T₀ _ (hmin_mem i m)⟩, Subtype.ext rfl⟩
      have hp₀_sep : p₀.Separable := (Polynomial.separable_map (algebraMap K₀T₀ KT)).mp
        (hp₀_map.symm ▸ hsepKT.isSeparable KT (b i))
      have haeval₀ : Polynomial.aeval x₀ p₀ = 0 := Subtype.ext <| by
        change F₀.subtype (Polynomial.aeval x₀ p₀) = 0
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂,
          show F₀.subtype.comp (algebraMap K₀T₀ F₀) = (algebraMap KT F).comp (algebraMap K₀T₀ KT)
            from RingHom.ext fun _ ↦ rfl, ← Polynomial.eval₂_map, hp₀_map]
        exact minpoly.aeval KT (b i)
      obtain ⟨q, hq⟩ := minpoly.dvd K₀T₀ x₀ haeval₀; obtain ⟨u, v, huv⟩ := hp₀_sep
      refine ⟨u * q + v * Polynomial.derivative q, v * q, ?_⟩
      rw [hq, Polynomial.derivative_mul] at huv
      calc (u * q + v * Polynomial.derivative q) * minpoly K₀T₀ x₀ +
            v * q * Polynomial.derivative (minpoly K₀T₀ x₀)
          _ = u * (minpoly K₀T₀ x₀ * q) + v * (Polynomial.derivative (minpoly K₀T₀ x₀) * q +
                minpoly K₀T₀ x₀ * Polynomial.derivative q) := by ring
          _ = 1 := huv
    refine (separableClosure.eq_top_iff K₀T₀ F₀).mp (eq_top_iff.mpr fun z _ ↦ ?_)
    obtain ⟨c, rfl⟩ := hφ_surj z
    change ∑ i, c i • (⟨b i, hb_mem i⟩ : F₀) ∈ separableClosure K₀T₀ F₀
    exact sum_mem fun i _ ↦ by
      rw [Algebra.smul_def]
      exact mul_mem (IntermediateField.algebraMap_mem _ (c i))
        (mem_separableClosure_iff.mpr (hb_sep i))
  exact ⟨K₀, F₀, hKF, htF, hS_extra, hrel, ⟨hresAlg, hfinK₀⟩, htb₀, htop, hfd₀, hrank, hsep⟩

/-- **Kuhlmann, §13.9, Corollary 13.41**: for every valued function field `F` with given
transcendence basis `T` over a tame field `K`, there exists a tame subfield `K₀` of `K` of
finite rank with `𝓀[K₀] = 𝓀[K]` and `vK₀` pure in `vK`, and a function field `F₀` with
transcendence basis `T` over `K₀` such that `F = K · F₀` (13.9) and
`[F₀ : K₀(T)] = [F : K(T)]` (13.10). -/
theorem corollary13_41
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] [IsHenselian K]
    (hK : IsTameField K)
    {ι : Type*} [Finite ι] {t : ι → F} (hT : IsTranscendenceBasis K t)
    (hfd : FiniteDimensional (IntermediateField.adjoin K (Set.range t)) F) :
    ∃ (K₀ : Subfield K) (F₀ : Subfield F)
      (hKF : K₀.map (algebraMap K F) ≤ F₀) (htF : Set.range t ⊆ F₀),
      (letI : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
       letI : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
       IsHenselian K₀ ∧
       (∀ [IsHenselian K₀], IsTameField K₀) ∧
       { H : Subgroup (ValueGroupWithZero K₀)ˣ | IsConvexSubgroup H }.Finite ∧
       Function.Surjective (algebraMap 𝓀[K₀] 𝓀[K]) ∧
       (∀ {a : K}, a ≠ 0 → ∀ {n : ℕ}, n ≠ 0 → ∀ {b : K₀}, b ≠ 0 →
         valuation K (a ^ n) = valuation K (algebraMap K₀ K b) →
           ∃ x : K₀, x ≠ 0 ∧ valuation K (algebraMap K₀ K x) = valuation K a)) ∧
      (letI : Algebra K₀ F₀ := subfieldAlgebra K₀ F₀ hKF
       let t₀ : ι → F₀ := fun i ↦ ⟨t i, htF ⟨i, rfl⟩⟩
       IsTranscendenceBasis K₀ t₀ ∧
       IntermediateField.adjoin K (F₀ : Set F) = ⊤ ∧
       FiniteDimensional (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ ∧
       Module.finrank (IntermediateField.adjoin K₀ (Set.range t₀)) F₀ =
         Module.finrank (IntermediateField.adjoin K (Set.range t)) F) := by
  obtain ⟨K₀, F₀, hKF, htF, -, hrel, ⟨hresAlg, hfin⟩, htb, htop, hfd₀, hrank, -⟩ :=
    exists_finiteRank_subfield_functionField hT hfd ∅
  let : ValuativeRel K₀ := ValuativeRel.comap (algebraMap K₀ K)
  let : ValuativeExtension K₀ K := ValuativeExtension.of_comap K₀ K
  obtain ⟨hHens, hTame, hresSurj, hpure⟩ := lemma13_40 (K := K₀) (L := K) hK hrel hresAlg
  exact ⟨K₀, F₀, hKF, htF, ⟨hHens, hTame, hfin, hresSurj, hpure⟩, htb, htop, hfd₀, hrank⟩

end ValuativeRel

end
