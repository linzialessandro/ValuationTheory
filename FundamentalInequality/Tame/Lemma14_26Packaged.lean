/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.Lemma14_26SepClosed

/-!
# Lemma 14.26

The compositum of a maximal immediate extension with a finite defectless
extension is maximal and immediate, and the finite extension is
separable-algebraically closed in the compositum.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.6,
  Lemma 14.26.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K0 : Type u} [Field K0]

/-- For any element `x` of `compositumInAlgClosure M K`, some `q^n`-th power
of `x` lies in the compositum of `M` with the separable closure of `K0` in `K`
(used in **Kuhlmann, Lemma 14.26**). -/
lemma exists_pow_mem_compositum_separableClosure
    (M : Type u) [Field M] [Algebra K0 M]
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (q : ℕ) [ExpChar K0 q]
    {x : AlgebraicClosure M}
    (hx : x ∈ compositumInAlgClosure (K0 := K0) M K) :
    ∃ n : ℕ, x ^ q ^ n ∈
      compositumInAlgClosure (K0 := K0) M ((separableClosure K0 K).map K.val) := by
  let Ks : IntermediateField K0 (AlgebraicClosure K0) :=
    (separableClosure K0 K).map K.val
  let Cs : IntermediateField M (AlgebraicClosure M) :=
    compositumInAlgClosure (K0 := K0) M Ks
  have : ExpChar (AlgebraicClosure M) q :=
    expChar_of_injective_algebraMap
      (algebraMap K0 (AlgebraicClosure M)).injective q
  have : ExpChar (separableClosure K0 K) q :=
    expChar_of_injective_algebraMap
      (algebraMap K0 (separableClosure K0 K)).injective q
  let S : IntermediateField M (AlgebraicClosure M) :=
    { carrier := {z | ∃ n : ℕ, z ^ q ^ n ∈ Cs}
      algebraMap_mem' := fun m ↦ ⟨0, by simp [Cs.algebraMap_mem m]⟩
      mul_mem' := by
        rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
        refine ⟨na + nb, ?_⟩
        rw [mul_pow]
        refine mul_mem ?_ ?_
        · rw [pow_add, pow_mul]
          exact pow_mem ha (q ^ nb)
        · rw [add_comm, pow_add, pow_mul]
          exact pow_mem hb (q ^ na)
      add_mem' := by
        rintro a b ⟨na, ha⟩ ⟨nb, hb⟩
        refine ⟨na + nb, ?_⟩
        change iterateFrobenius (AlgebraicClosure M) q (na + nb) (a + b) ∈ Cs
        rw [map_add]
        refine add_mem ?_ ?_
        · change a ^ q ^ (na + nb) ∈ Cs
          rw [pow_add, pow_mul]
          exact pow_mem ha (q ^ nb)
        · change b ^ q ^ (na + nb) ∈ Cs
          rw [add_comm, pow_add, pow_mul]
          exact pow_mem hb (q ^ na)
      inv_mem' := by
        rintro a ⟨n, ha⟩
        refine ⟨n, ?_⟩
        rw [inv_pow]
        exact inv_mem ha }
  have hC_le_S : compositumInAlgClosure (K0 := K0) M K ≤ S := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨n, a, ha⟩ :=
      IsPurelyInseparable.pow_mem (separableClosure K0 K) q (⟨y, hy⟩ : K)
    refine ⟨n, ?_⟩
    have ha_Ks : ((a : K) : AlgebraicClosure K0) ∈ Ks :=
      ⟨(a : K), a.2, rfl⟩
    have hpow :
        (algClosureLift (K0 := K0) M y) ^ q ^ n =
          algClosureLift (K0 := K0) M ((a : K) : AlgebraicClosure K0) := by
      rw [← map_pow]
      congr 1
      have ha' : (a : K) = (⟨y, hy⟩ : K) ^ q ^ n := ha
      have ha_val := congrArg (fun z : K ↦ (z : AlgebraicClosure K0)) ha'
      simpa using ha_val.symm
    exact hpow ▸ lift_mem_compositumInAlgClosure (K0 := K0) M Ks ⟨_, ha_Ks⟩
  exact hC_le_S hx

/-- **Kuhlmann, Lemma 14.26** (separable-algebraic closedness over `K`):
if `K0` is separable-algebraically closed in the immediate extension `M`,
and `K/K0` is finite defectless, then every element of the compositum that is
separable over `K` (via `compositumAlgebra`) lies in the image of `toCompositum`. -/
theorem mem_range_toCompositum_of_isSeparable
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (himm : IsImmediate K0 M)
    (hclosed : ∀ y : M, IsSeparable K0 y → y ∈ Set.range (algebraMap K0 M))
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K)
    (x : compositumInAlgClosure (K0 := K0) M K)
    (hsep :
      letI := compositumAlgebra (K0 := K0) M K
      IsSeparable K x) :
    x ∈ Set.range (toCompositum (K0 := K0) M K) := by
  let C := compositumInAlgClosure (K0 := K0) M K
  letI : Algebra K C := compositumAlgebra (K0 := K0) M K
  obtain ⟨q, hq⟩ := ExpChar.exists K0
  have : ExpChar K0 q := hq
  have : ExpChar K q :=
    expChar_of_injective_algebraMap (algebraMap K0 K).injective q
  have : ExpChar (separableClosure K0 K) q :=
    expChar_of_injective_algebraMap
      (algebraMap K0 (separableClosure K0 K)).injective q
  have : ExpChar C q :=
    expChar_of_injective_algebraMap
      ((algebraMap M C).comp (algebraMap K0 M)).injective q
  have : ExpChar (AlgebraicClosure M) q :=
    expChar_of_injective_algebraMap
      (algebraMap K0 (AlgebraicClosure M)).injective q
  have hsep' : (minpoly K x).Separable := hsep
  let P : Polynomial K := minpoly K x
  have hP_sep : P.Separable := hsep'
  have hcoeff_pow : ∀ i : ℕ, ∃ n : ℕ, (P.coeff i) ^ q ^ n ∈ separableClosure K0 K := by
    intro i
    obtain ⟨n, a, ha⟩ :=
      IsPurelyInseparable.pow_mem (separableClosure K0 K) q (P.coeff i)
    exact ⟨n, ha ▸ a.2⟩
  choose n_of hn_of using hcoeff_pow
  let m : ℕ := (Finset.range (P.natDegree + 1)).sup n_of
  have hm : ∀ i : ℕ, (P.coeff i) ^ q ^ m ∈ separableClosure K0 K := by
    intro i
    by_cases hi : i < P.natDegree + 1
    · have hle : n_of i ≤ m :=
        Finset.le_sup (f := n_of) (Finset.mem_range.mpr hi)
      have hm_eq : m = n_of i + (m - n_of i) := by omega
      rw [hm_eq, pow_add, pow_mul]
      exact pow_mem (hn_of i) (q ^ (m - n_of i))
    · have h0 : P.coeff i = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [h0]
      exact pow_mem (zero_mem _) (q ^ m)
  let f : Polynomial K := P.map (iterateFrobenius K q m)
  have hf_mem : ∀ i : ℕ, f.coeff i ∈ separableClosure K0 K := fun i ↦ by
    dsimp only [f]
    rw [Polynomial.coeff_map]
    exact hm i
  have hf_coeffs : (↑f.coeffs : Set K) ⊆ (separableClosure K0 K).toSubring := by
    intro c hc
    obtain ⟨i, hi⟩ := Polynomial.mem_coeffs_iff.mp hc
    exact hi.2 ▸ hf_mem i
  let Q : Polynomial (separableClosure K0 K) :=
    f.toSubring (separableClosure K0 K).toSubring hf_coeffs
  have hQ_map : Q.map (separableClosure K0 K).val.toRingHom = f :=
    Polynomial.map_toSubring f (separableClosure K0 K).toSubring hf_coeffs
  have hf_sep : f.Separable := Polynomial.Separable.map hP_sep
  have hQ_sep : Q.Separable :=
    (Polynomial.separable_map
      (separableClosure K0 K).val.toRingHom).mp (hQ_map ▸ hf_sep)
  have hfx : Polynomial.aeval (x ^ q ^ m) f = 0 := by
    have h0 : iterateFrobenius C q m (Polynomial.aeval x P) = 0 := by
      dsimp only [P]
      rw [minpoly.aeval, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h0
    dsimp only [f]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp :
        (algebraMap K C).comp (iterateFrobenius K q m) =
          (iterateFrobenius C q m).comp (algebraMap K C) := by
      ext a
      change ((algebraMap K C) (a ^ q ^ m) : AlgebraicClosure M) =
        (((algebraMap K C) a) ^ q ^ m : C)
      rw [map_pow]
    rw [hcomp]
    exact h0
  let ι : separableClosure K0 K →ₐ[K0] AlgebraicClosure M :=
    ((algClosureLift (K0 := K0) M).comp K.val).comp (separableClosure K0 K).val
  letI : Algebra (separableClosure K0 K) (AlgebraicClosure M) :=
    ι.toRingHom.toAlgebra
  haveI : IsScalarTower K0 (separableClosure K0 K) (AlgebraicClosure M) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  have hQ_eval : Polynomial.aeval ((x : AlgebraicClosure M) ^ q ^ m) Q = 0 := by
    have h1 : C.val.toRingHom (Polynomial.aeval (x ^ q ^ m) f) = 0 := by
      rw [hfx, map_zero]
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
    rw [← hQ_map, Polynomial.eval₂_map] at h1
    rw [Polynomial.aeval_def]
    have hcomp2 :
        algebraMap (separableClosure K0 K) (AlgebraicClosure M) =
          (C.val.toRingHom.comp (algebraMap K C)).comp
            (separableClosure K0 K).val.toRingHom := by
      ext a
      rfl
    rw [hcomp2]
    have hxpow : C.val.toRingHom (x ^ q ^ m) = (x : AlgebraicClosure M) ^ q ^ m :=
      map_pow C.val.toRingHom x (q ^ m)
    rwa [hxpow] at h1
  have hsep_Ks :
      IsSeparable (separableClosure K0 K) ((x : AlgebraicClosure M) ^ q ^ m) :=
    hQ_sep.of_dvd (minpoly.dvd (separableClosure K0 K) _ hQ_eval)
  have hsep_K0 : IsSeparable K0 ((x : AlgebraicClosure M) ^ q ^ m) :=
    IsSeparable.of_algebra_isSeparable_of_isSeparable K0 hsep_Ks
  have hxpow_mem :
      (x : AlgebraicClosure M) ^ q ^ m ∈ compositumInAlgClosure (K0 := K0) M K :=
    pow_mem x.2 (q ^ m)
  obtain ⟨y, hy⟩ := mem_image_of_isSeparable_of_mem_compositum (K0 := K0) M himm hclosed
    K hdef hxpow_mem hsep_K0
  have hyC : algebraMap K C y = x ^ q ^ m := by
    apply Subtype.ext
    change algClosureLift (K0 := K0) M (y : AlgebraicClosure K0) =
      ((x ^ q ^ m : C) : AlgebraicClosure M)
    rw [hy]
    exact (map_pow C.val.toRingHom x (q ^ m)).symm
  have hdeg : (minpoly K x).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem (F := K) (E := C) (x := x) q).mpr
      ⟨m, y, hyC⟩
  rw [hsep'.natSepDegree_eq_natDegree, minpoly.natDegree_eq_one_iff] at hdeg
  obtain ⟨z, hz⟩ := hdeg
  exact ⟨z, hz⟩

/-- **Kuhlmann, Lemma 14.26**: if `M` is a maximal immediate extension of `K0`
in which `K0` is separable-algebraically closed, and `K/K0` is finite defectless,
then the compositum of `M` and `K` is maximal and immediate over `K`, and every
element of the compositum separable over `K` lies in the image of `K`. -/
theorem lemma14_26
    [ValuativeRel K0] [IsHenselian K0]
    (M : Type u) [Field M] [Algebra K0 M] [ValuativeRel M] [IsHenselian M]
    [ValuativeExtension K0 M]
    (hM : IsMaximalField M)
    (himm : IsImmediate K0 M)
    (hclosed : ∀ y : M, IsSeparable K0 y → y ∈ Set.range (algebraMap K0 M))
    (K : IntermediateField K0 (AlgebraicClosure K0)) [FiniteDimensional K0 K]
    (hdef :
      letI := absoluteValuativeRel K0
      letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
      IsDefectlessIn K0 K) :
    letI := absoluteValuativeRel K0
    letI := ValuativeRel.comap (algebraMap K (AlgebraicClosure K0))
    letI := absoluteValuativeRel M
    let C := compositumInAlgClosure (K0 := K0) M K
    letI := ValuativeRel.comap (algebraMap C (AlgebraicClosure M))
    letI := compositumAlgebra (K0 := K0) M K
    letI : ValuativeExtension K C := ⟨fun x y ↦ toCompositum_vle_iff M K x y⟩
    IsMaximalField C ∧
      IsImmediate K C ∧
      (∀ x : C, IsSeparable K x → x ∈ Set.range (toCompositum (K0 := K0) M K)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isMaximalField_compositumInAlgClosure (K0 := K0) M hM K
  · exact isImmediate_compositum_of_isImmediate_of_isDefectlessIn (K0 := K0) M himm K hdef
  · intro x hsep
    exact mem_range_toCompositum_of_isSeparable (K0 := K0) M himm hclosed K hdef x hsep

end ValuativeRel
