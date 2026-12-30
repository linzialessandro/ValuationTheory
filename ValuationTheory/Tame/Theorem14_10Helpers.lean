/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_10

/-!
# Helpers for the general case of Kuhlmann, §14.2, Theorem 14.10

Formalizes the general (not necessarily finite) case of **Kuhlmann, §14.2, Theorem 14.10**
(p. 363): if `(K, v)` is an inseparably defectless valued field of characteristic `p > 0` and
`(F | K, v)` is generated over `K` by a (not necessarily finite) standard algebraically valuation
independent pair `(x, y)`, then `(F, v)` and every henselization `(F, v)^h` are inseparably
defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.10 (p. 363);
  §11.10, Lemma 11.96 (p. 298).
-/

@[expose] public section
open IsLocalRing ValuativeExtension
open scoped ValuativeRel
universe u
namespace ValuativeRel
section Helpers
variable {K F : Type u} [Field K] [Field F] [Algebra K F]
  [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
  {ι κ : Type*} {x : ι → F} {y : κ → F}
omit [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F] in
/-- Every finite subset of `K(x, y)` lies in `K(x|_I, y|_J)` for finite `I, J`.
(Kuhlmann, Theorem 14.10) -/
lemma exists_finset_adjoin_of_adjoin_eq_top
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤) (s : Finset F) :
    ∃ (I : Finset ι) (J : Finset κ), ∀ a ∈ s,
      a ∈ IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j))) := by
  classical
  have hsingle (a : F) : ∃ (I : Finset ι) (J : Finset κ),
      a ∈ IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j))) := by
    have ha : a ∈ IntermediateField.adjoin K (Set.range (Sum.elim x y)) := by
      rw [hgen]; trivial
    obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_range_iff K (Sum.elim x y) a).mp ha
    let S : Finset (ι ⊕ κ) :=
      f.support.biUnion Finsupp.support ∪ g.support.biUnion Finsupp.support
    let I : Finset ι := S.biUnion fun k ↦ Sum.elim (fun i ↦ {i}) (fun _ ↦ ∅) k
    let J : Finset κ := S.biUnion fun k ↦ Sum.elim (fun _ ↦ ∅) (fun j ↦ {j}) k
    have hmem_aeval (p : MvPolynomial (ι ⊕ κ) K)
        (hp : p.support.biUnion Finsupp.support ⊆ S) :
        MvPolynomial.aeval (Sum.elim x y) p ∈
          IntermediateField.adjoin K
            (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j))) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine sum_mem fun d hd ↦ mul_mem (IntermediateField.algebraMap_mem _ _) ?_
      refine prod_mem fun k hk ↦ pow_mem ?_ _
      have hkS : k ∈ S := hp (Finset.mem_biUnion.mpr ⟨d, hd, hk⟩)
      cases k with
      | inl i =>
        have hi : i ∈ I := Finset.mem_biUnion.mpr ⟨Sum.inl i, hkS, Finset.mem_singleton_self i⟩
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl ⟨i, hi⟩, rfl⟩
      | inr j =>
        have hj : j ∈ J := Finset.mem_biUnion.mpr ⟨Sum.inr j, hkS, Finset.mem_singleton_self j⟩
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr ⟨j, hj⟩, rfl⟩
    refine ⟨I, J, ?_⟩
    rw [hfg]
    exact div_mem (hmem_aeval f Finset.subset_union_left)
      (hmem_aeval g Finset.subset_union_right)
  choose I₀ J₀ hmem using hsingle
  refine ⟨s.biUnion I₀, s.biUnion J₀, fun a ha ↦ ?_⟩
  refine (IntermediateField.adjoin_le_iff.mpr ?_) (hmem a)
  rintro _ ⟨⟨i, hi⟩ | ⟨j, hj⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _
      ⟨Sum.inl ⟨i, Finset.mem_biUnion.mpr ⟨a, ha, hi⟩⟩, rfl⟩
  · exact IntermediateField.subset_adjoin _ _
      ⟨Sum.inr ⟨j, Finset.mem_biUnion.mpr ⟨a, ha, hj⟩⟩, rfl⟩
/-- Restricting a standard valuation independent pair to finite subsets `(I, J)` in `F`. -/
private lemma isStandardValuationIndependent_finset
    (hstd : IsStandardValuationIndependent K x y) (I : Finset ι) (J : Finset κ) :
    IsStandardValuationIndependent K (fun i : I ↦ x i.1) (fun j : J ↦ y j.1) := by
  classical
  refine ⟨?_, fun j ↦ hstd.val_eq_one j.1, ?_⟩
  · intro n hmem
    let n' : ι →₀ ℤ := Finsupp.onFinset I (fun i ↦ if hi : i ∈ I then n ⟨i, hi⟩ else 0)
      (fun i hi ↦ by by_contra h; simp [h] at hi)
    have hn'_prod : (n'.prod fun i k ↦ valuation F (x i) ^ k) =
        n.prod fun i k ↦ valuation F (x i.1) ^ k := by
      rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ zpow_zero _,
        Finsupp.prod_fintype _ _ fun _ ↦ zpow_zero _, ← Finset.prod_coe_sort I]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
    have hn'0 : n' = 0 := hstd.values_indep n' (hn'_prod.symm ▸ hmem)
    ext i
    simpa [n', i.2] using congrArg (fun g : ι →₀ ℤ ↦ g i.1) hn'0
  · rw [algebraicIndependent_iff]
    intro f hf
    by_contra hf0
    let toK : (J →₀ ℕ) → (κ →₀ ℕ) := fun d ↦
      Finsupp.onFinset J (fun j ↦ if hj : j ∈ J then d ⟨j, hj⟩ else 0)
        (fun j hj ↦ by by_contra h; simp [h] at hj)
    have htoK_inj : Function.Injective toK := fun d₁ d₂ h ↦ by
      ext j; simpa [toK, j.2] using congrArg (fun e : κ →₀ ℕ ↦ e j.1) h
    let g : MvPolynomial κ 𝓀[K] := ∑ d ∈ f.support, MvPolynomial.monomial (toK d) (f.coeff d)
    have hg_eval :
        MvPolynomial.aeval (fun j : κ ↦ residueOfValOne (hstd.val_eq_one j)) g = 0 := by
      rw [map_sum, ← hf, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]; congr 1
      rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ pow_zero _, ← Finset.prod_coe_sort J]
      refine (Finset.prod_congr rfl fun j _ ↦ by simp [j.2]).trans
        (Finsupp.prod_fintype d (fun j k ↦ residueOfValOne (hstd.val_eq_one j.1) ^ k)
          fun _ ↦ pow_zero _).symm
    have hg0 : g = 0 := hstd.residues_indep.eq_zero_of_aeval_eq_zero g hg_eval
    obtain ⟨d₀, hd₀⟩ := mvPolynomial_support_nonempty hf0
    have hcoeff : g.coeff (toK d₀) = 0 := by rw [hg0]; simp
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d₀
      (fun d _ hd ↦ by
        have hne : toK d ≠ toK d₀ := fun h ↦ hd (htoK_inj h)
        simp [MvPolynomial.coeff_monomial, hne])
      (fun h ↦ (h hd₀).elim)] at hcoeff
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff
private lemma isStandardValuationIndependent_finset_and_compl_aux
    (hstd : IsStandardValuationIndependent K x y) (I : Finset ι) (J : Finset κ)
    (F₀ : IntermediateField K F) [ValuativeRel F₀]
    [ValuativeExtension K F₀] [ValuativeExtension F₀ F]
    (hxF₀ : ∀ i : I, x i ∈ F₀) (hyF₀ : ∀ j : J, y j ∈ F₀)
    (hF₀_le : ∀ a ∈ F₀, a ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))) :
    IsStandardValuationIndependent K
      (fun i : I ↦ (⟨x i, hxF₀ i⟩ : F₀))
      (fun j : J ↦ (⟨y j, hyF₀ j⟩ : F₀)) ∧
    IsStandardValuationIndependent F₀
      (fun i : {i : ι // i ∉ I} ↦ x i) (fun j : {j : κ // j ∉ J} ↦ y j) := by
  classical
  have hstd_IJ : IsStandardValuationIndependent K (fun i : I ↦ x i.1) (fun j : J ↦ y j.1) :=
    isStandardValuationIndependent_finset hstd I J
  refine ⟨?_, ?_⟩
  · let xI : I → F₀ := fun i ↦ ⟨x i, hxF₀ i⟩
    let yJ : J → F₀ := fun j ↦ ⟨y j, hyF₀ j⟩
    have hyJ_one : ∀ j : J, valuation F₀ (yJ j) = 1 := fun j ↦
      (mapValueGroupWithZero_strictMono (A := F₀) (B := F)).injective <| by
        rw [mapValueGroupWithZero_valuation (A := F₀) (B := F), map_one]
        exact hstd.val_eq_one j.1
    refine ⟨?_, hyJ_one, ?_⟩
    · intro n ⟨γ, hγ⟩
      obtain ⟨c, rfl⟩ := valuation_surjective (K := K) γ
      have hmap := congrArg (mapValueGroupWithZero F₀ F) hγ
      rw [mapValueGroupWithZero_valuation (A := K) (B := F₀),
        mapValueGroupWithZero_valuation (A := F₀) (B := F),
        ← IsScalarTower.algebraMap_apply K F₀ F,
        ← mapValueGroupWithZero_valuation (A := K) (B := F),
        Finsupp.prod, map_prod] at hmap
      have hprod : (∏ i ∈ n.support, mapValueGroupWithZero F₀ F (valuation F₀ (xI i) ^ n i)) =
          n.prod fun i k ↦ valuation F (x i.1) ^ k := by
        rw [Finsupp.prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [map_zpow₀, mapValueGroupWithZero_valuation (A := F₀) (B := F)]
        rfl
      rw [hprod] at hmap
      exact hstd_IJ.values_indep n ⟨valuation K c, hmap⟩
    · have hres_comm (s : 𝓀[K]) :
          algebraMap 𝓀[F₀] 𝓀[F] (algebraMap 𝓀[K] 𝓀[F₀] s) = algebraMap 𝓀[K] 𝓀[F] s := by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) s
        simp only [IsLocalRing.ResidueField.algebraMap_residue]
        exact congrArg (IsLocalRing.residue 𝒪[F]) <| Subtype.ext <| by
          simp only [Valuation.HasExtension.val_algebraMap, ← IsScalarTower.algebraMap_apply K F₀ F]
      have hres_yJ (j : J) :
          algebraMap 𝓀[F₀] 𝓀[F] (residueOfValOne (hyJ_one j)) =
            residueOfValOne (hstd.val_eq_one j.1) := by
        rw [residueOfValOne, residueOfValOne, IsLocalRing.ResidueField.algebraMap_residue]
        exact congrArg (IsLocalRing.residue 𝒪[F])
          (Subtype.ext (Valuation.HasExtension.val_algebraMap _))
      rw [algebraicIndependent_iff]
      intro f hf
      refine hstd_IJ.residues_indep.eq_zero_of_aeval_eq_zero f ?_
      have hmap := congrArg (algebraMap 𝓀[F₀] 𝓀[F]) hf
      rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, map_sum] at hmap
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, ← hmap]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_mul, hres_comm, map_prod]
      exact congrArg (algebraMap 𝓀[K] 𝓀[F] (f.coeff d) * ·) <|
        Finset.prod_congr rfl fun j _ ↦ by rw [map_pow, hres_yJ]
  · refine ⟨?_, fun j ↦ hstd.val_eq_one j.1, ?_⟩
    · intro n ⟨γ, hγ⟩
      obtain ⟨z, rfl⟩ := valuation_surjective (K := F₀) γ
      rw [mapValueGroupWithZero_valuation (A := F₀) (B := F)] at hγ
      have hprod_ne : (n.prod fun i k ↦ valuation F (x i.1) ^ k) ≠ 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
          zpow_ne_zero _ ((valuation F).ne_zero_iff.mpr (hstd.values_indep.ne_zero i.1))
      have hz1 : (z : F) ≠ 0 := fun h0 ↦ hprod_ne (by rw [← hγ]; simp [h0])
      obtain ⟨c, m, _, hval_z⟩ :=
        exists_val_eq_mul_zpow_of_mem_adjoin hstd_IJ (hF₀_le z.1 z.2) hz1
      let S : Finset ι := I ∪ n.support.image Subtype.val
      let N : ι →₀ ℤ := Finsupp.onFinset S
        (fun i ↦ if hi : i ∈ I then -m ⟨i, hi⟩ else n ⟨i, hi⟩)
        (fun i hi ↦ by
          by_cases hI : i ∈ I
          · exact Finset.mem_union_left _ hI
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i, hI⟩, ?_, rfl⟩)
            rw [Finsupp.mem_support_iff]; simpa [hI] using hi)
      have hdisj : Disjoint I (n.support.image Subtype.val) := by
        rw [Finset.disjoint_left]
        intro i hiI hiIm
        obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hiIm
        exact hj hiI
      have hN_prod : (N.prod fun i k ↦ valuation F (x i) ^ k) =
          mapValueGroupWithZero K F (valuation K c) := by
        rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ zpow_zero _, Finset.prod_union hdisj,
          ← Finset.prod_coe_sort I,
          Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
        have h1 : (∏ i : I, valuation F (x i.1) ^
            (if hi : i.1 ∈ I then -m ⟨i.1, hi⟩ else n ⟨i.1, hi⟩)) =
            ∏ i : I, valuation F (x i.1) ^ (-m i) :=
          Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
        have h2 : (∏ i ∈ n.support, valuation F (x i.1) ^
            (if hi : i.1 ∈ I then -m ⟨i.1, hi⟩ else n ⟨i.1, hi⟩)) =
            n.prod fun i k ↦ valuation F (x i.1) ^ k := by
          rw [Finsupp.prod]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [i.2]
        rw [h1, h2, ← hγ]
        change (∏ i : I, valuation F (x i.1) ^ (-m i)) * valuation F z.1 = _
        rw [hval_z, mapValueGroupWithZero_valuation (A := K) (B := F),
          mul_left_comm, ← Finset.prod_mul_distrib]
        have hone : (∏ i : I, valuation F (x i.1) ^ (-m i) * valuation F (x i.1) ^ m i) = 1 := by
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [← zpow_add₀ ((valuation F).ne_zero_iff.mpr (hstd.values_indep.ne_zero i.1)),
            neg_add_cancel, zpow_zero]
        rw [hone, mul_one]
      have hN0 : N = 0 := hstd.values_indep N ⟨valuation K c, hN_prod.symm⟩
      ext i
      simpa [N, i.2] using congrArg (fun g : ι →₀ ℤ ↦ g i.1) hN0
    · let ybar : κ → 𝓀[F] := fun j ↦ residueOfValOne (hstd.val_eq_one j)
      let yJ : J → 𝓀[F] := fun j ↦ residueOfValOne (hstd.val_eq_one j.1)
      let yJc : {j : κ // j ∉ J} → 𝓀[F] := fun j ↦ residueOfValOne (hstd.val_eq_one j.1)
      have hres_mem (r : 𝓀[F₀]) :
          algebraMap 𝓀[F₀] 𝓀[F] r ∈ IntermediateField.adjoin 𝓀[K] (Set.range yJ) := by
        obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[F₀]) r
        have ha_le : valuation F (a.1 : F) ≤ 1 :=
          (Valuation.HasExtension.val_map_le_one_iff (valuation F₀) (valuation F) a.1).mpr
            ((Valuation.mem_integer_iff _ _).mp a.2)
        have heq : algebraMap 𝓀[F₀] 𝓀[F] (IsLocalRing.residue 𝒪[F₀] a) =
            IsLocalRing.residue 𝒪[F] ⟨(a.1 : F), (Valuation.mem_integer_iff _ _).mpr ha_le⟩ := by
          rw [IsLocalRing.ResidueField.algebraMap_residue]
          exact congrArg (IsLocalRing.residue 𝒪[F])
            (Subtype.ext (Valuation.HasExtension.val_algebraMap a))
        rw [heq]
        exact residue_mem_adjoin_of_mem_adjoin hstd_IJ (hF₀_le a.1 a.1.2) ha_le
      rw [algebraicIndependent_iff]
      intro P hP
      by_contra hP0
      have hfrac (d : {j : κ // j ∉ J} →₀ ℕ) :
          ∃ num den : MvPolynomial J 𝓀[K],
            algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) =
              MvPolynomial.aeval yJ num / MvPolynomial.aeval yJ den :=
        (IntermediateField.mem_adjoin_range_iff 𝓀[K] yJ _).mp (hres_mem (P.coeff d))
      choose num den hnd using hfrac
      let D : MvPolynomial J 𝓀[K] := ∏ d ∈ P.support, den d
      let Q (d : {j : κ // j ∉ J} →₀ ℕ) : MvPolynomial J 𝓀[K] :=
        num d * ∏ e ∈ P.support.erase d, den e
      have hden_ne (d : {j : κ // j ∉ J} →₀ ℕ) (hd : d ∈ P.support) :
          MvPolynomial.aeval yJ (den d) ≠ 0 := by
        intro h0
        have hPc : algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap 𝓀[F₀] 𝓀[F]).injective).mpr
            (MvPolynomial.mem_support_iff.mp hd)
        exact hPc (by rw [hnd d, h0, div_zero])
      have hD_ne : MvPolynomial.aeval yJ D ≠ 0 := by
        rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun d hd ↦ hden_ne d hd
      have hQ_eq (d : {j : κ // j ∉ J} →₀ ℕ) (hd : d ∈ P.support) :
          MvPolynomial.aeval yJ (Q d) =
            MvPolynomial.aeval yJ D * algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) := by
        calc MvPolynomial.aeval yJ (Q d)
            _ = MvPolynomial.aeval yJ (num d) *
                  ∏ e ∈ P.support.erase d, MvPolynomial.aeval yJ (den e) := by
                simp only [Q, map_mul, map_prod]
            _ = (MvPolynomial.aeval yJ (num d) / MvPolynomial.aeval yJ (den d) *
                  MvPolynomial.aeval yJ (den d)) *
                  ∏ e ∈ P.support.erase d, MvPolynomial.aeval yJ (den e) := by
                rw [div_mul_cancel₀ _ (hden_ne d hd)]
            _ = (MvPolynomial.aeval yJ (den d) *
                  ∏ e ∈ P.support.erase d, MvPolynomial.aeval yJ (den e)) *
                  (MvPolynomial.aeval yJ (num d) / MvPolynomial.aeval yJ (den d)) := by ring
            _ = MvPolynomial.aeval yJ D * algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) := by
                rw [← hnd d,
                  Finset.mul_prod_erase P.support (fun e ↦ MvPolynomial.aeval yJ (den e)) hd]
                simp only [D, map_prod]
      have hQ_ne (d : {j : κ // j ∉ J} →₀ ℕ) (hd : d ∈ P.support) : Q d ≠ 0 := by
        intro h0
        have hPc : algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap 𝓀[F₀] 𝓀[F]).injective).mpr
            (MvPolynomial.mem_support_iff.mp hd)
        have hval := hQ_eq d hd
        rw [h0, map_zero] at hval
        exact mul_ne_zero hD_ne hPc hval.symm
      let combine (d : {j : κ // j ∉ J} →₀ ℕ) (e : J →₀ ℕ) : κ →₀ ℕ :=
        Finsupp.onFinset (J ∪ d.support.image Subtype.val)
          (fun j ↦ if hj : j ∈ J then e ⟨j, hj⟩ else d ⟨j, hj⟩)
          (fun j hj ↦ by
            by_cases hJ : j ∈ J
            · exact Finset.mem_union_left _ hJ
            · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j, hJ⟩, ?_, rfl⟩)
              rw [Finsupp.mem_support_iff]; simpa [hJ] using hj)
      have hcomb_inj {d₁ d₂ : {j : κ // j ∉ J} →₀ ℕ} {e₁ e₂ : J →₀ ℕ}
          (h : combine d₁ e₁ = combine d₂ e₂) : d₁ = d₂ ∧ e₁ = e₂ := by
        refine ⟨?_, ?_⟩
        · ext j; simpa [combine, j.2] using congrArg (fun f : κ →₀ ℕ ↦ f j.1) h
        · ext j; simpa [combine, j.2] using congrArg (fun f : κ →₀ ℕ ↦ f j.1) h
      have hcomb_prod (d : {j : κ // j ∉ J} →₀ ℕ) (e : J →₀ ℕ) :
          ((combine d e).prod fun j k ↦ ybar j ^ k) =
            (∏ j ∈ e.support, yJ j ^ e j) * ∏ j ∈ d.support, yJc j ^ d j := by
        have hdisj : Disjoint J (d.support.image Subtype.val) := by
          rw [Finset.disjoint_left]
          intro j hjJ hjIm
          obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hjIm
          exact hk hjJ
        rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ pow_zero _, Finset.prod_union hdisj,
          ← Finset.prod_coe_sort J, Finset.prod_image (fun a _ b _ h ↦ Subtype.ext h)]
        congr 1
        · refine (Finset.prod_congr rfl fun j _ ↦ by simp [j.2, ybar, yJ]).trans
            (Finsupp.prod_fintype e (fun j k ↦ yJ j ^ k) fun _ ↦ pow_zero _).symm
        · exact Finset.prod_congr rfl fun j _ ↦ by simp [j.2, ybar, yJc]
      let R : MvPolynomial κ 𝓀[K] :=
        ∑ d ∈ P.support, ∑ e ∈ (Q d).support,
          MvPolynomial.monomial (combine d e) ((Q d).coeff e)
      have hR_eval : MvPolynomial.aeval ybar R = 0 := by
        calc MvPolynomial.aeval ybar R
            _ = ∑ d ∈ P.support, ∑ e ∈ (Q d).support,
                  algebraMap 𝓀[K] 𝓀[F] ((Q d).coeff e) *
                    ((∏ j ∈ e.support, yJ j ^ e j) * ∏ j ∈ d.support, yJc j ^ d j) := by
                simp only [R, map_sum, MvPolynomial.aeval_monomial, hcomb_prod]
            _ = ∑ d ∈ P.support,
                  (∑ e ∈ (Q d).support,
                    algebraMap 𝓀[K] 𝓀[F] ((Q d).coeff e) * ∏ j ∈ e.support, yJ j ^ e j) *
                    ∏ j ∈ d.support, yJc j ^ d j := by
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun e _ ↦ (mul_assoc _ _ _).symm
            _ = ∑ d ∈ P.support,
                  (MvPolynomial.aeval yJ D * algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d)) *
                    ∏ j ∈ d.support, yJc j ^ d j := by
                refine Finset.sum_congr rfl fun d hd ↦ ?_
                congr 1
                rw [← hQ_eq d hd, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
            _ = MvPolynomial.aeval yJ D *
                  ∑ d ∈ P.support,
                    algebraMap 𝓀[F₀] 𝓀[F] (P.coeff d) * ∏ j ∈ d.support, yJc j ^ d j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ ↦ mul_assoc _ _ _
            _ = MvPolynomial.aeval yJ D * MvPolynomial.aeval yJc P := by
                rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]; rfl
            _ = 0 := by rw [hP, mul_zero]
      have hR0 : R = 0 := hstd.residues_indep.eq_zero_of_aeval_eq_zero R hR_eval
      obtain ⟨d₀, hd₀⟩ := mvPolynomial_support_nonempty hP0
      obtain ⟨e₀, he₀⟩ := mvPolynomial_support_nonempty (hQ_ne d₀ hd₀)
      have hR_coeff : R.coeff (combine d₀ e₀) = (Q d₀).coeff e₀ := by
        simp only [R, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single d₀]
        · rw [Finset.sum_eq_single e₀]
          · simp [MvPolynomial.coeff_monomial]
          · intro e _ he
            have hne : combine d₀ e ≠ combine d₀ e₀ := fun h ↦ he (hcomb_inj h).2
            simp [MvPolynomial.coeff_monomial, hne]
          · intro h; exact (h he₀).elim
        · intro d _ hd
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hne : combine d e ≠ combine d₀ e₀ := fun h ↦ hd (hcomb_inj h).1
          simp [MvPolynomial.coeff_monomial, hne]
        · intro h; exact (h hd₀).elim
      rw [hR0, AddMonoidAlgebra.coeff_zero] at hR_coeff
      exact MvPolynomial.mem_support_iff.mp he₀ hR_coeff.symm
/-- Restricting a standard valuation independent pair to a finite subset `(I, J)` and its
complement over `F₀ = K(x|_I, y|_J)` preserves standard valuation independence.
(Kuhlmann, Theorem 14.10) -/
lemma isStandardValuationIndependent_finset_and_compl
    (hstd : IsStandardValuationIndependent K x y) (I : Finset ι) (J : Finset κ) :
    let F₀ : IntermediateField K F :=
      IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))
    letI : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
    haveI : ValuativeExtension K F₀ := ⟨fun a b ↦ by
      rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle a b⟩
    haveI : ValuativeExtension F₀ F := ⟨fun _ _ ↦ by rw [comap_vle_iff]⟩
    IsStandardValuationIndependent K
      (fun i : I ↦ (⟨x i, IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩⟩ : F₀))
      (fun j : J ↦ (⟨y j, IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩⟩ : F₀)) ∧
    IsStandardValuationIndependent F₀
      (fun i : {i : ι // i ∉ I} ↦ x i) (fun j : {j : κ // j ∉ J} ↦ y j) := by
  dsimp only
  let F₀ : IntermediateField K F :=
    IntermediateField.adjoin K
      (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))
  let : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
  have : ValuativeExtension K F₀ := ⟨fun a b ↦ by
    rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle a b⟩
  have : ValuativeExtension F₀ F := ⟨fun _ _ ↦ by rw [comap_vle_iff]⟩
  exact isStandardValuationIndependent_finset_and_compl_aux hstd I J F₀
    (fun i ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
    (fun j ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩)
    (fun _ ha ↦ ha)
omit [ValuativeRel K] [ValuativeExtension K F] in
private lemma val_mem_range_of_pow_mem_range_finset_adjoin_aux
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (I : Finset ι) (J : Finset κ) {m : ℕ} (hm : m ≠ 0)
    (F₀ : IntermediateField K F) [ValuativeRel F₀] [ValuativeExtension F₀ F]
    (hxF₀ : ∀ i : I, x i ∈ F₀) (hyF₀ : ∀ j : J, y j ∈ F₀)
    (hcompl : IsStandardValuationIndependent F₀
      (fun i : {i : ι // i ∉ I} ↦ x i) (fun j : {j : κ // j ∉ J} ↦ y j))
    (a : F) (ha : a ≠ 0)
    (hpow : valuation F (a ^ m) ∈ Set.range (mapValueGroupWithZero F₀ F)) :
    valuation F a ∈ Set.range (mapValueGroupWithZero F₀ F) := by
  classical
  obtain ⟨I₁, J₁, ha_mem⟩ := exists_finset_adjoin_of_adjoin_eq_top hgen {a}
  have haI₁ : a ∈ IntermediateField.adjoin K
      (Set.range (Sum.elim (fun i : I₁ ↦ x i) (fun j : J₁ ↦ y j))) :=
    ha_mem a (Finset.mem_singleton_self a)
  let I' : Finset {i : ι // i ∉ I} := I₁.subtype (· ∉ I)
  let J' : Finset {j : κ // j ∉ J} := J₁.subtype (· ∉ J)
  let x' : I' → F := fun i ↦ x i.1.1
  let y' : J' → F := fun j ↦ y j.1.1
  have ha_F₀ : a ∈ IntermediateField.adjoin F₀ (Set.range (Sum.elim x' y')) := by
    let E : IntermediateField F₀ F := IntermediateField.adjoin F₀ (Set.range (Sum.elim x' y'))
    let EK : IntermediateField K F :=
      { E.toSubfield with
        algebraMap_mem' := fun c ↦ by
          have h := IntermediateField.algebraMap_mem E (algebraMap K F₀ c)
          rwa [← IsScalarTower.algebraMap_apply K F₀ F] at h }
    have hle : IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I₁ ↦ x i) (fun j : J₁ ↦ y j))) ≤ EK := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, hi⟩ | ⟨j, hj⟩, rfl⟩
      · by_cases hiI : i ∈ I
        · exact IntermediateField.algebraMap_mem E ⟨x i, hxF₀ ⟨i, hiI⟩⟩
        · exact IntermediateField.subset_adjoin F₀ (Set.range (Sum.elim x' y'))
            ⟨Sum.inl ⟨⟨i, hiI⟩, Finset.mem_subtype.mpr hi⟩, rfl⟩
      · by_cases hjJ : j ∈ J
        · exact IntermediateField.algebraMap_mem E ⟨y j, hyF₀ ⟨j, hjJ⟩⟩
        · exact IntermediateField.subset_adjoin F₀ (Set.range (Sum.elim x' y'))
            ⟨Sum.inr ⟨⟨j, hjJ⟩, Finset.mem_subtype.mpr hj⟩, rfl⟩
    exact hle haI₁
  have hstd' : IsStandardValuationIndependent F₀ x' y' :=
    isStandardValuationIndependent_finset hcompl I' J'
  obtain ⟨c, n, hc, hval_a⟩ := exists_val_eq_mul_zpow_of_mem_adjoin hstd' ha_F₀ ha
  obtain ⟨γ, hγ⟩ := hpow
  obtain ⟨d, rfl⟩ := valuation_surjective (K := F₀) γ
  have heq :
      valuation F (algebraMap F₀ F (c ^ m)) *
          ∏ i : I', valuation F (x' i) ^ ((m : ℤ) * n i) =
        valuation F (algebraMap F₀ F d) * ∏ i : I', valuation F (x' i) ^ (0 : ℤ) := by
    simp only [zpow_zero, Finset.prod_const_one, mul_one]
    have hd_val : valuation F (algebraMap F₀ F d) = valuation F (a ^ m) := by
      rw [← mapValueGroupWithZero_valuation (A := F₀) (B := F), hγ]
    rw [hd_val, map_pow (valuation F) a m, hval_a, mul_pow, map_pow, map_pow, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← zpow_natCast _ m, ← zpow_mul, mul_comm]
  have hmn : (fun i : I' ↦ (m : ℤ) * n i) = 0 :=
    (eq_of_val_mul_zpow_eq hstd'.values_indep (pow_ne_zero m hc) heq).1
  have hn0 : ∀ i : I', n i = 0 := fun i ↦
    (mul_eq_zero.mp (congrFun hmn i)).resolve_left (Nat.cast_ne_zero.mpr hm)
  refine ⟨valuation F₀ c, ?_⟩
  rw [mapValueGroupWithZero_valuation (A := F₀) (B := F), hval_a]
  simp only [hn0, zpow_zero, Finset.prod_const_one, mul_one]
/-- `v(F) / v(F₀)` is torsion-free when `F = K(x, y)` and `F₀ = K(x|_I, y|_J)`.
(Kuhlmann, Theorem 14.10) -/
lemma val_mem_range_of_pow_mem_range_finset_adjoin
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (I : Finset ι) (J : Finset κ) {m : ℕ} (hm : m ≠ 0) :
    let F₀ : IntermediateField K F :=
      IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))
    letI : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
    haveI : ValuativeExtension F₀ F := ⟨fun _ _ ↦ by rw [comap_vle_iff]⟩
    ∀ a : F, a ≠ 0 →
      valuation F (a ^ m) ∈ Set.range (mapValueGroupWithZero F₀ F) →
      valuation F a ∈ Set.range (mapValueGroupWithZero F₀ F) := by
  dsimp only
  let F₀ : IntermediateField K F :=
    IntermediateField.adjoin K
      (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))
  let : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
  have : ValuativeExtension K F₀ := ⟨fun a b ↦ by
    rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle a b⟩
  have : ValuativeExtension F₀ F := ⟨fun _ _ ↦ by rw [comap_vle_iff]⟩
  exact val_mem_range_of_pow_mem_range_finset_adjoin_aux hgen I J hm F₀
    (fun i ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
    (fun j ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩)
    (isStandardValuationIndependent_finset_and_compl_aux hstd I J F₀
      (fun i ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩)
      (fun j ↦ IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩)
      (fun _ ha ↦ ha)).2
end Helpers

end ValuativeRel
