/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Henselian.Henselization
public import ValuationTheory.Ramification.TameQuotient

/-!
# Absolute ramification theory (Kuhlmann, §7.7, Theorem 7.27)

Let `(K, v)` be a henselian valued field (`[Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]`)
with unique valuation extension to `AlgebraicClosure K` (from `ValuativeRel.defaultExtension K`).
Following Kuhlmann (§7.7), the *absolute inertia field*
`K^i = ValuativeRel.absoluteInertiaField K` and *absolute ramification field*
`K^r = ValuativeRel.absoluteRamificationField K` are defined as the inertia and ramification fields
of `(AlgebraicClosure K / K, v)` inside `AlgebraicClosure K` (which by definition lie inside
`separableClosure K (AlgebraicClosure K)`).

## Main definitions

* `ValuativeRel.absoluteValuativeRel` : the unique extension of the valuative relation on a
  henselian field `K` to `AlgebraicClosure K` (Kuhlmann, §7.7–7.8).
* `ValuativeRel.absoluteInertiaField` : the absolute inertia field `K^i` (Kuhlmann, §7.7).
* `ValuativeRel.absoluteRamificationField` : the absolute ramification field `K^r`
  (Kuhlmann, §7.7).
* `ValuativeRel.absoluteInertiaFieldValuativeRel`,
  `ValuativeRel.absoluteRamificationFieldValuativeRel` : the restricted valuative relations on
  `K^i` and `K^r`.

## Main results

* `ValuativeRel.exists_pow_eq_of_isAlgClosed`, `ValuativeRel.isAlgClosed_residueField` :
  the value group of an algebraically closed valued field is divisible and its residue field is
  algebraically closed (Kuhlmann, Lemma 6.44).
* **Kuhlmann, Theorem 7.27(a)**: `ValuativeRel.isGalois_absoluteInertiaField`,
  `ValuativeRel.isGalois_absoluteRamificationField` (`K^i / K` and `K^r / K` are Galois).
* **Kuhlmann, Theorem 7.27(b)**:
  `ValuativeExtension.mapValueGroupWithZero_absoluteInertiaField_surjective` (`vK^i = vK`),
  `ValuativeExtension.fieldRange_residueField_absoluteInertiaField_eq_separableClosure` and
  `ValuativeExtension.isSepClosed_residueField_absoluteInertiaField` (`𝓀[K^i] = (𝓀[K])^sep`),
  and `ValuativeExtension.absoluteInertiaFieldGalEquiv`
  (`Gal(K^i / K) ≃* Gal(𝓀[K̃] / 𝓀[K])`).
* **Kuhlmann, Theorem 7.27(c)**:
  `ValuativeExtension.valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure` and
  `ValuativeExtension.isPPrimeDivisible_valueGroup_absoluteRamificationField` (`vK^r` is the
  `p'`-divisible hull of `vK`),
  `ValuativeExtension.residueField_absoluteRamificationField_surjective` and
  `ValuativeExtension.residueFieldAbsoluteInertiaEquivRamification` (`𝓀[K^r] = 𝓀[K^i]`),
  `ValuativeExtension.isMulCommutative_gal_absoluteRamificationField_over_absoluteInertiaField`,
  and `ValuativeExtension.isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField`
  (`Gal(K^r / K^i)` is an abelian pro-`p'`-group).
* **Kuhlmann, Theorem 7.27(d)**:
  `ValuativeExtension.isProPGroup_gal_separableClosure_over_absoluteRamificationField` and
  `ValuativeRel.separableClosure_absoluteRamificationField_eq` (`K^sep / K^r` is a `p`-extension).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Lemma 6.44, §7.7, Theorem 7.27.
-/

@[expose] public section

open scoped Pointwise Polynomial ValuativeRel

universe u

namespace ValuativeRel

section AlgClosed

variable {L : Type*} [Field L] [IsAlgClosed L] [ValuativeRel L]

/-- **Kuhlmann, Lemma 6.44** (divisibility of the value group): for an algebraically closed valued
field `(L, v)`, the value group `(ValueGroupWithZero L)ˣ` is divisible. -/
theorem exists_pow_eq_of_isAlgClosed (γ : (ValueGroupWithZero L)ˣ) {n : ℕ} (hn : 0 < n) :
    ∃ δ : (ValueGroupWithZero L)ˣ, δ ^ n = γ := by
  obtain ⟨x, hx⟩ := valuation_surjective (K := L) (γ : ValueGroupWithZero L)
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact γ.ne_zero hx.symm
  let f : L[X] := Polynomial.X ^ n - Polynomial.C x
  have hdeg : f.degree ≠ 0 := by
    have hnd : f.natDegree = n := by simp [f]
    have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hnd; omega
    rw [Polynomial.degree_eq_natDegree hf0, hnd]
    exact Nat.cast_ne_zero.mpr hn.ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f hdeg
  have hyn : y ^ n = x := by
    simpa [f, Polynomial.IsRoot, sub_eq_zero] using hy
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at hyn
    exact hx0 hyn.symm
  refine ⟨Units.mk0 (valuation L y) ((Valuation.ne_zero_iff _).mpr hy0), Units.ext ?_⟩
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hyn, hx]

/-- **Kuhlmann, Lemma 6.44** (residue field of an algebraically closed valued field): for an
algebraically closed valued field `(L, v)`, the residue field `𝓀[L]` is algebraically closed. -/
theorem isAlgClosed_residueField : IsAlgClosed 𝓀[L] := by
  apply IsAlgClosed.of_exists_root
  intro p hp_monic hp_irred
  let A := 𝒪[L]
  let res : A →+* 𝓀[L] := IsLocalRing.residue A
  have hres_surj : Function.Surjective res := IsLocalRing.residue_surjective
  have hdeg_pos : 0 < p.natDegree := hp_irred.natDegree_pos
  choose lift hlift using hres_surj
  let g : A[X] :=
    Polynomial.X ^ p.natDegree +
      ∑ i ∈ Finset.range p.natDegree, Polynomial.C (lift (p.coeff i)) * Polynomial.X ^ i
  have hg_map : g.map res = p := by
    ext i
    simp only [g, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have hsum : (∑ x ∈ Finset.range p.natDegree,
        Polynomial.C (res (lift (p.coeff x))) * Polynomial.X ^ x).coeff i =
        ∑ x ∈ Finset.range p.natDegree,
          (Polynomial.C (res (lift (p.coeff x))) * Polynomial.X ^ x).coeff i :=
      map_sum (Polynomial.lcoeff 𝓀[L] i) _ _
    rw [hsum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i < p.natDegree
    · rw [ite_eq_right hi.ne, zero_add, Finset.sum_eq_single i]
      · simp [hlift]
      · intro j _ hji
        simp [ite_eq_right (Ne.symm hji)]
      · intro hi'
        exact absurd (Finset.mem_range.mpr hi) hi'
    · by_cases heq : i = p.natDegree
      · subst heq
        rw [ite_eq_left rfl, Finset.sum_eq_zero, add_zero]
        · exact hp_monic.coeff_natDegree.symm
        · intro j hj
          have hlt : j < p.natDegree := Finset.mem_range.mp hj
          simp [ite_eq_right hlt.ne']
      · have hgt : p.natDegree < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm heq)
        rw [ite_eq_right hgt.ne', zero_add, Finset.sum_eq_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
        intro j hj
        have hlt : j < p.natDegree := Finset.mem_range.mp hj
        simp [ite_eq_right (lt_trans hlt hgt).ne']
  have hg_monic : g.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hnd : g.natDegree = p.natDegree := by
      have hle : g.natDegree ≤ p.natDegree := by
        rw [Polynomial.natDegree_le_iff_degree_le]
        refine le_trans (Polynomial.degree_add_le _ _) (max_le (by simp) ?_)
        refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun j hj ↦ ?_)
        have hlt : j < p.natDegree := Finset.mem_range.mp hj
        calc (Polynomial.C (lift (p.coeff j)) * Polynomial.X ^ j).degree
            ≤ (Polynomial.C (lift (p.coeff j))).degree + (Polynomial.X ^ j).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ 0 + j := add_le_add Polynomial.degree_C_le (by simp)
          _ ≤ p.natDegree := by rw [zero_add]; exact_mod_cast hlt.le
      have hge : p.natDegree ≤ g.natDegree := by
        rw [← hg_map]
        exact Polynomial.natDegree_map_le
      exact le_antisymm hle hge
    rw [hnd]
    simp only [g, Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte]
    have hsum : (∑ x ∈ Finset.range p.natDegree,
        Polynomial.C (lift (p.coeff x)) * Polynomial.X ^ x).coeff p.natDegree =
        ∑ x ∈ Finset.range p.natDegree,
          (Polynomial.C (lift (p.coeff x)) * Polynomial.X ^ x).coeff p.natDegree :=
      map_sum (Polynomial.lcoeff A p.natDegree) _ _
    rw [hsum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_zero, add_zero]
    intro j hj
    have hlt : j < p.natDegree := Finset.mem_range.mp hj
    simp [ite_eq_right hlt.ne']
  let gL : L[X] := g.map (algebraMap A L)
  have hgL_monic : gL.Monic := hg_monic.map (algebraMap A L)
  have hgL_deg : gL.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hgL_monic.ne_zero, hg_monic.natDegree_map]
    have hnd : g.natDegree = p.natDegree := by
      have h1 : (g.map res).natDegree = g.natDegree := by
        rw [hg_monic.natDegree_map]
      rw [← h1, hg_map]
    rw [hnd]
    exact Nat.cast_ne_zero.mpr hdeg_pos.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root gL hgL_deg
  have hr_int : IsIntegral A r :=
    ⟨g, hg_monic, by simpa [gL, Polynomial.IsRoot, Polynomial.eval_map] using hr⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  refine ⟨res a, ?_⟩
  have hzero : Polynomial.eval a g = 0 := by
    apply Subtype.val_injective (p := (· ∈ A))
    change algebraMap A L (Polynomial.eval a g) = 0
    rw [← Polynomial.eval_map_apply, ha]
    exact hr
  rw [← hg_map, Polynomial.eval_map_apply, hzero, map_zero]

end AlgClosed

section AbsoluteDefs

/-- The unique extension of the valuative relation on a henselian valued field `(K, v)` to
`AlgebraicClosure K` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7–7.8). -/
@[instance_reducible]
noncomputable def absoluteValuativeRel (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K] :
    ValuativeRel (AlgebraicClosure K) :=
  (defaultExtension K).1

variable (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]

/-- `AlgebraicClosure K` equipped with `absoluteValuativeRel K` is a valuative extension of `K`. -/
theorem absoluteValuativeExtension :
    letI := absoluteValuativeRel K
    ValuativeExtension K (AlgebraicClosure K) :=
  (defaultExtension K).2

/-- The unique extension to `AlgebraicClosure K` equals any given
`w : extensions K (AlgebraicClosure K)`. -/
theorem defaultExtension_eq_of_isHenselian (w : extensions K (AlgebraicClosure K)) :
    defaultExtension K = w := by
  have := IsHenselian.subsingleton_extensions (K := K) (L := AlgebraicClosure K)
  exact Subsingleton.elim _ _

/-- The absolute inertia field `(K, v)^i` of a henselian valued field `(K, v)`, defined as the
inertia field of `(AlgebraicClosure K / K, v)` with the unique extension of `v`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
noncomputable def absoluteInertiaField : IntermediateField K (AlgebraicClosure K) :=
  letI := absoluteValuativeRel K
  inertiaField K (L := AlgebraicClosure K)

/-- The absolute ramification field `(K, v)^r` of a henselian valued field `(K, v)`, defined as the
ramification field of `(AlgebraicClosure K / K, v)` with the unique extension of `v`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
noncomputable def absoluteRamificationField : IntermediateField K (AlgebraicClosure K) :=
  letI := absoluteValuativeRel K
  ramificationField K (L := AlgebraicClosure K)

/-- The restricted valuative relation on `absoluteInertiaField K`. -/
@[instance_reducible]
noncomputable def absoluteInertiaFieldValuativeRel : ValuativeRel (absoluteInertiaField K) :=
  @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (absoluteValuativeRel K)
    (algebraMap (absoluteInertiaField K) (AlgebraicClosure K))

/-- The restricted valuative relation on `absoluteRamificationField K`. -/
@[instance_reducible]
noncomputable def absoluteRamificationFieldValuativeRel :
    ValuativeRel (absoluteRamificationField K) :=
  @ValuativeRel.comap _ (AlgebraicClosure K) _ _ (absoluteValuativeRel K)
    (algebraMap (absoluteRamificationField K) (AlgebraicClosure K))

/-- `absoluteInertiaField K` is independent of the choice of extending valuation `w`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
theorem absoluteInertiaField_eq_inertiaField (w : extensions K (AlgebraicClosure K)) :
    absoluteInertiaField K = (letI := w.1; inertiaField K (L := AlgebraicClosure K)) := by
  have hw : defaultExtension K = w := defaultExtension_eq_of_isHenselian K w
  unfold absoluteInertiaField absoluteValuativeRel
  rw [hw]

/-- `absoluteRamificationField K` is independent of the choice of extending valuation `w`
([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
theorem absoluteRamificationField_eq_ramificationField (w : extensions K (AlgebraicClosure K)) :
    absoluteRamificationField K = (letI := w.1; ramificationField K (L := AlgebraicClosure K)) := by
  have hw : defaultExtension K = w := defaultExtension_eq_of_isHenselian K w
  unfold absoluteRamificationField absoluteValuativeRel
  rw [hw]

/-- `K^i ≤ K^r` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
theorem absoluteInertiaField_le_absoluteRamificationField :
    absoluteInertiaField K ≤ absoluteRamificationField K := by
  let := absoluteValuativeRel K
  exact inertiaField_le_ramificationField

/-- `K^r ≤ K^sep` ([F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §7.7). -/
theorem absoluteRamificationField_le_separableClosure :
    absoluteRamificationField K ≤ separableClosure K (AlgebraicClosure K) := by
  let := absoluteValuativeRel K
  exact ValuationSubring.ramificationField_le_separableClosure _

instance instIsSeparableAbsoluteInertiaField :
    Algebra.IsSeparable K (absoluteInertiaField K) := by
  let := absoluteValuativeRel K
  exact ValuationSubring.instIsSeparableInertiaField _

instance instIsSeparableAbsoluteRamificationField :
    Algebra.IsSeparable K (absoluteRamificationField K) := by
  let := absoluteValuativeRel K
  exact ValuationSubring.instIsSeparableRamificationField _

/-- The decomposition field of `AlgebraicClosure K / K` is `⊥` for a henselian field `K`. -/
theorem decompositionField_algebraicClosure_eq_bot :
    (letI := absoluteValuativeRel K; decompositionField K (L := AlgebraicClosure K)) = ⊥ :=
  (isHenselian_iff_henselization_eq_bot (defaultExtension K)).mp inferInstance

/-- For a henselian field `K`, every `K`-automorphism of `AlgebraicClosure K` stabilizes the
unique extending valuation subring. -/
theorem smul_valuationSubring_eq_of_isHenselian
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    letI := absoluteValuativeRel K
    σ • (valuation (AlgebraicClosure K)).valuationSubring =
      (valuation (AlgebraicClosure K)).valuationSubring := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  have := IsHenselian.subsingleton_extensions (K := K) (L := AlgebraicClosure K)
  have htop : (valuation (AlgebraicClosure K)).valuationSubring.decompositionSubgroup K = ⊤ :=
    (ValuationSubring.subsingleton_lyingOver_iff_decompositionSubgroup_eq_top
      (A := (valuation K).valuationSubring)
      (B := (valuation (AlgebraicClosure K)).valuationSubring)
      (by exact (extensionsEquivLyingOver K (AlgebraicClosure K) (defaultExtension K)).2)).mp
      ((extensionsEquivLyingOver K (AlgebraicClosure K)).subsingleton_congr.mp inferInstance)
  have hmem : σ ∈ (valuation (AlgebraicClosure K)).valuationSubring.decompositionSubgroup K := by
    rw [htop]
    exact Subgroup.mem_top σ
  exact MulAction.mem_stabilizer_iff.mp hmem

private theorem isGalois_of_stable {K L : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (E : IntermediateField K L) [Algebra.IsSeparable K E]
    (hstab : ∀ σ : L ≃ₐ[K] L, E.map σ.toAlgHom = E) : IsGalois K E := by
  have : Normal K E := by
    refine ⟨fun x ↦ ?_⟩
    have hmin_eq : minpoly K x = minpoly K (x.1 : L) :=
      (minpoly.algHom_eq E.val Subtype.val_injective x).symm
    have hsplits_L : ((minpoly K x).map (algebraMap K L)).Splits := by
      rw [hmin_eq]
      exact Normal.splits ‹Normal K L› (x.1 : L)
    rw [Polynomial.splits_iff_exists_multiset] at hsplits_L ⊢
    obtain ⟨s, hs⟩ := hsplits_L
    have hs_mem : ∀ y ∈ s, y ∈ E := by
      intro y hy
      have hy_root : ((minpoly K x).map (algebraMap K L)).eval y = 0 := by
        rw [hs, Polynomial.eval_mul, Polynomial.eval_multiset_prod, Multiset.map_map]
        have h0 : (0 : L) ∈ s.map (Polynomial.eval y ∘ fun r ↦ Polynomial.X - Polynomial.C r) :=
          Multiset.mem_map.mpr ⟨y, hy, by simp⟩
        rw [Multiset.prod_eq_zero h0, mul_zero]
      have hy_aeval : Polynomial.aeval y (minpoly K (x.1 : L)) = 0 := by
        rw [← hmin_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact hy_root
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
        (Algebra.IsAlgebraic.isAlgebraic (R := K) (x.1 : L)) hy_aeval
      have hmem : y ∈ E.map σ.toAlgHom := (IntermediateField.mem_map _).mpr ⟨x.1, x.2, hσ⟩
      rwa [hstab σ] at hmem
    let sE : Multiset E := s.pmap (fun y hy ↦ ⟨y, hs_mem y hy⟩) (fun _ h ↦ h)
    refine ⟨sE, ?_⟩
    apply Polynomial.map_injective (algebraMap E L) Subtype.val_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K E L, hs, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    · congr 1
      simp [Polynomial.leadingCoeff_map_of_injective (algebraMap K E).injective]
    · congr 1
      symm
      dsimp only [sE]
      rw [Multiset.map_pmap]
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      exact Multiset.pmap_eq_map (p := (· ∈ s)) (fun r ↦ Polynomial.X - Polynomial.C r) s
        (fun _ h ↦ h)
  exact ⟨⟩

/-- **Kuhlmann, Theorem 7.27(a)** (`K^i / K` is Galois): for a henselian valued field `K`,
the absolute inertia field `K^i` is a Galois extension of `K`. -/
instance isGalois_absoluteInertiaField : IsGalois K (absoluteInertiaField K) := by
  let := absoluteValuativeRel K
  refine isGalois_of_stable (absoluteInertiaField K) fun σ ↦ ?_
  change ((valuation (AlgebraicClosure K)).valuationSubring.inertiaField K).map σ.toAlgHom =
    (valuation (AlgebraicClosure K)).valuationSubring.inertiaField K
  rw [← ValuationSubring.inertiaField_smul σ _, smul_valuationSubring_eq_of_isHenselian K σ]

/-- **Kuhlmann, Theorem 7.27(a)** (`K^r / K` is Galois): for a henselian valued field `K`,
the absolute ramification field `K^r` is a Galois extension of `K`. -/
instance isGalois_absoluteRamificationField : IsGalois K (absoluteRamificationField K) := by
  let := absoluteValuativeRel K
  refine isGalois_of_stable (absoluteRamificationField K) fun σ ↦ ?_
  change ((valuation (AlgebraicClosure K)).valuationSubring.ramificationField K).map σ.toAlgHom =
    (valuation (AlgebraicClosure K)).valuationSubring.ramificationField K
  rw [← ValuationSubring.ramificationField_smul σ _, smul_valuationSubring_eq_of_isHenselian K σ]

/-- The separable closure of `K^r` in `AlgebraicClosure K` equals `separableClosure K K̃`
(since `K^r / K` is separable). -/
theorem separableClosure_absoluteRamificationField_eq :
    (separableClosure (absoluteRamificationField K) (AlgebraicClosure K)).restrictScalars K =
      separableClosure K (AlgebraicClosure K) := by
  ext x
  simp only [IntermediateField.mem_restrictScalars, mem_separableClosure_iff]
  constructor
  · intro hx
    let S := separableClosure (absoluteRamificationField K) (AlgebraicClosure K)
    have : Algebra.IsSeparable K S :=
      Algebra.IsSeparable.trans K (absoluteRamificationField K) S
    have hsep : IsSeparable K (⟨x, mem_separableClosure_iff.mpr hx⟩ : S) :=
      Algebra.IsSeparable.isSeparable K _
    rw [IsSeparable, ← minpoly.algHom_eq (S.val.restrictScalars K) Subtype.val_injective] at hsep
    exact hsep
  · intro hx
    exact IsSeparable.tower_top (absoluteRamificationField K) hx

end AbsoluteDefs

end ValuativeRel

namespace ValuativeExtension

section Theorem727

variable (K : Type u) [Field K] [ValuativeRel K] [ValuativeRel.IsHenselian K]

/-- **Kuhlmann, Theorem 7.27(b)** (`vK^i = vK`): the value-group map
`ValueGroupWithZero K → ValueGroupWithZero K^i` is surjective. -/
theorem mapValueGroupWithZero_absoluteInertiaField_surjective :
    letI := ValuativeRel.absoluteInertiaFieldValuativeRel K
    haveI : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) := by
      let := ValuativeRel.absoluteValuativeRel K
      have := ValuativeRel.absoluteValuativeExtension K
      exact valuativeExtension_of_intermediateField _
    Function.Surjective (mapValueGroupWithZero K (ValuativeRel.absoluteInertiaField K)) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact mapValueGroupWithZero_inertiaField_surjective (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(b)** (`𝓀[K^i] = (𝓀[K])^sep`): the image of `𝓀[K^i]` inside
`𝓀[AlgebraicClosure K]` equals `separableClosure 𝓀[K] 𝓀[AlgebraicClosure K]`. -/
theorem fieldRange_residueField_absoluteInertiaField_eq_separableClosure :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.absoluteInertiaFieldValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    haveI : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
      valuativeExtension_of_intermediateField _
    haveI : ValuativeExtension (ValuativeRel.absoluteInertiaField K) (AlgebraicClosure K) :=
      ValuativeExtension.of_comap _ _
    (IsScalarTower.toAlgHom 𝓀[K] 𝓀[ValuativeRel.absoluteInertiaField K]
      𝓀[AlgebraicClosure K]).fieldRange =
      separableClosure 𝓀[K] 𝓀[AlgebraicClosure K] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact fieldRange_residueField_inertiaField_eq_separableClosure
    (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(b)** (`𝓀[K^i]` is separably closed): since `𝓀[K̃]` is algebraically
closed and `𝓀[K^i]` maps onto `separableClosure 𝓀[K] 𝓀[K̃]`, `𝓀[K^i]` is separably closed. -/
theorem isSepClosed_residueField_absoluteInertiaField :
    letI := ValuativeRel.absoluteInertiaFieldValuativeRel K
    IsSepClosed 𝓀[ValuativeRel.absoluteInertiaField K] := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.absoluteInertiaFieldValuativeRel K
  have : ValuativeExtension K (ValuativeRel.absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  have : ValuativeExtension (ValuativeRel.absoluteInertiaField K) (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  have hAC : IsAlgClosed 𝓀[AlgebraicClosure K] := ValuativeRel.isAlgClosed_residueField
  have hpi : IsPurelyInseparable 𝓀[ValuativeRel.absoluteInertiaField K] 𝓀[AlgebraicClosure K] :=
    isPurelyInseparable_residueField_inertiaField (K := K) (L := AlgebraicClosure K)
  exact (IsSepClosed.separableClosure_eq_bot_iff 𝓀[ValuativeRel.absoluteInertiaField K]
    𝓀[AlgebraicClosure K]).mp (by rw [separableClosure.eq_bot_iff]; exact hpi)

/-- **Kuhlmann, Theorem 7.27(b)** (`Gal(K^i / K) ≃* Gal(𝓀[K̃] / 𝓀[K])`): the Galois group of the
absolute inertia field `K^i / K` is canonically isomorphic to `𝓀[K̃] ≃ₐ[𝓀[K]] 𝓀[K̃]`. -/
noncomputable def absoluteInertiaFieldGalEquiv :
    letI := ValuativeRel.absoluteValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    (ValuativeRel.absoluteInertiaField K ≃ₐ[K] ValuativeRel.absoluteInertiaField K) ≃*
      (𝓀[AlgebraicClosure K] ≃ₐ[𝓀[K]] 𝓀[AlgebraicClosure K]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let Z := ValuativeRel.decompositionField K (L := AlgebraicClosure K)
  have hZ : Z = ⊥ := ValuativeRel.decompositionField_algebraicClosure_eq_bot K
  let TZ := IntermediateField.extendScalars
    (ValuativeRel.decompositionField_le_inertiaField (K := K) (L := AlgebraicClosure K))
  let eGal : (ValuativeRel.absoluteInertiaField K ≃ₐ[K] ValuativeRel.absoluteInertiaField K) ≃*
      (TZ ≃ₐ[Z] TZ) :=
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨(σ ⟨x.1, x.2⟩).1, (σ ⟨x.1, x.2⟩).2⟩
          invFun := fun x ↦ ⟨(σ.symm ⟨x.1, x.2⟩).1, (σ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (σ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_mul σ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add σ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun z ↦ by
            have hz_bot : (z : AlgebraicClosure K) ∈
                (⊥ : IntermediateField K (AlgebraicClosure K)) := by
              rw [← hZ]; exact z.2
            obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp hz_bot
            apply Subtype.ext
            have hz : (⟨z.1, ValuativeRel.decompositionField_le_inertiaField z.2⟩ :
                ValuativeRel.absoluteInertiaField K) =
                algebraMap K (ValuativeRel.absoluteInertiaField K) k :=
              Subtype.ext hk.symm
            change (σ ⟨z.1, ValuativeRel.decompositionField_le_inertiaField z.2⟩).1 = z.1
            rw [hz, σ.commutes]
            exact hk }
      invFun := fun τ ↦
        { toFun := fun x ↦ ⟨(τ ⟨x.1, x.2⟩).1, (τ ⟨x.1, x.2⟩).2⟩
          invFun := fun x ↦ ⟨(τ.symm ⟨x.1, x.2⟩).1, (τ.symm ⟨x.1, x.2⟩).2⟩
          left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.symm_apply_apply ⟨x.1, x.2⟩))
          right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (τ.apply_symm_apply ⟨x.1, x.2⟩))
          map_mul' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_mul τ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          map_add' := fun x y ↦ Subtype.ext (congrArg Subtype.val (map_add τ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩))
          commutes' := fun k ↦ by
            apply Subtype.ext
            exact congrArg Subtype.val (τ.commutes (algebraMap K Z k)) }
      left_inv := fun σ ↦ by ext x; rfl
      right_inv := fun τ ↦ by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  exact eGal.trans (inertiaFieldGalEquiv (K := K) (L := AlgebraicClosure K))

/-- **Kuhlmann, Theorem 7.27(c)** (`vK^r` is the `p'`-divisible hull of `vK`): inside
`(ValueGroupWithZero (AlgebraicClosure K))ˣ`, the value group of `K^r` equals
`pPrimeDivisibleClosure (ringExpChar 𝓀[K]) (valueGroupSubgroup K (AlgebraicClosure K))`. -/
theorem valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.absoluteRamificationFieldValuativeRel K
    haveI : ValuativeExtension K (AlgebraicClosure K) := ValuativeRel.absoluteValuativeExtension K
    haveI : ValuativeExtension (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) :=
      ValuativeExtension.of_comap _ _
    valueGroupSubgroup (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) =
      ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K])
        (valueGroupSubgroup K (AlgebraicClosure K)) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact valueGroupSubgroup_ramificationField_eq_pPrimeDivisibleClosure
    (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(c)** (`vK^r` is `p'`-divisible): every element of the value group of
`K^r` has an `n`-th root in `vK^r` for every `n > 0` coprime to `p = ringExpChar 𝓀[K]`. -/
theorem isPPrimeDivisible_valueGroup_absoluteRamificationField :
    letI := ValuativeRel.absoluteRamificationFieldValuativeRel K
    ∀ (γ : (ValuativeRel.ValueGroupWithZero (ValuativeRel.absoluteRamificationField K))ˣ)
      {n : ℕ}, 0 < n → Nat.Coprime n (ringExpChar 𝓀[K]) →
      ∃ δ : (ValuativeRel.ValueGroupWithZero (ValuativeRel.absoluteRamificationField K))ˣ,
        δ ^ n = γ := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  let := ValuativeRel.absoluteRamificationFieldValuativeRel K
  have : ValuativeExtension (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) :=
    ValuativeExtension.of_comap _ _
  intro γ n hn hcop
  let ι : (ValuativeRel.ValueGroupWithZero (ValuativeRel.absoluteRamificationField K))ˣ →*
      (ValuativeRel.ValueGroupWithZero (AlgebraicClosure K))ˣ :=
    Units.map (mapValueGroupWithZero (ValuativeRel.absoluteRamificationField K)
      (AlgebraicClosure K)).toMonoidHom
  have hι_inj : Function.Injective ι :=
    Units.map_injective (mapValueGroupWithZero_strictMono
      (A := ValuativeRel.absoluteRamificationField K) (B := AlgebraicClosure K)).injective
  obtain ⟨δ', hδ'⟩ := ValuativeRel.exists_pow_eq_of_isAlgClosed (ι γ) hn
  have hmem_γ : ι γ ∈ ValuativeRel.pPrimeDivisibleClosure (ringExpChar 𝓀[K])
      (valueGroupSubgroup K (AlgebraicClosure K)) := by
    rw [← valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K]
    exact ⟨γ, rfl⟩
  obtain ⟨m, hm_pos, hm_cop, hm_mem⟩ := hmem_γ
  have hmem_δ' : δ' ∈ valueGroupSubgroup (ValuativeRel.absoluteRamificationField K)
      (AlgebraicClosure K) := by
    rw [valueGroupSubgroup_absoluteRamificationField_eq_pPrimeDivisibleClosure K]
    refine ⟨n * m, Nat.mul_pos hn hm_pos, hcop.mul_left hm_cop, ?_⟩
    rw [pow_mul, hδ']
    exact hm_mem
  obtain ⟨δ, hδ⟩ := hmem_δ'
  refine ⟨δ, hι_inj ?_⟩
  rw [map_pow, hδ, hδ']

/-- **Kuhlmann, Theorem 7.27(c)** (`𝓀[K^r] = 𝓀[K^i]`): the canonical residue-field map
`𝓀[K^i] → 𝓀[K^r]` is surjective. -/
theorem residueField_absoluteRamificationField_surjective :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.absoluteInertiaFieldValuativeRel K
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) (AlgebraicClosure K))
    haveI : ValuativeExtension (ValuativeRel.absoluteInertiaField K)
      (IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) :=
      valuativeExtension_extendScalars _
    Function.Surjective (algebraMap 𝓀[ValuativeRel.absoluteInertiaField K]
      𝓀[IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)]) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact residueField_ramificationField_surjective (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(c)** (`𝓀[K^i] ≃+* 𝓀[K^r]`): canonical residue-field isomorphism
between the absolute inertia field and absolute ramification field. -/
noncomputable def residueFieldAbsoluteInertiaEquivRamification :
    letI := ValuativeRel.absoluteValuativeRel K
    letI := ValuativeRel.absoluteInertiaFieldValuativeRel K
    letI := ValuativeRel.comap (algebraMap (IntermediateField.extendScalars
      (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) (AlgebraicClosure K))
    haveI : ValuativeExtension (ValuativeRel.absoluteInertiaField K)
      (IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) :=
      valuativeExtension_extendScalars _
    𝓀[ValuativeRel.absoluteInertiaField K] ≃+*
      𝓀[IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)] :=
  letI := ValuativeRel.absoluteValuativeRel K
  haveI := ValuativeRel.absoluteValuativeExtension K
  residueFieldInertiaEquivRamification (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(c)** (`Gal(K^r / K^i)` is abelian). -/
theorem isMulCommutative_gal_absoluteRamificationField_over_absoluteInertiaField :
    IsMulCommutative (IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K) ≃ₐ[
          ValuativeRel.absoluteInertiaField K]
      IntermediateField.extendScalars
        (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact isMulCommutative_gal_ramificationField_over_inertiaField
    (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(c)** (`Gal(K^r / K^i)` is a pro-`p'`-group). -/
theorem isProPPrimeGroup_gal_absoluteRamificationField_over_absoluteInertiaField :
    ValuativeRel.IsProPPrimeGroup (ringExpChar 𝓀[K])
      (IntermediateField.extendScalars
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K) ≃ₐ[
            ValuativeRel.absoluteInertiaField K]
        IntermediateField.extendScalars
          (ValuativeRel.absoluteInertiaField_le_absoluteRamificationField K)) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact isProPPrimeGroup_gal_ramificationField_over_inertiaField
    (K := K) (L := AlgebraicClosure K)

/-- **Kuhlmann, Theorem 7.27(d)** (`K^sep / K^r` is a `p`-extension): the Galois group of
`separableClosure K^r K̃ / K^r` is a pro-`p`-group for `p = ringExpChar 𝓀[K]`. -/
theorem isProPGroup_gal_separableClosure_over_absoluteRamificationField :
    ValuativeRel.IsProPGroup (ringExpChar 𝓀[K])
      (separableClosure (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K) ≃ₐ[
          ValuativeRel.absoluteRamificationField K]
        separableClosure (ValuativeRel.absoluteRamificationField K) (AlgebraicClosure K)) := by
  let := ValuativeRel.absoluteValuativeRel K
  have := ValuativeRel.absoluteValuativeExtension K
  exact isProPGroup_gal_separableClosure_over_ramificationField
    (K := K) (L := AlgebraicClosure K)

end Theorem727

end ValuativeExtension
