/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.StandardValuationGroup
public import ValuationTheory.Tame.InseparablyDefectlessTransfer

/-!
# Containers for finite subextensions of `F^{1/p}` (Kuhlmann, §14.2, Theorem 14.10)

Helper lemmas constructing a finite container `E = K₀(t') ⊆ F^{1/p}` for a finite subextension
`L ⊆ F^{1/p}` when `F = K(t)` is finitely generated, together with the degree bound
`[E : F] ≤ [K₀ : K] * p ^ |σ|`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.10 (p. 363).
-/

@[expose] public section

universe u

namespace ValuativeRel

section Helpers

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma finset_sum_pow_char {R α : Type*} [CommSemiring R] {p : ℕ} [Fact p.Prime]
    [CharP R p] (s : Finset α) (f : α → R) : (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, f i ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

private lemma isIntegral_of_pow_eq_algebraMap {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {p : ℕ} [hp : Fact p.Prime] {r : Ω} {c : K} (hr : r ^ p = algebraMap K Ω c) : IsIntegral K r :=
  ⟨Polynomial.X ^ p - Polynomial.C c,
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p) (lt_of_le_of_lt Polynomial.degree_C_le
      (by rw [Polynomial.degree_X_pow]; exact_mod_cast hp.out.pos)),
    by rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      hr, sub_self]⟩

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma exists_pthRoot_container {K F : Type u} [Field K] [Field F] [Algebra K F]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP F p] {σ : Type*} [Finite σ] {t : σ → F}
    (hgen : IntermediateField.adjoin K (Set.range t) = ⊤)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    (hL : L ≤ pthRootField (K := F) (p := p)) :
    letI : Algebra K (AlgebraicClosure F) :=
      ((algebraMap F (AlgebraicClosure F)).comp (algebraMap K F)).toAlgebra
    ∃ (K₀ : IntermediateField K (AlgebraicClosure F)) (t' : σ → AlgebraicClosure F),
      FiniteDimensional K K₀ ∧
      (∀ a : K₀, ∃ c : K, (a : AlgebraicClosure F) ^ p = algebraMap K (AlgebraicClosure F) c) ∧
      (∀ k, t' k ^ p = algebraMap F (AlgebraicClosure F) (t k)) ∧
      (∀ z : F, algebraMap F (AlgebraicClosure F) z ∈
        IntermediateField.adjoin K₀ (Set.range t')) ∧
      (∀ z ∈ L, z ∈ IntermediateField.adjoin K₀ (Set.range t')) := by
  classical
  have := Fintype.ofFinite σ
  let Ω := AlgebraicClosure F
  let : Algebra K Ω := ((algebraMap F Ω).comp (algebraMap K F)).toAlgebra
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap F Ω).injective p
  choose t' ht' using fun k ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω (t k)) hp.out.pos
  choose rtK hrtK using fun c : K ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω c) hp.out.pos
  let b := Module.finBasis F L
  choose a ha using fun k ↦ IntermediateField.mem_bot.mp (mem_pthRootField.mp (hL (b k).2))
  have hfg_ex : ∀ k, ∃ fg : MvPolynomial σ K × MvPolynomial σ K,
      MvPolynomial.aeval t fg.1 / MvPolynomial.aeval t fg.2 = a k := fun k ↦ by
    obtain ⟨f, g, h⟩ :=
      (IntermediateField.mem_adjoin_range_iff K t (a k)).mp (by rw [hgen]; trivial)
    exact ⟨(f, g), h.symm⟩
  choose fg hfg using hfg_ex
  let S_K : Finset K := Finset.univ.biUnion fun k ↦
    ((fg k).1.support.image (fg k).1.coeff) ∪ ((fg k).2.support.image (fg k).2.coeff)
  let S : Finset Ω := S_K.image rtK
  let K₀ : IntermediateField K Ω := IntermediateField.adjoin K (S : Set Ω)
  have : Finite (S : Set Ω) := S.finite_toSet.to_subtype
  have hK₀_fin : FiniteDimensional K K₀ := IntermediateField.finiteDimensional_adjoin fun r hr ↦ by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    exact isIntegral_of_pow_eq_algebraMap (hrtK c)
  have hK₀_le : K₀ ≤
      { (⊥ : IntermediateField K Ω).toSubfield.comap (frobenius Ω p) with
        algebraMap_mem' := fun c ↦ by
          change (algebraMap K Ω c) ^ p ∈ (⊥ : IntermediateField K Ω)
          rw [← map_pow]; exact IntermediateField.algebraMap_mem _ _ } :=
    IntermediateField.adjoin_le_iff.mpr fun r hr ↦ by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      exact IntermediateField.mem_bot.mpr ⟨c, (hrtK c).symm⟩
  have hK₀_pow : ∀ u : K₀, ∃ c : K, (u : Ω) ^ p = algebraMap K Ω c := fun u ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hK₀_le u.2); exact ⟨c, hc.symm⟩
  let E_K₀ : IntermediateField K₀ Ω := IntermediateField.adjoin K₀ (Set.range t')
  let F_K : IntermediateField K F :=
    { E_K₀.toSubfield.comap (algebraMap F Ω) with
      algebraMap_mem' := fun c ↦ IntermediateField.algebraMap_mem E_K₀ (algebraMap K K₀ c) }
  have hF_le : ∀ z : F, algebraMap F Ω z ∈ E_K₀ := fun z ↦
    (IntermediateField.adjoin_le_iff (S := Set.range t) (T := F_K)).mpr
      (by
        rintro _ ⟨k, rfl⟩
        change algebraMap F Ω (t k) ∈ E_K₀
        rw [← ht' k]
        exact pow_mem (IntermediateField.subset_adjoin K₀ (Set.range t') ⟨k, rfl⟩) p)
      (by rw [hgen]; trivial)
  have hpow_aeval : ∀ q : MvPolynomial σ K, (∀ d ∈ q.support, q.coeff d ∈ S_K) →
      ∃ u ∈ E_K₀, u ^ p = algebraMap F Ω (MvPolynomial.aeval t q) := fun q hq ↦ by
    refine ⟨∑ d ∈ q.support, rtK (q.coeff d) * ∏ k, t' k ^ d k,
      sum_mem fun d hd ↦ mul_mem
        (IntermediateField.algebraMap_mem E_K₀
          (⟨rtK (q.coeff d), IntermediateField.subset_adjoin K (S : Set Ω)
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem rtK (hq d hd)))⟩ : K₀))
        (prod_mem fun k _ ↦
          pow_mem (IntermediateField.subset_adjoin K₀ (Set.range t') ⟨k, rfl⟩) _), ?_⟩
    rw [finset_sum_pow_char, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [mul_pow, hrtK, map_mul, ← Finset.prod_pow, map_prod]; congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by rw [← pow_mul, mul_comm, pow_mul, ht' k, map_pow]
  have hb_mem (k) : (b k : Ω) ∈ E_K₀ := by
    obtain ⟨uf, huf, hufp⟩ := hpow_aeval (fg k).1 fun d hd ↦ Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)⟩
    obtain ⟨ug, hug, hugp⟩ := hpow_aeval (fg k).2 fun d hd ↦ Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)⟩
    exact (frobenius_inj Ω p (by simpa [frobenius_def] using
      show (uf / ug) ^ p = (b k : Ω) ^ p by rw [div_pow, hufp, hugp, ← map_div₀, hfg k, ha k])) ▸
      div_mem huf hug
  refine ⟨K₀, t', hK₀_fin, hK₀_pow, ht', hF_le, fun z hz ↦ ?_⟩
  rw [show z = ∑ k, algebraMap F Ω (b.repr ⟨z, hz⟩ k) * (b k : Ω) by
    simpa [Algebra.smul_def] using congrArg (fun w : L ↦ (w : Ω)) (b.sum_repr ⟨z, hz⟩).symm]
  exact sum_mem fun k _ ↦ mul_mem (hF_le _) (hb_mem k)

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma finiteDimensional_and_finrank_le {K F Ω : Type u} [Field K] [Field F] [Field Ω]
    [Algebra K F] [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] {p : ℕ} [hp : Fact p.Prime]
    {σ : Type*} [Fintype σ] {t : σ → F} (K₀ : IntermediateField K Ω) [FiniteDimensional K K₀]
    (t' : σ → Ω) (ht' : ∀ k, t' k ^ p = algebraMap F Ω (t k))
    (hF_le : ∀ z : F, algebraMap F Ω z ∈ IntermediateField.adjoin K₀ (Set.range t'))
    (hE_pow : ∀ u ∈ IntermediateField.adjoin K₀ (Set.range t'), ∃ c : F, algebraMap F Ω c = u ^ p) :
    let E : IntermediateField F Ω :=
      { (IntermediateField.adjoin K₀ (Set.range t')).toSubfield with algebraMap_mem' := hF_le }
    FiniteDimensional F E ∧ Module.finrank F E ≤ Module.finrank K K₀ * p ^ Fintype.card σ := by
  intro E
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let E_K₀ : IntermediateField K₀ Ω := IntermediateField.adjoin K₀ (Set.range t')
  let bK := Module.finBasis K K₀
  let Idx := Fin (Module.finrank K K₀) × (σ → Fin p)
  let v : Idx → Ω := fun p₁ ↦ (bK p₁.1 : Ω) * ∏ k, t' k ^ (p₁.2 k : ℕ)
  have hv_mem : ∀ idx : Idx, v idx ∈ E_K₀ := fun (m, a) ↦
    mul_mem (IntermediateField.algebraMap_mem E_K₀ (bK m))
      (prod_mem fun k _ ↦ pow_mem (IntermediateField.subset_adjoin K₀ (Set.range t') ⟨k, rfl⟩) _)
  let vE : Idx → E := fun idx ↦ ⟨v idx, hv_mem idx⟩
  let W : Submodule F Ω := Submodule.span F (Set.range v)
  have hK₀_sum (z : K₀) : (z : Ω) =
      ∑ m, algebraMap F Ω (algebraMap K F (bK.repr z m)) * (bK m : Ω) := by
    simpa [Algebra.smul_def, IsScalarTower.algebraMap_apply K F Ω] using
      congrArg (fun u : K₀ ↦ (u : Ω)) (bK.sum_repr z).symm
  have hK₀_W (z : K₀) : (z : Ω) ∈ W := by
    rw [show (z : Ω) = ∑ m, (algebraMap K F (bK.repr z m)) • v (m, 0) by
      simpa [v, Algebra.smul_def] using hK₀_sum z]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, 0), rfl⟩)
  have hv_mul : ∀ p₁ p₂ : Idx, v p₁ * v p₂ ∈ W := fun (m₁, a₁) (m₂, a₂) ↦ by
    let a₃ : σ → Fin p := fun k ↦ ⟨((a₁ k : ℕ) + (a₂ k : ℕ)) % p, Nat.mod_lt _ hp.out.pos⟩
    let qa : σ → ℕ := fun k ↦ ((a₁ k : ℕ) + (a₂ k : ℕ)) / p
    rw [show v (m₁, a₁) * v (m₂, a₂) =
        ∑ m, (algebraMap K F (bK.repr (bK m₁ * bK m₂) m) * ∏ k, t k ^ qa k) • v (m, a₃) by
      simp only [v, Algebra.smul_def, map_mul]
      rw [mul_mul_mul_comm, show (bK m₁ : Ω) * (bK m₂ : Ω) = _ from hK₀_sum (bK m₁ * bK m₂),
        show (∏ k, t' k ^ (a₁ k : ℕ)) * (∏ k, t' k ^ (a₂ k : ℕ)) =
          algebraMap F Ω (∏ k, t k ^ qa k) * ∏ k, t' k ^ (a₃ k : ℕ) by
          rw [← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ by
            rw [← pow_add, ← Nat.div_add_mod ((a₁ k : ℕ) + (a₂ k : ℕ)) p, pow_add, pow_mul,
              ht' k, map_pow], Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, a₃), rfl⟩)
  have hmul_W : ∀ u w, u ∈ W → w ∈ W → u * w ∈ W := fun u w hu hw ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ u * w ∈ W) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
      (fun r _ _ hu' ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu') hu
    rintro _ ⟨p₁, rfl⟩
    refine Submodule.span_induction (p := fun w _ ↦ v p₁ * w ∈ W) ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
      (fun r _ _ hw' ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hw') hw
    rintro _ ⟨p₂, rfl⟩; exact hv_mul p₁ p₂
  have hpow_W (u) (hu : u ∈ W) (n : ℕ) : u ^ n ∈ W := by
    induction n with
    | zero => simpa using hK₀_W 1
    | succ n ih => rw [pow_succ]; exact hmul_W _ _ ih hu
  have hW_le_E : W ≤ E.toSubmodule :=
    Submodule.span_le.mpr fun _ ⟨idx, hidx⟩ ↦ hidx ▸ hv_mem idx
  have hinv_W : ∀ u ∈ W, u⁻¹ ∈ W := fun u hu ↦ by
    by_cases hu0 : u = 0
    · rw [hu0, inv_zero]; exact W.zero_mem
    · obtain ⟨c, hc⟩ := hE_pow u (hW_le_E hu)
      have hc0 : c ≠ 0 := fun h0 ↦ pow_ne_zero p hu0 (by rw [← hc, h0, map_zero])
      rw [show u⁻¹ = c⁻¹ • u ^ (p - 1) from mul_left_cancel₀ hu0 <| by
        rw [mul_inv_cancel₀ hu0, Algebra.smul_def, mul_left_comm, ← pow_succ',
          Nat.sub_add_cancel hp.out.one_le, ← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]]
      exact Submodule.smul_mem _ c⁻¹ (hpow_W u hu (p - 1))
  let WF : IntermediateField F Ω :=
    { carrier := (W : Set Ω)
      mul_mem' := fun hx hy ↦ hmul_W _ _ hx hy
      one_mem' := hK₀_W 1
      add_mem' := fun hx hy ↦ W.add_mem hx hy
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r ↦ by
        rw [show algebraMap F Ω r = r • (1 : Ω) by simp [Algebra.smul_def]]
        exact Submodule.smul_mem _ r (hK₀_W 1)
      inv_mem' := hinv_W }
  let WK₀ : IntermediateField K₀ Ω := { WF.toSubfield with algebraMap_mem' := hK₀_W }
  have hE_le_WF : E ≤ WF := fun _ hz ↦
    (IntermediateField.adjoin_le_iff (S := Set.range t') (T := WK₀)).mpr (by
      rintro _ ⟨k, rfl⟩
      let ak : σ → Fin p := fun k' ↦ if k' = k then ⟨1, hp.out.one_lt⟩ else 0
      have hprod : (∏ k', t' k' ^ (ak k' : ℕ)) = t' k := by
        rw [Finset.prod_eq_single k (fun _ _ hk' ↦ by simp [ak, hk'])
          (fun h ↦ (h (Finset.mem_univ k)).elim)]; simp [ak]
      change t' k ∈ W
      rw [show t' k = ∑ m, (algebraMap K F (bK.repr 1 m)) • v (m, ak) by
        rw [← one_mul (t' k), show (1 : Ω) = _ from hK₀_sum 1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          simp [v, hprod, Algebra.smul_def, mul_assoc]]
      exact Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m, ak), rfl⟩)) hz
  let φ : (Idx → F) →ₗ[F] E :=
    { toFun := fun c ↦ ∑ idx, c idx • vE idx
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (hE_le_WF z.2)
    exact ⟨c, Subtype.ext (by simpa [φ, vE, Algebra.smul_def] using hc)⟩
  have hE_fin : FiniteDimensional F E := Module.Finite.of_surjective φ hsurj
  refine ⟨hE_fin, ?_⟩
  let bE := Module.finBasis F E
  choose s hs using fun k ↦ hsurj (bE k)
  have hcomp : φ ∘ s = bE := funext hs
  have hli : LinearIndependent F s :=
    LinearIndependent.of_comp φ (hcomp.symm ▸ bE.linearIndependent)
  have hcard : Fintype.card (Fin (Module.finrank F E)) ≤ Module.finrank F (Idx → F) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_eq_card_basis (Pi.basisFun F Idx)] at hcard
  dsimp only [Idx] at hcard
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
  exact hcard

end Helpers

end ValuativeRel

end
