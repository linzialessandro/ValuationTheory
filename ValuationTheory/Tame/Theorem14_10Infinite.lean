/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem14_10Helpers

/-!
# Standard valuation-transcendental extensions, general case (Kuhlmann, §14.2, Theorem 14.10)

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
section Theorem14_10Infinite
private lemma t1410_isIntegral_of_pow_eq_algebraMap {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {p : ℕ} [hp : Fact p.Prime] {r : Ω} {c : K}
    (hr : r ^ p = algebraMap K Ω c) : IsIntegral K r :=
  ⟨Polynomial.X ^ p - Polynomial.C c,
    Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow p)
      (lt_of_le_of_lt Polynomial.degree_C_le
        (by rw [Polynomial.degree_X_pow]; exact_mod_cast hp.out.pos)),
    by rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
      hr, sub_self]⟩
private lemma t1410_isStd_finset {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {ι κ : Type*} {x : ι → F} {y : κ → F}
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
    ext i; simpa [n', i.2] using congrArg (fun g : ι →₀ ℤ ↦ g i.1) hn'0
  · rw [algebraicIndependent_iff]; intro f hf; by_contra hf0
    let toK : (J →₀ ℕ) → (κ →₀ ℕ) := fun d ↦
      Finsupp.onFinset J (fun j ↦ if hj : j ∈ J then d ⟨j, hj⟩ else 0)
        (fun j hj ↦ by by_contra h; simp [h] at hj)
    have htoK_inj : Function.Injective toK := fun d₁ d₂ h ↦ by
      ext j; simpa [toK, j.2] using congrArg (fun e : κ →₀ ℕ ↦ e j.1) h
    let g : MvPolynomial κ 𝓀[K] := ∑ d ∈ f.support, MvPolynomial.monomial (toK d) (f.coeff d)
    have hg0 : g = 0 := hstd.residues_indep.eq_zero_of_aeval_eq_zero g <| by
      rw [map_sum, ← hf, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.aeval_monomial]; congr 1
      rw [Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ pow_zero _, ← Finset.prod_coe_sort J]
      refine (Finset.prod_congr rfl fun j _ ↦ by simp [j.2]).trans
        (Finsupp.prod_fintype d (fun j k ↦ residueOfValOne (hstd.val_eq_one j.1) ^ k)
          fun _ ↦ pow_zero _).symm
    obtain ⟨d₀, hd₀⟩ := mvPolynomial_support_nonempty hf0
    have hcoeff : g.coeff (toK d₀) = 0 := by rw [hg0]; simp
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d₀
      (fun d _ hd ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hd (htoK_inj h)])
      (fun h ↦ (h hd₀).elim), MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff
private lemma t1410_residue_comm {F₀ F L₀ L : Type u}
    [Field F₀] [Field F] [Field L₀] [Field L]
    [Algebra F₀ F] [Algebra F₀ L₀] [Algebra L₀ L] [Algebra F L]
    (hcomm : ∀ a : F₀, algebraMap F L (algebraMap F₀ F a) = algebraMap L₀ L (algebraMap F₀ L₀ a))
    [ValuativeRel F₀] [ValuativeRel F] [ValuativeRel L₀] [ValuativeRel L]
    [ValuativeExtension F₀ F] [ValuativeExtension F₀ L₀]
    [ValuativeExtension L₀ L] [ValuativeExtension F L] (s : 𝓀[F₀]) :
    algebraMap 𝓀[F] 𝓀[L] (algebraMap 𝓀[F₀] 𝓀[F] s) =
      algebraMap 𝓀[L₀] 𝓀[L] (algebraMap 𝓀[F₀] 𝓀[L₀] s) := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[F₀]) s
  simp only [IsLocalRing.ResidueField.algebraMap_residue]; congr 1; apply Subtype.ext
  simpa only [Valuation.HasExtension.val_algebraMap] using hcomm a.1
private lemma t1410_residue_pow {F₀ L₀ : Type u} [Field F₀] [Field L₀] [Algebra F₀ L₀]
    [ValuativeRel F₀] [ValuativeRel L₀] [ValuativeExtension F₀ L₀]
    {p : ℕ} (hL₀_pow : ∀ a : L₀, ∃ c : F₀, a ^ p = algebraMap F₀ L₀ c) (r : 𝓀[L₀]) :
    ∃ s : 𝓀[F₀], algebraMap 𝓀[F₀] 𝓀[L₀] s = r ^ p := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[L₀]) r
  obtain ⟨c, hc⟩ := hL₀_pow a.1
  have hc_le : valuation F₀ c ≤ 1 :=
    (mapValueGroupWithZero_strictMono (A := F₀) (B := L₀)).le_iff_le.mp <| by
      rw [map_one, mapValueGroupWithZero_valuation (A := F₀) (B := L₀), ← hc, map_pow]
      exact pow_le_one₀ zero_le ((Valuation.mem_integer_iff _ _).mp a.2)
  refine ⟨IsLocalRing.residue 𝒪[F₀] ⟨c, (Valuation.mem_integer_iff _ _).mpr hc_le⟩, ?_⟩
  rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow]
  congr 1; apply Subtype.ext; simpa [Valuation.HasExtension.val_algebraMap] using hc.symm
private lemma t1410_finrank_le {F₀ F L₀ L : Type u}
    [Field F₀] [Field F] [Field L₀] [Field L]
    [Algebra F₀ F] [Algebra F₀ L₀] [Algebra L₀ L] [Algebra F L]
    (hcomm : ∀ a : F₀, algebraMap F L (algebraMap F₀ F a) = algebraMap L₀ L (algebraMap F₀ L₀ a))
    [FiniteDimensional F₀ L₀] [FiniteDimensional F L]
    (hgen : ∀ k, ∃ w : L₀, algebraMap L₀ L w = Module.finBasis F L k) :
    Module.finrank F L ≤ Module.finrank F₀ L₀ := by
  let u := Module.finBasis F₀ L₀; let b := Module.finBasis F L
  let φ : (Fin (Module.finrank F₀ L₀) → F) →ₗ[F] L :=
    { toFun := fun c ↦ ∑ i, c i • algebraMap L₀ L (u i)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, mul_smul] }
  have hmem_L₀ (w : L₀) : algebraMap L₀ L w ∈ LinearMap.range φ := by
    refine ⟨fun i ↦ algebraMap F₀ F (u.repr w i), ?_⟩
    have hsum := congrArg (algebraMap L₀ L) (u.sum_repr w)
    rw [map_sum] at hsum; rw [← hsum]
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm]
  have hsurj : Function.Surjective φ := fun z ↦ by
    choose w hw using hgen; rw [← b.sum_repr z]
    exact Submodule.sum_mem (LinearMap.range φ) fun k _ ↦
      Submodule.smul_mem _ _ (hw k ▸ hmem_L₀ (w k))
  choose s hs using fun k ↦ hsurj (b k)
  have hcard := (LinearIndependent.of_comp φ
    ((funext hs : φ ∘ s = b).symm ▸ b.linearIndependent)).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_eq_card_basis (Pi.basisFun F _), Fintype.card_fin] at hcard
private lemma t1410_ramificationIdx_le {F₀ F L₀ L : Type u}
    [Field F₀] [Field F] [Field L₀] [Field L]
    [Algebra F₀ F] [Algebra F₀ L₀] [Algebra L₀ L] [Algebra F L]
    (hcomm : ∀ a : F₀, algebraMap F L (algebraMap F₀ F a) = algebraMap L₀ L (algebraMap F₀ L₀ a))
    [ValuativeRel F₀] [ValuativeRel F] [ValuativeRel L₀] [ValuativeRel L]
    [ValuativeExtension F₀ F] [ValuativeExtension F₀ L₀]
    [ValuativeExtension L₀ L] [ValuativeExtension F L]
    [FiniteDimensional F₀ L₀] [FiniteDimensional F L]
    {p : ℕ} (hL₀_pow : ∀ a : L₀, ∃ d : F₀, a ^ p = algebraMap F₀ L₀ d)
    (htors : ∀ a : F, a ≠ 0 →
      valuation F (a ^ p) ∈ Set.range (mapValueGroupWithZero F₀ F) →
      valuation F a ∈ Set.range (mapValueGroupWithZero F₀ F)) :
    ramificationIdx F₀ L₀ ≤ ramificationIdx F L := by
  classical
  have := finite_valueGroup_quotient (K := F₀) (L := L₀)
  have := finite_valueGroup_quotient (K := F) (L := L)
  have : Fintype (valueGroupQuotient F₀ L₀) := Fintype.ofFinite _
  have : Fintype (valueGroupQuotient F L) := Fintype.ofFinite _
  have hc_ex : ∀ q : valueGroupQuotient F₀ L₀,
      ∃ c : L₀, c ≠ 0 ∧ valuation L₀ c = (q.out : ValueGroupWithZero L₀) := fun q ↦ by
    obtain ⟨c, hc⟩ := valuation_surjective (K := L₀) (q.out : ValueGroupWithZero L₀)
    exact ⟨c, fun h0 ↦ q.out.ne_zero (by simpa [h0] using hc.symm), hc⟩
  choose c hc0 hcval using hc_ex
  have hz0 (q : valueGroupQuotient F₀ L₀) : algebraMap L₀ L (c q) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap L₀ L).injective).mpr (hc0 q)
  let φ : valueGroupQuotient F₀ L₀ → valueGroupQuotient F L := fun q ↦
    QuotientGroup.mk (Units.mk0 (valuation L (algebraMap L₀ L (c q)))
      ((valuation L).ne_zero_iff.mpr (hz0 q)))
  have hφ_inj : Function.Injective φ := by
    intro q₁ q₂ hφ
    obtain ⟨f, hf⟩ := (valueGroupQuotient_eq_iff (F := F) (E := L) (hz0 q₁) (hz0 q₂)).mp hφ
    have hf0 : f ≠ 0 := fun h0 ↦ ((valuation L).ne_zero_iff.mpr (hz0 q₁))
      (by rw [h0, map_zero, map_zero, zero_mul] at hf; exact hf)
    obtain ⟨d, hd⟩ := hL₀_pow (c q₁ / c q₂)
    have hval_div : valuation L (algebraMap L₀ L (c q₁ / c q₂)) =
        mapValueGroupWithZero F L (valuation F f) := by
      apply mul_right_cancel₀ ((valuation L).ne_zero_iff.mpr (hz0 q₂))
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ (hc0 q₂), hf]
    have hpow_mem : valuation F (f ^ p) ∈ Set.range (mapValueGroupWithZero F₀ F) := by
      refine ⟨valuation F₀ d, (mapValueGroupWithZero_strictMono (A := F) (B := L)).injective ?_⟩
      rw [mapValueGroupWithZero_valuation (A := F₀) (B := F),
        mapValueGroupWithZero_valuation (A := F) (B := L),
        mapValueGroupWithZero_valuation (A := F) (B := L), hcomm d,
        ← hd, map_pow, map_pow, hval_div, ← map_pow, ← map_pow,
        mapValueGroupWithZero_valuation (A := F) (B := L)]
    obtain ⟨γ, hγ⟩ := htors f hf0 hpow_mem
    obtain ⟨g, rfl⟩ := valuation_surjective (K := F₀) γ
    have hvc : valuation L₀ (c q₁) =
        mapValueGroupWithZero F₀ L₀ (valuation F₀ g) * valuation L₀ (c q₂) :=
      (mapValueGroupWithZero_strictMono (A := L₀) (B := L)).injective <| by
        rw [map_mul, mapValueGroupWithZero_valuation (A := L₀) (B := L),
          mapValueGroupWithZero_valuation (A := F₀) (B := L₀),
          mapValueGroupWithZero_valuation (A := L₀) (B := L),
          mapValueGroupWithZero_valuation (A := L₀) (B := L), ← hcomm g,
          ← mapValueGroupWithZero_valuation (A := F) (B := L),
          ← mapValueGroupWithZero_valuation (A := F₀) (B := F), hγ, hf]
    have hcos := (valueGroupQuotient_eq_iff (F := F₀) (E := L₀) (hc0 q₁) (hc0 q₂)).mpr ⟨g, hvc⟩
    have hq (q : valueGroupQuotient F₀ L₀) :
        (Units.mk0 (valuation L₀ (c q)) ((valuation L₀).ne_zero_iff.mpr (hc0 q)) :
          valueGroupQuotient F₀ L₀) = q := by
      rw [show Units.mk0 (valuation L₀ (c q)) _ = q.out by ext; exact hcval q,
        QuotientGroup.out_eq']
    exact (hq q₁).symm.trans (hcos.trans (hq q₂))
  simpa [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_injective φ hφ_inj
private lemma t1410_mvPoly_eq_zero_of_pow_mem {A B C D : Type*}
    [Field A] [Field B] [Field C] [Field D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    (hcomm : ∀ s : A, algebraMap B D (algebraMap A B s) = algebraMap C D (algebraMap A C s))
    {p : ℕ} [hp : Fact p.Prime] [CharP D p]
    (hpow : ∀ r : C, ∃ s : A, algebraMap A C s = r ^ p)
    {σ : Type*} [Finite σ] {y : σ → B} (hind : AlgebraicIndependent A y)
    (Q : MvPolynomial σ C) (hQ : MvPolynomial.aeval (algebraMap B D ∘ y) Q = 0) :
    Q = 0 := by
  classical
  let := Fintype.ofFinite σ
  choose q hq using fun m ↦ hpow (Q.coeff m)
  let Qp : MvPolynomial σ A := ∑ m ∈ Q.support, MvPolynomial.monomial (p • m) (q m)
  have hQ_pow : (MvPolynomial.aeval (algebraMap B D ∘ y) Q) ^ p =
      ∑ m ∈ Q.support, (algebraMap C D (Q.coeff m) * ∏ j, algebraMap B D (y j) ^ m j) ^ p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_pow_char]; rfl
  have hQp0 : Qp = 0 := hind.eq_zero_of_aeval_eq_zero Qp <|
    (algebraMap B D).injective <| by
      rw [map_zero]
      have hQp_eval : algebraMap B D (MvPolynomial.aeval y Qp) =
          (MvPolynomial.aeval (algebraMap B D ∘ y) Q) ^ p := by
        rw [hQ_pow]; dsimp only [Qp]; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.aeval_monomial, map_mul, hcomm (q m), hq m, map_pow, mul_pow,
          Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_prod, ← Finset.prod_pow]
        congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Finsupp.smul_apply, smul_eq_mul, map_pow]; rw [← pow_mul, mul_comm]
      rw [hQp_eval, hQ, zero_pow hp.out.ne_zero]
  by_contra hQne; obtain ⟨m₀, hm₀⟩ := mvPolynomial_support_nonempty hQne
  have hsmul_inj : Function.Injective (fun m : σ →₀ ℕ ↦ p • m) := fun m₁ m₂ h ↦ by
    ext j; exact Nat.eq_of_mul_eq_mul_left hp.out.pos
      (by simpa [Finsupp.smul_apply, smul_eq_mul] using congrArg (fun f : σ →₀ ℕ ↦ f j) h)
  have hcoeff : Qp.coeff (p • m₀) = 0 := by rw [hQp0]; simp
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m₀
    (fun _ _ hm ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hm (hsmul_inj h)])
    (fun h ↦ (h hm₀).elim), MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
  exact pow_ne_zero p (MvPolynomial.mem_support_iff.mp hm₀) (by rw [← hq m₀, hcoeff, map_zero])
private lemma t1410_poly_coeff_zero_of_sum_eq_zero {A B C D : Type*}
    [Field A] [Field B] [Field C] [Field D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    (hcomm : ∀ s : A, algebraMap B D (algebraMap A B s) = algebraMap C D (algebraMap A C s))
    {p : ℕ} [Fact p.Prime] [CharP D p]
    (hpow : ∀ r : C, ∃ s : A, algebraMap A C s = r ^ p)
    {σ : Type*} [Finite σ] {y : σ → B} (hind : AlgebraicIndependent A y)
    {d : ℕ} (β : Module.Basis (Fin d) A C)
    (c : Fin d → B) (hc : ∑ k, c k • algebraMap C D (β k) = 0)
    (P : Fin d → MvPolynomial σ A) (E : MvPolynomial σ A) (hE0 : MvPolynomial.aeval y E ≠ 0)
    (hP_eval : ∀ k, MvPolynomial.aeval y (P k) = MvPolynomial.aeval y E * c k) :
    ∀ k, c k = 0 := by
  classical
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion fun k ↦ (P k).support
  let Q : MvPolynomial σ C :=
    ∑ m ∈ S, MvPolynomial.monomial m (∑ k, algebraMap A C ((P k).coeff m) * β k)
  have hQ_coeff (m : σ →₀ ℕ) : Q.coeff m = ∑ k, (P k).coeff m • β k := by
    simp only [Q, MvPolynomial.coeff_sum]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m
        (fun _ _ hm' ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right hm'])
        (fun h ↦ (h hm).elim), MvPolynomial.coeff_monomial, ite_eq_left rfl]
      exact Finset.sum_congr rfl fun k _ ↦ (Algebra.smul_def _ _).symm
    · rw [Finset.sum_eq_zero fun m' hm' ↦ by
        rw [MvPolynomial.coeff_monomial, ite_eq_right fun (h : m' = m) ↦ hm (h ▸ hm')]]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      rw [MvPolynomial.notMem_support_iff.mp fun h ↦
        hm (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, h⟩), zero_smul]
  have hQ_eval : MvPolynomial.aeval (algebraMap B D ∘ y) Q = 0 := by
    have hsum : MvPolynomial.aeval (algebraMap B D ∘ y) Q =
        ∑ k, algebraMap B D (MvPolynomial.aeval y (P k)) * algebraMap C D (β k) := by
      dsimp only [Q]; rw [map_sum]
      calc _ = ∑ m ∈ S, ∑ k, algebraMap B D
                (algebraMap A B ((P k).coeff m) * m.prod fun j e ↦ y j ^ e) *
                algebraMap C D (β k) := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [MvPolynomial.aeval_monomial, map_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_mul, ← hcomm, map_mul, Finsupp.prod, Finsupp.prod, map_prod]
              simp only [Function.comp_apply, map_pow]; ring
          _ = ∑ k, ∑ m ∈ S, algebraMap B D
                (algebraMap A B ((P k).coeff m) * m.prod fun j e ↦ y j ^ e) *
                algebraMap C D (β k) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_mul, ← map_sum]; congr 2
              rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
              refine (Finset.sum_subset
                (fun m hm ↦ Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
                fun m _ hm ↦ by
                  rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, zero_mul]).symm
    rw [hsum, show (∑ k, algebraMap B D (MvPolynomial.aeval y (P k)) * algebraMap C D (β k)) =
        algebraMap B D (MvPolynomial.aeval y E) * ∑ k, c k • algebraMap C D (β k) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [hP_eval k, map_mul, Algebra.smul_def, mul_assoc], hc, mul_zero]
  have hQ0' : Q = 0 := t1410_mvPoly_eq_zero_of_pow_mem hcomm hpow hind Q hQ_eval
  intro k₀
  have hPk0 : P k₀ = 0 := by
    ext m; have hcoeff : ∑ k, (P k).coeff m • β k = 0 := by rw [← hQ_coeff m, hQ0']; simp
    simpa using Fintype.linearIndependent_iff.mp β.linearIndependent _ hcoeff k₀
  exact (mul_eq_zero.mp (by rw [← hP_eval k₀, hPk0, map_zero])).resolve_left hE0
private lemma t1410_inertiaDeg_le {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    {ι κ : Type*} {x : ι → F} {y : κ → F}
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (I : Finset ι) (J : Finset κ)
    (F₀ : IntermediateField K F) [ValuativeRel F₀] [ValuativeExtension F₀ F]
    (hxF₀ : ∀ i : I, x i ∈ F₀) (hyF₀ : ∀ j : J, y j ∈ F₀)
    (hcompl : IsStandardValuationIndependent F₀
      (fun i : {i : ι // i ∉ I} ↦ x i) (fun j : {j : κ // j ∉ J} ↦ y j))
    {L₀ L : Type u} [Field L₀] [Field L]
    [Algebra F₀ L₀] [Algebra L₀ L] [Algebra F L]
    (hcomm : ∀ a : F₀, algebraMap F L (algebraMap F₀ F a) = algebraMap L₀ L (algebraMap F₀ L₀ a))
    [ValuativeRel L₀] [ValuativeRel L]
    [ValuativeExtension F₀ L₀] [ValuativeExtension L₀ L] [ValuativeExtension F L]
    [FiniteDimensional F₀ L₀] [FiniteDimensional F L]
    (hL₀_pow : ∀ a : L₀, ∃ d : F₀, a ^ p = algebraMap F₀ L₀ d) :
    inertiaDeg F₀ L₀ ≤ inertiaDeg F L := by
  classical
  have := finite_residueField_extension (K := F₀) (L := L₀)
  have := finite_residueField_extension (K := F) (L := L)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  have := charP_residueField_of_charP (K := L) (p := p)
  let β := Module.finBasis 𝓀[F₀] 𝓀[L₀]
  have hli : LinearIndependent 𝓀[F] (fun k ↦ algebraMap 𝓀[L₀] 𝓀[L] (β k)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    choose u hu using fun k ↦ IsLocalRing.residue_surjective (R := 𝒪[F]) (c k)
    obtain ⟨I₁, J₁, hu_mem⟩ :=
      exists_finset_adjoin_of_adjoin_eq_top hgen (Finset.univ.image fun k ↦ (u k : F))
    let I' : Finset {i : ι // i ∉ I} := I₁.subtype (· ∉ I)
    let J' : Finset {j : κ // j ∉ J} := J₁.subtype (· ∉ J)
    let x' : I' → F := fun i ↦ x i.1.1
    let y' : J' → F := fun j ↦ y j.1.1
    let A := IntermediateField.adjoin F₀ (Set.range (Sum.elim x' y'))
    have hle : IntermediateField.adjoin K
        (Set.range (Sum.elim (fun i : I₁ ↦ x i) (fun j : J₁ ↦ y j))) ≤
        { A.toSubfield with
          algebraMap_mem' := fun a ↦ by
            have h := IntermediateField.algebraMap_mem A (algebraMap K F₀ a)
            rwa [← IsScalarTower.algebraMap_apply K F₀ F] at h } := by
      rw [IntermediateField.adjoin_le_iff]; rintro _ ⟨⟨i, hi⟩ | ⟨j, hj⟩, rfl⟩
      · by_cases hiI : i ∈ I
        · exact IntermediateField.algebraMap_mem A (⟨x i, hxF₀ ⟨i, hiI⟩⟩ : F₀)
        · exact IntermediateField.subset_adjoin F₀ (Set.range (Sum.elim x' y'))
            ⟨Sum.inl ⟨⟨i, hiI⟩, Finset.mem_subtype.mpr hi⟩, rfl⟩
      · by_cases hjJ : j ∈ J
        · exact IntermediateField.algebraMap_mem A (⟨y j, hyF₀ ⟨j, hjJ⟩⟩ : F₀)
        · exact IntermediateField.subset_adjoin F₀ (Set.range (Sum.elim x' y'))
            ⟨Sum.inr ⟨⟨j, hjJ⟩, Finset.mem_subtype.mpr hj⟩, rfl⟩
    have hstd' : IsStandardValuationIndependent F₀ x' y' := t1410_isStd_finset hcompl I' J'
    let y'bar : J' → 𝓀[F] := fun j ↦ residueOfValOne (hstd'.val_eq_one j)
    have hc_mem (k) : c k ∈ IntermediateField.adjoin 𝓀[F₀] (Set.range y'bar) := by
      have hu_F₀ := hle (hu_mem (u k : F) (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      rw [← hu k]
      exact residue_mem_adjoin_of_mem_adjoin hstd' hu_F₀
        ((Valuation.mem_integer_iff _ _).mp (u k).2)
    have hPQ_ex : ∀ k, ∃ PQ : MvPolynomial J' 𝓀[F₀] × MvPolynomial J' 𝓀[F₀],
        MvPolynomial.aeval y'bar PQ.2 ≠ 0 ∧
        c k = MvPolynomial.aeval y'bar PQ.1 / MvPolynomial.aeval y'bar PQ.2 := fun k ↦ by
      by_cases h0 : c k = 0
      · exact ⟨(0, 1), by simp, by simp [h0]⟩
      · obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff 𝓀[F₀] y'bar (c k)).mp
          (hc_mem k)
        exact ⟨(P, Q), fun hQ0 ↦ h0 (by rw [hPQ, hQ0, div_zero]), hPQ⟩
    choose PQ hQ0 hPQ using hPQ_ex
    let D : MvPolynomial J' 𝓀[F₀] := ∏ k, (PQ k).2
    have hD0 : MvPolynomial.aeval y'bar D ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hQ0 k
    let P : Fin (Module.finrank 𝓀[F₀] 𝓀[L₀]) → MvPolynomial J' 𝓀[F₀] := fun k ↦
      (PQ k).1 * ∏ k' ∈ Finset.univ.erase k, (PQ k').2
    have hP_eval (k) : MvPolynomial.aeval y'bar (P k) = MvPolynomial.aeval y'bar D * c k := by
      simp only [P, D, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ MvPolynomial.aeval y'bar (PQ i).2)
        (Finset.mem_univ k), hPQ k, mul_right_comm,
        mul_comm (MvPolynomial.aeval y'bar (PQ k).2), div_mul_cancel₀ _ (hQ0 k)]
    exact t1410_poly_coeff_zero_of_sum_eq_zero
      (t1410_residue_comm (F₀ := F₀) (F := F) (L₀ := L₀) (L := L) hcomm)
      (t1410_residue_pow hL₀_pow) hstd'.residues_indep β c hc P D hD0 hP_eval
  simpa [inertiaDeg, Fintype.card_fin] using hli.fintype_card_le_finrank
private lemma t1410_defectless_of_opaque_F₀_L
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel F] {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP F p]
    {ι κ : Type*} {x : ι → F} {y : κ → F}
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (I : Finset ι) (J : Finset κ)
    (F₀ : IntermediateField K F) [ValuativeRel F₀] [ValuativeExtension F₀ F]
    (hxF₀ : ∀ i : I, x i ∈ F₀) (hyF₀ : ∀ j : J, y j ∈ F₀)
    (hF₀_id : IsInseparablyDefectless F₀)
    (hcompl : IsStandardValuationIndependent F₀
      (fun i : {i : ι // i ∉ I} ↦ x i) (fun j : {j : κ // j ∉ J} ↦ y j))
    (htors : ∀ a : F, a ≠ 0 →
      valuation F (a ^ p) ∈ Set.range (mapValueGroupWithZero F₀ F) →
      valuation F a ∈ Set.range (mapValueGroupWithZero F₀ F))
    (L : Type u) [Field L] [Algebra F L] [Algebra F₀ L]
    [ValuativeRel L] [ValuativeExtension F L] [FiniteDimensional F L]
    [IsPurelyInseparable F L]
    (hcommFL : ∀ a : F₀, algebraMap F L (algebraMap F₀ F a) = algebraMap F₀ L a)
    (hL_gen : ∀ k : Fin (Module.finrank F L), ∃ c : F₀,
      (Module.finBasis F L k) ^ p = algebraMap F₀ L c) :
    IsDefectlessIn F L := by
  have : CharP F₀ p := charP_of_injective_algebraMap (algebraMap K F₀).injective p
  have : ExpChar F₀ p := .prime hp.out
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  let b := Module.finBasis F L
  choose c hc using hL_gen
  let L₀ : IntermediateField F₀ L := IntermediateField.adjoin F₀ (Set.range b)
  have hcomm (a : F₀) :
      algebraMap F L (algebraMap F₀ F a) = algebraMap L₀ L (algebraMap F₀ L₀ a) := hcommFL a
  have : Finite (Set.range b) := (Set.finite_range b).to_subtype
  have : FiniteDimensional F₀ L₀ := IntermediateField.finiteDimensional_adjoin fun _ hr ↦ by
    obtain ⟨k, rfl⟩ := hr; exact t1410_isIntegral_of_pow_eq_algebraMap (hc k)
  have hL₀_le : L₀ ≤
      { (⊥ : IntermediateField F₀ L).toSubfield.comap (frobenius L p) with
        algebraMap_mem' := fun d ↦ by
          change (algebraMap F₀ L d) ^ p ∈ (⊥ : IntermediateField F₀ L)
          rw [← map_pow]; exact IntermediateField.algebraMap_mem _ _ } :=
    IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨k, rfl⟩; exact IntermediateField.mem_bot.mpr ⟨c k, (hc k).symm⟩
  have hL₀_pow : ∀ a : L₀, ∃ d : F₀, a ^ p = algebraMap F₀ L₀ d := fun a ↦ by
    obtain ⟨d, hd⟩ := IntermediateField.mem_bot.mp (hL₀_le a.2); exact ⟨d, Subtype.ext hd.symm⟩
  have : IsPurelyInseparable F₀ L₀ := (isPurelyInseparable_iff_pow_mem F₀ p).mpr fun a ↦ by
    obtain ⟨d, hd⟩ := hL₀_pow a; exact ⟨1, d, by simpa [pow_one] using hd.symm⟩
  let : ValuativeRel L₀ := ValuativeRel.comap (algebraMap L₀ L)
  have : ValuativeExtension L₀ L := ⟨fun _ _ ↦ (comap_vle_iff (algebraMap L₀ L)).symm⟩
  have : ValuativeExtension F₀ L₀ := ⟨fun a b ↦ by
    rw [comap_vle_iff, ← hcomm a, ← hcomm b]
    exact (vle_iff_vle (A := F) (B := L) _ _).trans (vle_iff_vle (A := F₀) (B := F) a b)⟩
  have hF₀_def : ramificationIdx F₀ L₀ * inertiaDeg F₀ L₀ = Module.finrank F₀ L₀ :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := F₀) (L := L₀)).mp
      hF₀_id.isDefectlessIn
  have hfin := t1410_finrank_le (F₀ := F₀) (F := F) (L₀ := L₀) (L := L) hcomm fun k ↦
    ⟨⟨b k, IntermediateField.subset_adjoin F₀ (Set.range b) ⟨k, rfl⟩⟩, rfl⟩
  have he := t1410_ramificationIdx_le (F₀ := F₀) (F := F) (L₀ := L₀) (L := L) hcomm hL₀_pow htors
  have hf := t1410_inertiaDeg_le hgen I J F₀ hxF₀ hyF₀ hcompl hcomm hL₀_pow
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank (K := F) (L := L)]
  refine le_antisymm (ramificationIdx_mul_inertiaDeg_le_finrank (K := F) (L := L)) ?_
  calc Module.finrank F L ≤ Module.finrank F₀ L₀ := hfin
    _ = ramificationIdx F₀ L₀ * inertiaDeg F₀ L₀ := hF₀_def.symm
    _ ≤ ramificationIdx F L * inertiaDeg F L := Nat.mul_le_mul he hf

/-- **Kuhlmann, Theorem 14.10** (general case): if `(K, v)` is an inseparably defectless valued
field of characteristic `p > 0` and `(F | K, v)` is generated over `K` by a (not necessarily
finite) standard algebraically valuation independent pair `(x, y)` (i.e. `F = K(x, y)`), then
`(F, v)` is inseparably defectless. -/
theorem isInseparablyDefectless_of_adjoin_eq_top_general
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {ι κ : Type*} {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (hK : IsInseparablyDefectless K) :
    IsInseparablyDefectless F := by
  classical
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  refine IsDefectlessInPthRootField.isInseparablyDefectless (K := F) (p := p) fun L _ hL ↦ ?_
  let b := Module.finBasis F L
  choose a ha using fun k ↦ IntermediateField.mem_bot.mp (mem_pthRootField.mp (hL (b k).2))
  obtain ⟨I, J, ha_mem⟩ := exists_finset_adjoin_of_adjoin_eq_top hgen (Finset.univ.image a)
  let F₀ : IntermediateField K F :=
    IntermediateField.adjoin K (Set.range (Sum.elim (fun i : I ↦ x i) (fun j : J ↦ y j)))
  let : ValuativeRel F₀ := ValuativeRel.comap (algebraMap F₀ F)
  have : ValuativeExtension K F₀ := ⟨fun a b ↦ by
    rw [comap_vle_iff]; exact ValuativeExtension.vle_iff_vle a b⟩
  have : ValuativeExtension F₀ F := ⟨fun _ _ ↦ by rw [comap_vle_iff]⟩
  obtain ⟨hstd₀, hcompl⟩ := isStandardValuationIndependent_finset_and_compl hstd I J
  let xI : I → F₀ := fun i ↦ ⟨x i, IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩⟩
  let yJ : J → F₀ := fun j ↦ ⟨y j, IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩⟩
  have hgen₀ : IntermediateField.adjoin K (Set.range (Sum.elim xI yJ)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨z, hz⟩ _
    let E : IntermediateField K F₀ := IntermediateField.adjoin K (Set.range (Sum.elim xI yJ))
    have hle : F₀ ≤ E.map F₀.val := IntermediateField.adjoin_le_iff.mpr <| by
      rintro _ ⟨i | j, rfl⟩
      · exact ⟨xI i, IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩, rfl⟩
      · exact ⟨yJ j, IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩, rfl⟩
    obtain ⟨w, hwE, hwz⟩ := hle hz
    exact (Subtype.ext (show (w : F) = z from hwz) : w = ⟨z, hz⟩) ▸ hwE
  have hF₀_id := isInseparablyDefectless_of_adjoin_eq_top (p := p) hstd₀ hgen₀ hK
  have htors := val_mem_range_of_pow_mem_range_finset_adjoin hstd hgen I J
    (Fact.out : p.Prime).ne_zero
  have : IsPurelyInseparable F L := isPurelyInseparable_of_le_pthRootField L hL
  let := algebraicClosureValuativeRel F; have := algebraicClosureValuativeExtension F
  let := intermediateValuativeRel L; have := valuativeExtension_intermediate L
  let : Algebra F₀ L := ((algebraMap F L).comp (algebraMap F₀ F)).toAlgebra
  exact t1410_defectless_of_opaque_F₀_L (p := p) hgen I J F₀ (fun i ↦ (xI i).2) (fun j ↦ (yJ j).2)
    hF₀_id hcompl htors L (fun _ ↦ rfl) fun k ↦
      ⟨⟨a k, ha_mem (a k) (Finset.mem_image_of_mem a (Finset.mem_univ k))⟩, Subtype.ext (ha k).symm⟩

/-- **Kuhlmann, Theorem 14.10** (general case, henselization): under the same hypotheses,
every henselization `(F, v)^h` of `(F, v)` is inseparably defectless. -/
theorem isInseparablyDefectless_henselization_of_adjoin_eq_top_general
    {K F : Type u} [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [ValuativeRel F] [ValuativeExtension K F]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    {ι κ : Type*} {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    (hK : IsInseparablyDefectless K) (w : extensions F (AlgebraicClosure F)) :
    letI := henselizationValuativeRel w
    IsInseparablyDefectless (henselization w) := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  exact (isInseparablyDefectless_iff_isInseparablyDefectless_henselization (p := p) w).mp
    (isInseparablyDefectless_of_adjoin_eq_top_general (p := p) hstd hgen hK)

end Theorem14_10Infinite

end ValuativeRel
