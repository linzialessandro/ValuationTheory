/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.PthRootContainer

/-!
# Standard valuation independence and `p`-th roots (Kuhlmann, §14.2, Theorem 14.10)

Abstract valuation-theoretic steps for the finite case of **Kuhlmann, Theorem 14.10**:
taking `p`-th roots preserves standard valuation independence over a `p`-th-root extension `K₀ / K`,
and yields the lower bounds `e(K₀ | K) * p ^ |ι| ≤ e(E | F)` and `f(K₀ | K) * p ^ |κ| ≤ f(E | F)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.10 (p. 363).
-/

@[expose] public section

open IsLocalRing ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section AbstractSteps

variable {K K₀ F E : Type u} [Field K] [Field K₀] [Field F] [Field E]
  [Algebra K F] [Algebra K K₀] [Algebra K₀ E] [Algebra F E] [Algebra K E]
  [IsScalarTower K K₀ E] [IsScalarTower K F E]
  [ValuativeRel K] [ValuativeRel K₀] [ValuativeRel F] [ValuativeRel E]
  [ValuativeExtension K F] [ValuativeExtension K K₀]
  [ValuativeExtension K₀ E] [ValuativeExtension F E]

private lemma residue_comm (s : 𝓀[K]) :
    algebraMap 𝓀[F] 𝓀[E] (algebraMap 𝓀[K] 𝓀[F] s) =
      algebraMap 𝓀[K₀] 𝓀[E] (algebraMap 𝓀[K] 𝓀[K₀] s) := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) s
  simp only [IsLocalRing.ResidueField.algebraMap_residue]; congr 1; apply Subtype.ext
  simp only [Valuation.HasExtension.val_algebraMap, ← IsScalarTower.algebraMap_apply K F E,
    ← IsScalarTower.algebraMap_apply K K₀ E]

private lemma residue_pow_eq {p : ℕ} {y : F} {y' : E} (hy : valuation F y = 1)
    (hy' : valuation E y' = 1) (hpow : y' ^ p = algebraMap F E y) :
    algebraMap 𝓀[F] 𝓀[E] (residueOfValOne hy) = residueOfValOne hy' ^ p := by
  rw [residueOfValOne, residueOfValOne, IsLocalRing.ResidueField.algebraMap_residue, ← map_pow]
  congr 1; apply Subtype.ext; simpa [Valuation.HasExtension.val_algebraMap] using hpow.symm

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma isStandardValuationIndependent_pthRoots {p : ℕ} [hp : Fact p.Prime] [CharP K p]
    {ι κ : Type*} [Finite κ] {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hK₀_pow : ∀ a : K₀, ∃ c : K, a ^ p = algebraMap K K₀ c)
    {x' : ι → E} {y' : κ → E}
    (hx' : ∀ i, x' i ^ p = algebraMap F E (x i)) (hy' : ∀ j, y' j ^ p = algebraMap F E (y j)) :
    IsStandardValuationIndependent K₀ x' y' := by
  classical
  have := Fintype.ofFinite κ
  have hval_x' : ValuesRationallyIndependent K₀ x' := fun n ⟨γ, hγ⟩ ↦ by
    obtain ⟨a, rfl⟩ := valuation_surjective (K := K₀) γ; obtain ⟨c, hc⟩ := hK₀_pow a
    have hpow := congrArg (· ^ p) hγ.symm
    rw [Finsupp.prod, ← Finset.prod_pow, mapValueGroupWithZero_valuation (A := K₀) (B := E),
      ← map_pow, ← map_pow, hc,
      show (∏ i ∈ n.support, (valuation E (x' i) ^ n i) ^ p) =
          mapValueGroupWithZero F E (n.prod fun i k ↦ valuation F (x i) ^ k) by
        rw [Finsupp.prod, map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by
          rw [map_zpow₀, mapValueGroupWithZero_valuation (A := F) (B := E),
            ← zpow_natCast _ p, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow, hx' i],
      show valuation E (algebraMap K₀ E (algebraMap K K₀ c)) =
          mapValueGroupWithZero F E (mapValueGroupWithZero K F (valuation K c)) by
        rw [mapValueGroupWithZero_valuation (A := K) (B := F),
          mapValueGroupWithZero_valuation (A := F) (B := E),
          ← IsScalarTower.algebraMap_apply K F E, ← IsScalarTower.algebraMap_apply K K₀ E]] at hpow
    exact hstd.values_indep n ⟨valuation K c,
      ((mapValueGroupWithZero_strictMono (A := F) (B := E)).injective hpow).symm⟩
  have hy'_one : ∀ j, valuation E (y' j) = 1 := fun j ↦
    (pow_left_inj₀ zero_le zero_le hp.out.ne_zero).mp <| by
      rw [← map_pow, hy' j, one_pow, ← mapValueGroupWithZero_valuation (A := F) (B := E),
        hstd.val_eq_one j, map_one]
  refine ⟨hval_x', hy'_one, ?_⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have := charP_residueField_of_charP (K := E) (p := p)
  have hres_pow : ∀ r : 𝓀[K₀], ∃ s : 𝓀[K], algebraMap 𝓀[K] 𝓀[K₀] s = r ^ p := fun r ↦ by
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K₀]) r; obtain ⟨c, hc⟩ := hK₀_pow a.1
    have hc_le : valuation K c ≤ 1 :=
      (mapValueGroupWithZero_strictMono (A := K) (B := K₀)).le_iff_le.mp <| by
        rw [map_one, mapValueGroupWithZero_valuation (A := K) (B := K₀), ← hc, map_pow]
        exact pow_le_one₀ zero_le ((Valuation.mem_integer_iff _ _).mp a.2)
    refine ⟨IsLocalRing.residue 𝒪[K] ⟨c, (Valuation.mem_integer_iff _ _).mpr hc_le⟩, ?_⟩
    rw [IsLocalRing.ResidueField.algebraMap_residue, ← map_pow]
    congr 1; apply Subtype.ext; simpa [Valuation.HasExtension.val_algebraMap] using hc.symm
  rw [algebraicIndependent_iff]; intro f hf; by_contra hf0
  choose c hc using fun d ↦ hres_pow (f.coeff d)
  let g : MvPolynomial κ 𝓀[K] := ∑ d ∈ f.support, MvPolynomial.monomial d (c d)
  have hg0 : g = 0 := hstd.residues_indep.eq_zero_of_aeval_eq_zero g <|
    (algebraMap 𝓀[F] 𝓀[E]).injective <| by
      rw [map_zero, map_sum, map_sum,
        show (∑ d ∈ f.support, algebraMap 𝓀[F] 𝓀[E]
            (MvPolynomial.aeval (fun j ↦ residueOfValOne (hstd.val_eq_one j))
              (MvPolynomial.monomial d (c d)))) =
            (MvPolynomial.aeval (fun j ↦ residueOfValOne (hy'_one j)) f) ^ p by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_pow_char]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [MvPolynomial.aeval_monomial, map_mul,
            residue_comm (K := K) (K₀ := K₀) (F := F) (E := E), hc d, map_pow, mul_pow,
            Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, map_prod, ← Finset.prod_pow]; congr 1
          exact Finset.prod_congr rfl fun j _ ↦ by
            rw [map_pow, residue_pow_eq (hstd.val_eq_one j) (hy'_one j) (hy' j),
              ← pow_mul, mul_comm, pow_mul], hf, zero_pow hp.out.ne_zero]
  obtain ⟨d₀, hd₀⟩ := mvPolynomial_support_nonempty hf0
  have hcd0 : c d₀ = 0 := by
    have hcoeff : g.coeff d₀ = 0 := by rw [hg0]; simp
    rw [MvPolynomial.coeff_sum] at hcoeff
    rwa [Finset.sum_eq_single d₀ (fun _ _ hd ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right hd])
      (fun h ↦ (h hd₀).elim), MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff
  exact pow_ne_zero p (MvPolynomial.mem_support_iff.mp hd₀) (by rw [← hc d₀, hcd0, map_zero])

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma ramificationIdx_mul_pow_le [FiniteDimensional K K₀] [FiniteDimensional F E]
    {p : ℕ} {ι κ : Type*} [Fintype ι] [Finite κ] {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    {x' : ι → E} (hx' : ∀ i, x' i ^ p = algebraMap F E (x i))
    (hx'_indep : ValuesRationallyIndependent K₀ x') :
    ramificationIdx K K₀ * p ^ Fintype.card ι ≤ ramificationIdx F E := by
  classical
  have := finite_valueGroup_quotient (K := K) (L := K₀)
  have := finite_valueGroup_quotient (K := F) (L := E)
  have : Fintype (valueGroupQuotient K K₀) := Fintype.ofFinite _
  have : Fintype (valueGroupQuotient F E) := Fintype.ofFinite _
  have hc_ex : ∀ q : valueGroupQuotient K K₀,
      ∃ c : K₀, c ≠ 0 ∧ valuation K₀ c = (q.out : ValueGroupWithZero K₀) := fun q ↦ by
    obtain ⟨c, hc⟩ := valuation_surjective (K := K₀) (q.out : ValueGroupWithZero K₀)
    exact ⟨c, fun h0 ↦ q.out.ne_zero (by simpa [h0] using hc.symm), hc⟩
  choose c hc0 hcval using hc_ex
  let z : valueGroupQuotient K K₀ × (ι → Fin p) → E := fun (q, a) ↦
    algebraMap K₀ E (c q) * ∏ i, x' i ^ (a i : ℕ)
  have hz0 : ∀ p₁, z p₁ ≠ 0 := fun (q, a) ↦ mul_ne_zero
    ((map_ne_zero_iff _ (algebraMap K₀ E).injective).mpr (hc0 q))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hx'_indep.ne_zero i))
  let φ : valueGroupQuotient K K₀ × (ι → Fin p) → valueGroupQuotient F E := fun p₁ ↦
    QuotientGroup.mk (Units.mk0 (valuation E (z p₁)) ((valuation E).ne_zero_iff.mpr (hz0 p₁)))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨q₁, a₁⟩ ⟨q₂, a₂⟩ hφ
    obtain ⟨f, hf⟩ :=
      (valueGroupQuotient_eq_iff (F := F) (E := E) (hz0 (q₁, a₁)) (hz0 (q₂, a₂))).mp hφ
    have hf0 : f ≠ 0 := fun h0 ↦ ((valuation E).ne_zero_iff.mpr (hz0 (q₁, a₁)))
      (by rw [h0, map_zero, map_zero, zero_mul] at hf; exact hf)
    obtain ⟨d, n, _, hvf⟩ := exists_val_eq_mul_zpow_of_mem_adjoin hstd (by rw [hgen]; trivial) hf0
    have hvfE : mapValueGroupWithZero F E (valuation F f) =
        valuation E (algebraMap K₀ E (algebraMap K K₀ d)) *
          ∏ i, valuation E (x' i) ^ ((p : ℤ) * n i) := by
      rw [hvf, map_mul, map_prod, mapValueGroupWithZero_valuation (A := F) (B := E),
        ← IsScalarTower.algebraMap_apply K F E, ← IsScalarTower.algebraMap_apply K K₀ E]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
        rw [map_zpow₀, mapValueGroupWithZero_valuation (A := F) (B := E), ← hx' i,
          map_pow, ← zpow_natCast _ p, ← zpow_mul]
    have hmul : valuation E (algebraMap K₀ E (c q₁)) * ∏ i, valuation E (x' i) ^ (a₁ i : ℤ) =
        valuation E (algebraMap K₀ E (algebraMap K K₀ d * c q₂)) *
          ∏ i, valuation E (x' i) ^ ((p : ℤ) * n i + (a₂ i : ℤ)) := by
      have hvx' (i : ι) : valuation E (x' i) ≠ 0 :=
        (valuation E).ne_zero_iff.mpr (hx'_indep.ne_zero i)
      rw [show valuation E (algebraMap K₀ E (c q₁)) * ∏ i, valuation E (x' i) ^ (a₁ i : ℤ) =
            valuation E (z (q₁, a₁)) by simp only [z, map_mul, map_prod, map_pow, zpow_natCast],
        hf, hvfE, show valuation E (z (q₂, a₂)) = valuation E (algebraMap K₀ E (c q₂)) *
            ∏ i, valuation E (x' i) ^ (a₂ i : ℕ) by simp only [z, map_mul, map_prod, map_pow],
        map_mul, map_mul, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [← zpow_natCast, ← zpow_add₀ (hvx' i)]
    obtain ⟨hn, hvc⟩ := eq_of_val_mul_zpow_eq hx'_indep (hc0 q₁) hmul
    refine Prod.ext ?_ (funext fun i ↦ ?_)
    · have hcos := (valueGroupQuotient_eq_iff (F := K) (E := K₀) (hc0 q₁) (hc0 q₂)).mpr
        ⟨d, by rwa [map_mul, ← mapValueGroupWithZero_valuation] at hvc⟩
      have hq (q : valueGroupQuotient K K₀) :
          (Units.mk0 (valuation K₀ (c q)) ((valuation K₀).ne_zero_iff.mpr (hc0 q)) :
            valueGroupQuotient K K₀) = q := by
        rw [show Units.mk0 (valuation K₀ (c q)) _ = q.out by ext; exact hcval q,
          QuotientGroup.out_eq']
      exact (hq q₁).symm.trans (hcos.trans (hq q₂))
    · have hi : ((a₁ i : ℕ) : ℤ) = (p : ℤ) * n i + ((a₂ i : ℕ) : ℤ) := congrFun hn i
      have h1 : ((a₁ i : ℕ) : ℤ) < p := by exact_mod_cast (a₁ i).isLt
      have h2 : ((a₂ i : ℕ) : ℤ) < p := by exact_mod_cast (a₂ i).isLt
      have h01 : (0 : ℤ) ≤ (a₁ i : ℕ) := Nat.cast_nonneg _
      have h02 : (0 : ℤ) ≤ (a₂ i : ℕ) := Nat.cast_nonneg _
      have hni : n i = 0 := by nlinarith
      rw [hni, mul_zero, zero_add] at hi; exact Fin.ext (Int.ofNat.inj hi)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
  rwa [show Fintype.card (valueGroupQuotient K K₀) = ramificationIdx K K₀ by
      rw [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card],
    show Fintype.card (valueGroupQuotient F E) = ramificationIdx F E by
      rw [ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]] at hcard

/-- Helper for Kuhlmann Theorem 14.10. -/
lemma inertiaDeg_mul_pow_le [FiniteDimensional K K₀] [FiniteDimensional F E]
    {p : ℕ} [hp : Fact p.Prime] {ι κ : Type*} [Finite ι] [Fintype κ] {x : ι → F} {y : κ → F}
    (hstd : IsStandardValuationIndependent K x y)
    (hgen : IntermediateField.adjoin K (Set.range (Sum.elim x y)) = ⊤)
    {y' : κ → E} (hy' : ∀ j, y' j ^ p = algebraMap F E (y j))
    (hy'_one : ∀ j, valuation E (y' j) = 1)
    (hy'_indep : AlgebraicIndependent 𝓀[K₀] (fun j ↦ residueOfValOne (hy'_one j))) :
    inertiaDeg K K₀ * p ^ Fintype.card κ ≤ inertiaDeg F E := by
  classical
  have := finite_residueField_extension (K := K) (L := K₀)
  have := finite_residueField_extension (K := F) (L := E)
  let β := Module.finBasis 𝓀[K] 𝓀[K₀]
  let yBar : κ → 𝓀[F] := fun j ↦ residueOfValOne (hstd.val_eq_one j)
  let yBar' : κ → 𝓀[E] := fun j ↦ residueOfValOne (hy'_one j)
  let w : Fin (Module.finrank 𝓀[K] 𝓀[K₀]) × (κ → Fin p) → 𝓀[E] := fun p₁ ↦
    algebraMap 𝓀[K₀] 𝓀[E] (β p₁.1) * ∏ j, yBar' j ^ (p₁.2 j : ℕ)
  have hli : LinearIndependent 𝓀[F] w := by
    rw [Fintype.linearIndependent_iff]; intro r hr
    have hPQ_ex : ∀ idx, ∃ PQ : MvPolynomial κ 𝓀[K] × MvPolynomial κ 𝓀[K],
        MvPolynomial.aeval yBar PQ.2 ≠ 0 ∧
        r idx = MvPolynomial.aeval yBar PQ.1 / MvPolynomial.aeval yBar PQ.2 := fun idx ↦ by
      by_cases h0 : r idx = 0
      · exact ⟨(0, 1), by simp, by simp [h0]⟩
      · obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (R := 𝒪[F]) (r idx)
        obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff 𝓀[K] yBar (r idx)).mp
          (ha ▸ residue_mem_adjoin_of_mem_adjoin hstd (by rw [hgen]; trivial)
            ((Valuation.mem_integer_iff _ _).mp a.2))
        exact ⟨(P, Q), fun hQ0 ↦ h0 (by rw [hPQ, hQ0, div_zero]), hPQ⟩
    choose PQ hQ0 hPQ using hPQ_ex
    let D : MvPolynomial κ 𝓀[K] := ∏ idx, (PQ idx).2
    have hD0 : MvPolynomial.aeval yBar D ≠ 0 := by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun idx _ ↦ hQ0 idx
    let A : Fin (Module.finrank 𝓀[K] 𝓀[K₀]) × (κ → Fin p) → MvPolynomial κ 𝓀[K] := fun idx ↦
      (PQ idx).1 * ∏ idx' ∈ Finset.univ.erase idx, (PQ idx').2
    have hA_eval (idx) : MvPolynomial.aeval yBar (A idx) = MvPolynomial.aeval yBar D * r idx := by
      simp only [A, D, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ MvPolynomial.aeval yBar (PQ i).2)
        (Finset.mem_univ idx), hPQ idx, mul_right_comm,
        mul_comm (MvPolynomial.aeval yBar (PQ idx).2), div_mul_cancel₀ _ (hQ0 idx)]
    let shift : (κ → Fin p) → (κ →₀ ℕ) → (κ →₀ ℕ) := fun b d ↦
      Finsupp.onFinset Finset.univ (fun j ↦ p * d j + (b j : ℕ)) fun _ _ ↦ Finset.mem_univ _
    have hshift_inj : ∀ b₁ d₁ b₂ d₂, shift b₁ d₁ = shift b₂ d₂ → b₁ = b₂ ∧ d₁ = d₂ := by
      intro b₁ d₁ b₂ d₂ heq
      have hj (j : κ) : p * d₁ j + (b₁ j : ℕ) = p * d₂ j + (b₂ j : ℕ) := by
        simpa [shift] using congrArg (fun f : κ →₀ ℕ ↦ f j) heq
      have hb : b₁ = b₂ := funext fun j ↦ Fin.ext <| by
        have hmod := congrArg (· % p) (hj j)
        rwa [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt (b₁ j).isLt, Nat.mod_eq_of_lt (b₂ j).isLt] at hmod
      subst hb
      exact ⟨rfl, Finsupp.ext fun j ↦
        Nat.eq_of_mul_eq_mul_left hp.out.pos (Nat.add_right_cancel (hj j))⟩
    let H : MvPolynomial κ 𝓀[K₀] :=
      ∑ s : Fin (Module.finrank 𝓀[K] 𝓀[K₀]), ∑ b : κ → Fin p, ∑ d ∈ (A (s, b)).support,
        MvPolynomial.monomial (shift b d) (algebraMap 𝓀[K] 𝓀[K₀] ((A (s, b)).coeff d) * β s)
    have hH0 : H = 0 := hy'_indep.eq_zero_of_aeval_eq_zero H <| by
      have hterm (s : Fin (Module.finrank 𝓀[K] 𝓀[K₀])) (b : κ → Fin p) :
          MvPolynomial.aeval yBar' (∑ d ∈ (A (s, b)).support, MvPolynomial.monomial (shift b d)
            (algebraMap 𝓀[K] 𝓀[K₀] ((A (s, b)).coeff d) * β s)) =
            algebraMap 𝓀[F] 𝓀[E] (MvPolynomial.aeval yBar (A (s, b))) * w (s, b) := by
        rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.aeval_monomial,
          Finsupp.prod_onFinset _ _ _ _ fun _ _ ↦ pow_zero _, map_mul, map_mul, map_prod,
          ← residue_comm (K := K) (K₀ := K₀) (F := F) (E := E),
          show (∏ j, yBar' j ^ (p * d j + (b j : ℕ))) =
              (∏ j, algebraMap 𝓀[F] 𝓀[E] (yBar j) ^ d j) * ∏ j, yBar' j ^ (b j : ℕ) by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ ↦ by
              rw [pow_add, pow_mul, ← residue_pow_eq (hstd.val_eq_one j) (hy'_one j) (hy' j)]]
        simp only [w, map_pow]; ring
      have hH_eval : MvPolynomial.aeval yBar' H =
          ∑ idx, algebraMap 𝓀[F] 𝓀[E] (MvPolynomial.aeval yBar (A idx)) * w idx := by
        rw [Fintype.sum_prod_type, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun b _ ↦ hterm s b
      rw [hH_eval,
        show (∑ idx, algebraMap 𝓀[F] 𝓀[E] (MvPolynomial.aeval yBar (A idx)) * w idx) =
            algebraMap 𝓀[F] 𝓀[E] (MvPolynomial.aeval yBar D) * ∑ idx, r idx • w idx by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx _ ↦ by
            rw [hA_eval idx, map_mul, Algebra.smul_def, mul_assoc], hr, mul_zero]
    rintro ⟨s₀, b₀⟩
    have hA0 : A (s₀, b₀) = 0 := by
      ext d₀
      have hcoeff : H.coeff (shift b₀ d₀) = 0 := by rw [hH0]; simp
      simp only [H, MvPolynomial.coeff_sum] at hcoeff
      have hinner (s : Fin (Module.finrank 𝓀[K] 𝓀[K₀])) :
          (∑ b : κ → Fin p, ∑ d ∈ (A (s, b)).support,
            (MvPolynomial.monomial (shift b d)
              (algebraMap 𝓀[K] 𝓀[K₀] ((A (s, b)).coeff d) * β s)).coeff (shift b₀ d₀)) =
            (A (s, b₀)).coeff d₀ • β s := by
        rw [Finset.sum_eq_single b₀
          (fun _ _ hb ↦ Finset.sum_eq_zero fun _ _ ↦ by
            rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hb (hshift_inj _ _ _ _ h).1])
          (fun h ↦ (h (Finset.mem_univ b₀)).elim)]
        by_cases hd₀ : d₀ ∈ (A (s, b₀)).support
        · rw [Finset.sum_eq_single d₀
            (fun _ _ hd ↦ by
              rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hd (hshift_inj _ _ _ _ h).2])
            (fun h ↦ (h hd₀).elim), MvPolynomial.coeff_monomial, ite_eq_left rfl, Algebra.smul_def]
        · rw [Finset.sum_eq_zero fun d hd ↦ by
            rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ by
              rw [(hshift_inj b₀ d b₀ d₀ h).2] at hd; exact hd₀ hd],
            MvPolynomial.notMem_support_iff.mp hd₀, zero_smul]
      simp_rw [hinner] at hcoeff
      simpa using Fintype.linearIndependent_iff.mp β.linearIndependent _ hcoeff s₀
    exact (mul_eq_zero.mp (by rw [← hA_eval (s₀, b₀), hA0, map_zero])).resolve_left hD0
  simpa [inertiaDeg, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
    hli.fintype_card_le_finrank

end AbstractSteps

end ValuativeRel

end
