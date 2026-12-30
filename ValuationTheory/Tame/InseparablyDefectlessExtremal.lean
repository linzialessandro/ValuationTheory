/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Lemma14_1Complete
public import ValuationTheory.Tame.Extremal
public import ValuationTheory.Tame.DegreePrimeBasis

/-!
# Extremality characterization of inseparably defectless fields (Kuhlmann, §14.2)

Formalizes **Kuhlmann, Theorem 14.2** and **Corollary 14.3**:
* `K` of characteristic `p > 0` is inseparably defectless iff it is `K`-extremal for every
  `p`-polynomial `b - ∑ bᵢ Xᵢ^p` with `b₁, …, bₙ` a `K^p`-basis of a finite `L / K^p`.
* When `vK` is divisible or a `ℤ`-group, `K` is inseparably defectless iff it is `𝒪`-extremal for
  such `p`-polynomials with `b, bᵢ ∈ 𝒪[K]`, `b₁, …, bₙ` a valuation basis of a finite defectless
  `L / K^p`, and each `v(bᵢ)` exceeding every positive element of `v(K^p)`.
* **Corollary 14.3**: every extremal field with divisible or `ℤ`-group value group is inseparably
  defectless.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Theorem 14.2, Corollary 14.3.
-/

@[expose] public section
open ValuativeExtension
open scoped ValuativeRel
universe u
namespace ValuativeRel
variable {K : Type u} [Field K] [ValuativeRel K]

/-- The `p`-polynomial `b - ∑ i, bs i * X i ^ p` in `K[X₀, …, Xₙ₋₁]`
(Kuhlmann, §14.2, (14.3)). -/
noncomputable def pPolynomial (p : ℕ) {n : ℕ} (b : K) (bs : Fin n → K) :
    MvPolynomial (Fin n) K :=
  MvPolynomial.C b - ∑ i : Fin n, MvPolynomial.C (bs i) * MvPolynomial.X i ^ p

omit [ValuativeRel K] in
/-- Evaluation of `pPolynomial p b bs` at `a : Fin n → K`. (Kuhlmann, Theorem 14.2) -/
theorem eval_pPolynomial (p : ℕ) {n : ℕ} (b : K) (bs : Fin n → K) (a : Fin n → K) :
    MvPolynomial.eval a (pPolynomial p b bs) = b - ∑ i : Fin n, bs i * (a i) ^ p := by
  simp [pPolynomial, map_sub, map_sum, map_mul, map_pow]

/-- The value group `(ValueGroupWithZero K)ˣ` is divisible. (Kuhlmann, Theorem 14.2) -/
def IsDivisibleValueGroup (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ γ : (ValueGroupWithZero K)ˣ,
    ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ

/-- The value group `(ValueGroupWithZero K)ˣ` is a `ℤ`-group: it has a greatest element `π < 1`,
and for every `n ≠ 0`, every element has the form `δ ^ n * π ^ r` with `r < n`.
(Kuhlmann, Theorem 14.2) -/
def IsZGroupValueGroup (K : Type u) [Field K] [ValuativeRel K] : Prop :=
  ∃ π : (ValueGroupWithZero K)ˣ, π < 1 ∧
    (∀ γ : (ValueGroupWithZero K)ˣ, γ < 1 → γ ≤ π) ∧
    ∀ n : ℕ, n ≠ 0 → ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ (δ : (ValueGroupWithZero K)ˣ) (r : ℕ), r < n ∧ γ = δ ^ n * π ^ r
section CharP
variable {p : ℕ} [Fact p.Prime] [CharP K p]
omit [ValuativeRel K] in
private theorem isPurelyInseparable_pthPowers_sub (L : IntermediateField (pthPowers K p) K) :
    IsPurelyInseparable (pthPowers K p) L := by
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap (pthPowers K p) L).injective p
  rw [isPurelyInseparable_iff_pow_mem (pthPowers K p) p]
  exact fun x ↦ ⟨1, ⟨(x : K) ^ p, ⟨(x : K), rfl⟩⟩, Subtype.ext (by simp; rfl)⟩
omit [ValuativeRel K] in
private theorem isPurelyInseparable_over_pthPowers_sub
    (L : IntermediateField (pthPowers K p) K) (M : IntermediateField L K) :
    IsPurelyInseparable L M := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (pthPowers K p) L).injective p
  have : ExpChar M p := expChar_of_injective_algebraMap (algebraMap L M).injective p
  rw [isPurelyInseparable_iff_pow_mem L p]
  exact fun x ↦ ⟨1, algebraMap (pthPowers K p) L ⟨(x : K) ^ p, ⟨(x : K), rfl⟩⟩,
    Subtype.ext (by simp; rfl)⟩
omit [ValuativeRel K] in
private theorem exists_sum_mul_pow_eq_of_basis {L : IntermediateField (pthPowers K p) K} {n : ℕ}
    (bs : Module.Basis (Fin n) (pthPowers K p) L) (c : L) :
    ∃ a : Fin n → K, ∑ i, (bs i : K) * (a i) ^ p = (c : K) := by
  refine ⟨fun i ↦ (frobeniusEquivPthPowers (K := K) (p := p)).symm (bs.repr c i), ?_⟩
  have hrepr := congrArg (IntermediateField.val L) (bs.sum_repr c)
  rw [map_sum] at hrepr; change _ = L.val c; rw [← hrepr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfi : ((frobeniusEquivPthPowers (K := K) (p := p)).symm (bs.repr c i)) ^ p =
      (bs.repr c i : K) :=
    congrArg Subtype.val
      ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply (bs.repr c i))
  rw [hfi, mul_comm]; rfl
omit [ValuativeRel K] in
private theorem finrank_adjoin_eq_prime_of_not_mem
    (L : IntermediateField (pthPowers K p) K) {b : K} (hb : b ∉ L) :
    Module.finrank L (IntermediateField.adjoin L ({b} : Set K)) = p := by
  let bp : L := algebraMap (pthPowers K p) L ⟨b ^ p, ⟨b, rfl⟩⟩; have hbp : (bp : K) = b ^ p := rfl
  have haeval : Polynomial.aeval b (Polynomial.X ^ p - Polynomial.C bp) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]; exact sub_eq_zero.mpr hbp.symm
  have hint : IsIntegral L b := ⟨Polynomial.X ^ p - Polynomial.C bp,
    Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, haeval⟩
  have hmap_eq : (Polynomial.X ^ p - Polynomial.C bp).map (algebraMap L K) =
      (Polynomial.X - Polynomial.C b) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      show algebraMap L K bp = b ^ p from hbp, map_pow]
  obtain ⟨k, hkp, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C b).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap L K) (minpoly.dvd L b haeval))
  have hmap_eq' : (minpoly L b).map (algebraMap L K) = (Polynomial.X - Polynomial.C b) ^ k :=
    (Polynomial.eq_of_monic_of_associated ((Polynomial.monic_X_sub_C b).pow k)
      ((minpoly.monic hint).map _) hassoc.symm).symm
  have hdeg : (minpoly L b).natDegree = k := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap L K).injective,
      hmap_eq', Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hk_p : k = p := by
    by_contra hne
    have hcop : Nat.Coprime k p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hdeg ▸ minpoly.natDegree_pos hint) (lt_of_le_of_ne hkp hne))).symm
    have h0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) hmap_eq'
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero
      ((Polynomial.X - Polynomial.C b) ^ k), Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub] at h0
    let c : L := (-1) ^ k * (minpoly L b).coeff 0
    have hc : algebraMap L K c = b ^ k := by
      rw [map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hbez := Nat.gcd_eq_gcd_ab k p; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hval : ((c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p : L) : K) = b := by
      change algebraMap L K (c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p) = b
      rw [map_mul, map_zpow₀, map_zpow₀, hc, show algebraMap L K bp = b ^ p from hbp,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ fun h0 : b = 0 ↦ hb (h0.symm ▸ zero_mem L), ← hbez, zpow_one]
    exact hb (hval ▸ (c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p).2)
  rw [IntermediateField.adjoin.finrank hint, hdeg, hk_p]
private theorem isDefectlessIn_adjoin_step
    (L N : IntermediateField (pthPowers K p) K) [FiniteDimensional (pthPowers K p) L]
    [FiniteDimensional (pthPowers K p) N]
    (hL : letI := pthPowersValuativeRel K p; IsDefectlessIn (pthPowers K p) L)
    {b : K} (hb : b ∉ L)
    (hbest : ∃ c : L, ∀ c' : L, valuation K (b - (c : K)) ≤ valuation K (b - (c' : K)))
    (hMN : ∀ x : K, x ∈ IntermediateField.adjoin L ({b} : Set K) ↔ x ∈ N) :
    letI := pthPowersValuativeRel K p; IsDefectlessIn (pthPowers K p) N := by
  let := pthPowersValuativeRel K p; let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
  let M := IntermediateField.adjoin L ({b} : Set K)
  let : ValuativeRel M := ValuativeRel.comap (algebraMap M K)
  have : ValuativeExtension L M := ⟨fun _ _ ↦ Iff.rfl⟩
  have : ValuativeExtension M K := ValuativeExtension.of_comap _ _
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (pthPowers K p) L).injective p
  have hdeg : Module.finrank L M = p := finrank_adjoin_eq_prime_of_not_mem L hb
  have : FiniteDimensional L M :=
    Module.finite_of_finrank_pos (by rw [hdeg]; exact (Fact.out : p.Prime).pos)
  have : FiniteDimensional (pthPowers K p) M := FiniteDimensional.trans (pthPowers K p) L M
  have : IsPurelyInseparable L M := isPurelyInseparable_over_pthPowers_sub L M
  have : IsPurelyInseparable (pthPowers K p) L := isPurelyInseparable_pthPowers_sub L
  have hzb : (⟨b, IntermediateField.mem_adjoin_simple_self L b⟩ : M) ∉ (algebraMap L M).range :=
    fun ⟨c, hc⟩ ↦ hb (by rw [← show (c : K) = b from congrArg Subtype.val hc]; exact c.2)
  obtain ⟨c, hc⟩ := hbest
  have hdefLM : IsDefectlessIn L M := by
    rw [isDefectlessIn_iff_exists_least_valuation_sub (K := L) (L := M)
      (ringExpChar_residueField_of_charP (K := L)) hdeg hzb]
    refine ⟨c, fun c' ↦ (mapValueGroupWithZero_strictMono (A := M) (B := K)).le_iff_le.mp ?_⟩
    rw [mapValueGroupWithZero_valuation (A := M) (B := K),
      mapValueGroupWithZero_valuation (A := M) (B := K)]; exact hc c'
  have hdefKM : IsDefectlessIn (pthPowers K p) M := IsDefectlessIn.trans (pthPowers K p) L M hL
    fun w ↦ by
      have hw : w = ⟨ValuativeRel.comap (algebraMap L K), ⟨fun _ _ ↦ Iff.rfl⟩⟩ :=
        Subsingleton.elim _ _; subst hw; exact hdefLM
  let e : M ≃ₐ[pthPowers K p] N :=
    { toFun := fun x ↦ ⟨x.1, (hMN x.1).mp x.2⟩, invFun := fun x ↦ ⟨x.1, (hMN x.1).mpr x.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  exact (isDefectlessIn_congr e).mp hdefKM
private theorem isDefectlessOverPthPowers_of_adjoin_step
    (hstep : ∀ (L : IntermediateField (pthPowers K p) K) [FiniteDimensional (pthPowers K p) L],
      (letI := pthPowersValuativeRel K p; IsDefectlessIn (pthPowers K p) L) →
      ∀ b : K, b ∉ L → ∃ c : L, ∀ c' : L,
        valuation K (b - (c : K)) ≤ valuation K (b - (c' : K))) :
    IsDefectlessOverPthPowers (K := K) (p := p) := by
  let := pthPowersValuativeRel K p
  have hfin_adj : ∀ s : Finset K,
      FiniteDimensional (pthPowers K p) (IntermediateField.adjoin (pthPowers K p) (s : Set K)) :=
    fun s ↦ IntermediateField.finiteDimensional_adjoin fun x _ ↦
      ⟨Polynomial.X ^ p - Polynomial.C ⟨x ^ p, ⟨x, rfl⟩⟩,
        Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero, by simp only [
          Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; exact sub_self _⟩
  have hadj : ∀ s : Finset K, haveI := hfin_adj s
      IsDefectlessIn (pthPowers K p) (IntermediateField.adjoin (pthPowers K p) (s : Set K)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      have := hfin_adj ∅; exact (isDefectlessIn_congr (IntermediateField.equivOfEq (by
        simp [IntermediateField.adjoin_empty]))).mpr (isDefectlessIn_bot (pthPowers K p) K)
    | @insert b s _ ih =>
      have := hfin_adj s; have := hfin_adj (insert b s)
      set L := IntermediateField.adjoin (pthPowers K p) (s : Set K)
      set N := IntermediateField.adjoin (pthPowers K p) ((insert b s : Finset K) : Set K)
      have hLN : L ≤ N := IntermediateField.adjoin_le_iff.mpr fun _ hy ↦
        IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy))
      by_cases hb : b ∈ L
      · exact (isDefectlessIn_congr (IntermediateField.equivOfEq (le_antisymm
          (IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hys
            · exact hb
            · exact IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr hys)) hLN))).mpr ih
      · refine isDefectlessIn_adjoin_step L N ih hb (hstep L ih b hb) fun x ↦ ⟨fun hx ↦ ?_,
          fun hx ↦ ?_⟩
        · let N' : IntermediateField L K :=
            { N.toSubfield with algebraMap_mem' := fun y ↦ hLN y.2 }
          have hsub : IntermediateField.adjoin L ({b} : Set K) ≤ N' :=
            IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
              rw [Set.mem_singleton_iff.mp hy]
              exact IntermediateField.subset_adjoin (pthPowers K p)
                ((insert b s : Finset K) : Set K)
                (Finset.mem_coe.mpr (Finset.mem_insert_self b s))
          exact hsub hx
        · let M' : IntermediateField (pthPowers K p) K :=
            { (IntermediateField.adjoin L ({b} : Set K)).toSubfield with
              algebraMap_mem' := fun r ↦ (IntermediateField.adjoin L ({b} : Set K)).algebraMap_mem
                (algebraMap (pthPowers K p) L r) }
          have hsub : N ≤ M' := IntermediateField.adjoin_le_iff.mpr fun y hy ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hEq | hys
            · rw [hEq]; exact IntermediateField.mem_adjoin_simple_self L b
            · exact (IntermediateField.adjoin L ({b} : Set K)).algebraMap_mem
                ⟨y, IntermediateField.subset_adjoin (pthPowers K p) (s : Set K)
                  (Finset.mem_coe.mpr hys)⟩
          exact hsub hx
  intro M _; classical
  let bM := Module.finBasis (pthPowers K p) M
  let s : Finset K := Finset.univ.image fun i ↦ (bM i : K); have := hfin_adj s
  have hM : IntermediateField.adjoin (pthPowers K p) (s : Set K) = M :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (bM i).2)
    fun x hx ↦ by
      have hrepr := congrArg (IntermediateField.val M) (bM.sum_repr ⟨x, hx⟩)
      rw [map_sum] at hrepr; change M.val ⟨x, hx⟩ ∈ _; rw [← hrepr]
      exact sum_mem fun i _ ↦ mul_mem (IntermediateField.algebraMap_mem _ (bM.repr ⟨x, hx⟩ i))
        (IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  exact (isDefectlessIn_congr (IntermediateField.equivOfEq hM)).mp (hadj s)
private theorem isValuationBasis_smul
    {ι : Type*} [Fintype ι] {F E : Type*} [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    {b : ι → E} (hb : IsValuationBasis (K := F) b) (s : ι → F) (hs : ∀ i, s i ≠ 0) :
    IsValuationBasis (K := F) (fun i ↦ s i • b i) := by
  refine ⟨fun i ↦ smul_ne_zero (hs i) (hb.1 i), eq_top_iff.mpr ?_, fun c ↦ ?_⟩
  · rw [← hb.2.1, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    rw [show b i = (s i)⁻¹ • (s i • b i) by rw [inv_smul_smul₀ (hs i)]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [show (∑ i, algebraMap F E (c i) * (s i • b i)) = ∑ i, algebraMap F E (c i * s i) * b i from
      Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, map_mul, mul_assoc],
      hb.2.2 (fun i ↦ c i * s i)]
    exact Finset.sup_congr rfl fun i _ ↦
      congrArg (valuation E) (by dsimp only; rw [Algebra.smul_def, map_mul, mul_assoc])
private theorem mem_integer_of_valuation_sub_le_one
    (L : IntermediateField (pthPowers K p) K) {n : ℕ} (bs : Fin n → L)
    (hbs : letI := pthPowersValuativeRel K p
      letI : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
      haveI : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
      IsValuationBasis (K := pthPowers K p) bs)
    (hsmall : ∀ i (x : K),
      valuation K (x ^ p) < 1 → valuation K (x ^ p) < valuation K (bs i : K))
    (b : 𝒪[K]) (c : Fin n → K)
    (hle : valuation K ((b : K) - ∑ i, (bs i : K) * (c i) ^ p) ≤ 1) :
    ∀ i, c i ∈ 𝒪[K] := by
  let := pthPowersValuativeRel K p; let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
  have : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
  have : ValuativeExtension L K := ValuativeExtension.of_comap _ _
  have hsum_le : valuation K (∑ i, (bs i : K) * (c i) ^ p) ≤ 1 := by
    rw [show ∑ i, (bs i : K) * (c i) ^ p = (b : K) - ((b : K) - ∑ i, (bs i : K) * (c i) ^ p) by
      ring]
    exact ((valuation K).map_sub _ _).trans (max_le ((Valuation.mem_integer_iff _ _).mp b.2) hle)
  intro i; rw [Valuation.mem_integer_iff]; by_contra hnot
  have hgt : 1 < valuation K (c i) := lt_of_not_ge hnot
  have hci0 : c i ≠ 0 := fun h0 ↦ by simp [h0] at hgt
  have hprod_gt : 1 < valuation K ((c i) ^ p * (bs i : K)) := by
    have hmul := mul_lt_mul_of_pos_left (hsmall i (c i)⁻¹ (by
      rw [map_pow, map_inv₀]
      exact pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ hgt) (Fact.out : p.Prime).ne_zero))
      (lt_of_le_of_ne zero_le ((valuation K).ne_zero_iff.mpr (pow_ne_zero p hci0)).symm)
    rwa [← map_mul, ← map_mul, ← mul_pow, mul_inv_cancel₀ hci0, one_pow, map_one] at hmul
  let d : Fin n → pthPowers K p := fun j ↦ ⟨(c j) ^ p, ⟨c j, rfl⟩⟩
  have h := (mapValueGroupWithZero_strictMono (A := L) (B := K)).monotone (show
    valuation L (algebraMap (pthPowers K p) L (d i) * bs i) ≤
      valuation L (∑ j, algebraMap (pthPowers K p) L (d j) * bs j) by
    rw [hbs.2.2 d]; exact Finset.le_sup
      (f := fun j ↦ valuation L (algebraMap (pthPowers K p) L (d j) * bs j)) (Finset.mem_univ i))
  rw [mapValueGroupWithZero_valuation (A := L) (B := K),
    mapValueGroupWithZero_valuation (A := L) (B := K)] at h
  exact (not_le_of_gt hprod_gt) ((show valuation K ((c i) ^ p * (bs i : K)) ≤
    valuation K (∑ j, (bs j : K) * (c j) ^ p) from
    (show ((∑ j, algebraMap (pthPowers K p) L (d j) * bs j : L) : K) =
      ∑ j, (bs j : K) * (c j) ^ p by
      change L.val _ = _; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) ▸ h
    ).trans hsum_le)

/-- **Kuhlmann, Theorem 14.2** (first part): `K` is inseparably defectless iff it is `K`-extremal
for every `p`-polynomial `b - ∑ bᵢ Xᵢ^p` with `b₁, …, bₙ` a `K^p`-basis of a finite `L / K^p`. -/
theorem isInseparablyDefectless_iff_isKExtremal_pPolynomial :
    IsInseparablyDefectless K ↔
      ∀ (L : IntermediateField (pthPowers K p) K) [FiniteDimensional (pthPowers K p) L]
        {n : ℕ} (bs : Module.Basis (Fin n) (pthPowers K p) L) (b : K),
        IsKExtremal (K := K) (pPolynomial p b (fun i ↦ (bs i : K))) := by
  let := pthPowersValuativeRel K p; constructor
  · intro h L _ n bs b
    by_cases hb : b ∈ L
    · obtain ⟨a, ha⟩ := exists_sum_mul_pow_eq_of_basis bs ⟨b, hb⟩
      exact ⟨a, fun _ ↦ by rw [eval_pPolynomial, ha, sub_self, map_zero]; exact zero_le⟩
    · let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
      let M := IntermediateField.adjoin L ({b} : Set K)
      let : ValuativeRel M := ValuativeRel.comap (algebraMap M K)
      have : ValuativeExtension L M := ⟨fun _ _ ↦ Iff.rfl⟩
      have : ValuativeExtension M K := ValuativeExtension.of_comap _ _
      have hdeg : Module.finrank L M = p := finrank_adjoin_eq_prime_of_not_mem L hb
      have : FiniteDimensional L M :=
        Module.finite_of_finrank_pos (by rw [hdeg]; exact (Fact.out : p.Prime).pos)
      have : FiniteDimensional (pthPowers K p) M := FiniteDimensional.trans (pthPowers K p) L M
      let M' : IntermediateField (pthPowers K p) K :=
        { M.toSubfield with algebraMap_mem' := fun c ↦ M.algebraMap_mem (algebraMap _ L c) }
      let eM : M ≃ₐ[pthPowers K p] M' :=
        { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl,
          right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
          commutes' := fun _ ↦ rfl }
      have : FiniteDimensional (pthPowers K p) M' := eM.toLinearEquiv.finiteDimensional
      have hdefLM : IsDefectlessIn L M := IsDefectlessIn.tower_top (pthPowers K p) L M
        ((isDefectlessIn_congr eM).mpr (((isInseparablyDefectless_iff_isDefectlessOverPthPowers
          (K := K) (p := p)).mp h) M'))
        ⟨ValuativeRel.comap (algebraMap L K), ⟨fun _ _ ↦ Iff.rfl⟩⟩
      have : CharP L p := charP_of_injective_algebraMap (algebraMap (pthPowers K p) L).injective p
      have : IsPurelyInseparable L M := isPurelyInseparable_over_pthPowers_sub L M
      have hzb : (⟨b, IntermediateField.mem_adjoin_simple_self L b⟩ : M) ∉
          (algebraMap L M).range :=
        fun ⟨c, hc⟩ ↦ hb (by rw [← show (c : K) = b from congrArg Subtype.val hc]; exact c.2)
      obtain ⟨c, hc⟩ := (isDefectlessIn_iff_exists_least_valuation_sub (K := L) (L := M)
        (ringExpChar_residueField_of_charP (K := L)) hdeg hzb).mp hdefLM
      obtain ⟨a, ha⟩ := exists_sum_mul_pow_eq_of_basis bs c
      refine ⟨a, fun a' ↦ ?_⟩
      let c' : L := ∑ i, (⟨(a' i) ^ p, ⟨a' i, rfl⟩⟩ : pthPowers K p) • bs i
      rw [eval_pPolynomial, eval_pPolynomial, ha, show ∑ i, (bs i : K) * (a' i) ^ p = (c' : K) by
        change _ = L.val _; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      have hle := (mapValueGroupWithZero_strictMono (A := M) (B := K)).monotone (hc c')
      rwa [mapValueGroupWithZero_valuation (A := M) (B := K),
        mapValueGroupWithZero_valuation (A := M) (B := K)] at hle
  · intro hext
    rw [isInseparablyDefectless_iff_isDefectlessOverPthPowers (K := K) (p := p)]
    refine isDefectlessOverPthPowers_of_adjoin_step fun L _ _ b _ ↦ ?_
    let bs := Module.finBasis (pthPowers K p) L; obtain ⟨a, ha⟩ := hext L bs b
    let c : L := ∑ i, (⟨(a i) ^ p, ⟨a i, rfl⟩⟩ : pthPowers K p) • bs i
    have hc_eq : ∑ i, (bs i : K) * (a i) ^ p = (c : K) := by
      change _ = L.val _; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact ⟨c, fun c' ↦ by
      obtain ⟨a', ha'⟩ := exists_sum_mul_pow_eq_of_basis bs c'
      simpa [eval_pPolynomial, ha', hc_eq] using ha a'⟩
private theorem exists_scaled_valuationBasis
    (hvg : IsDivisibleValueGroup K ∨ IsZGroupValueGroup K)
    (L : IntermediateField (pthPowers K p) K) {n : ℕ} (bs0 : Fin n → L)
    (hbs0 : letI := pthPowersValuativeRel K p
      letI : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
      haveI : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
      IsValuationBasis (K := pthPowers K p) bs0) :
    letI := pthPowersValuativeRel K p
    letI : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
    haveI : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
    ∃ bs : Fin n → L, IsValuationBasis (K := pthPowers K p) bs ∧ (∀ i, (bs i : K) ∈ 𝒪[K]) ∧
      ∀ i (x : K), valuation K (x ^ p) < 1 → valuation K (x ^ p) < valuation K (bs i : K) := by
  let := pthPowersValuativeRel K p; let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
  have : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
  have hscale : ∀ i, ∃ sc : pthPowers K p, sc ≠ 0 ∧ ((sc • bs0 i : L) : K) ∈ 𝒪[K] ∧
      ∀ x : K, valuation K (x ^ p) < 1 →
        valuation K (x ^ p) < valuation K ((sc • bs0 i : L) : K) := by
    intro i
    let γ : (ValueGroupWithZero K)ˣ := Units.mk0 (valuation K (bs0 i : K))
      ((valuation K).ne_zero_iff.mpr (fun h0 ↦ hbs0.1 i (Subtype.ext h0)))
    rcases hvg with hdiv | ⟨π, hπlt, hπmax, hπrep⟩
    · obtain ⟨δ, hδ⟩ := hdiv p (Fact.out : p.Prime).ne_zero γ
      obtain ⟨d, hd⟩ := valuation_surjective (K := K) (δ : ValueGroupWithZero K)
      have hval : valuation K ((d⁻¹) ^ p * (bs0 i : K)) = 1 := by
        rw [map_mul, map_pow, map_inv₀, hd, inv_pow,
          show valuation K (bs0 i : K) = (δ : ValueGroupWithZero K) ^ p by
            rw [← Units.val_pow_eq_pow_val, hδ]; rfl, inv_mul_cancel₀ (pow_ne_zero p δ.ne_zero)]
      refine ⟨⟨(d⁻¹) ^ p, ⟨d⁻¹, rfl⟩⟩, Subtype.coe_ne_coe.mp (pow_ne_zero p (inv_ne_zero fun h0 ↦
        δ.ne_zero (by rw [← hd, h0, map_zero]))), (Valuation.mem_integer_iff _ _).mpr hval.le,
        fun x hx ↦ ?_⟩
      change valuation K (x ^ p) < valuation K ((d⁻¹) ^ p * (bs0 i : K)); rwa [hval]
    · obtain ⟨δ, r, hrlt, hγeq⟩ := hπrep p (Fact.out : p.Prime).ne_zero γ
      obtain ⟨d, hd⟩ := valuation_surjective (K := K) (δ : ValueGroupWithZero K)
      have hval : valuation K ((d⁻¹) ^ p * (bs0 i : K)) = (π : ValueGroupWithZero K) ^ r := by
        rw [map_mul, map_pow, map_inv₀, hd, inv_pow,
          show valuation K (bs0 i : K) =
            (δ : ValueGroupWithZero K) ^ p * (π : ValueGroupWithZero K) ^ r by
            rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← hγeq]
            rfl, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p δ.ne_zero), one_mul]
      have hπlt_coe : (π : ValueGroupWithZero K) < 1 := Units.val_lt_val.mpr hπlt
      have hπpos : (0 : ValueGroupWithZero K) < π := lt_of_le_of_ne zero_le π.ne_zero.symm
      refine ⟨⟨(d⁻¹) ^ p, ⟨d⁻¹, rfl⟩⟩, Subtype.coe_ne_coe.mp (pow_ne_zero p (inv_ne_zero fun h0 ↦
        δ.ne_zero (by rw [← hd, h0, map_zero]))),
        (Valuation.mem_integer_iff _ _).mpr (hval.le.trans (pow_le_one₀ zero_le hπlt_coe.le)),
        fun x hx ↦ ?_⟩
      change valuation K (x ^ p) < valuation K ((d⁻¹) ^ p * (bs0 i : K)); rw [hval]
      by_cases hx0 : x = 0
      · simp [hx0, zero_pow (Fact.out : p.Prime).ne_zero, pow_pos hπpos]
      · let ξ := Units.mk0 (valuation K x) ((valuation K).ne_zero_iff.mpr hx0)
        have hξlt : ξ < 1 := lt_of_not_ge fun hge ↦
          (not_le_of_gt hx) (by rw [map_pow]; exact one_le_pow₀ (Units.val_le_val.mpr hge))
        have hle : valuation K (x ^ p) ≤ (π : ValueGroupWithZero K) ^ p := by
          rw [map_pow]; exact pow_le_pow_left₀ zero_le (Units.val_le_val.mpr (hπmax ξ hξlt)) p
        exact lt_of_le_of_lt hle (by
          rw [(Nat.add_sub_of_le hrlt.le).symm, pow_add]
          simpa using mul_lt_mul_of_pos_left
            (pow_lt_one₀ zero_le hπlt_coe (by omega)) (pow_pos hπpos r))
  choose sc hsc0 hscO hsc_small using hscale
  exact ⟨fun i ↦ sc i • bs0 i, isValuationBasis_smul hbs0 sc hsc0, hscO, hsc_small⟩

/-- **Kuhlmann, Theorem 14.2** (second part): when the value group of `K` is divisible or a
`ℤ`-group, `K` is inseparably defectless iff it is `𝒪`-extremal for every `p`-polynomial
`b - ∑ bᵢ Xᵢ^p` with `b, bᵢ ∈ 𝒪[K]`, `b₁, …, bₙ` a valuation basis of a finite defectless
`L / K^p`, and each `valuation K bᵢ` strictly greater than every `valuation K (x ^ p) < 1`. -/
theorem isInseparablyDefectless_iff_isOExtremal_pPolynomial
    (hvg : IsDivisibleValueGroup K ∨ IsZGroupValueGroup K) :
    letI := pthPowersValuativeRel K p
    IsInseparablyDefectless K ↔
      ∀ (L : IntermediateField (pthPowers K p) K) [FiniteDimensional (pthPowers K p) L],
        letI : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
        haveI : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
        IsDefectlessIn (pthPowers K p) L →
        ∀ {n : ℕ} (bs : Fin n → L),
          IsValuationBasis (K := pthPowers K p) bs →
          (∀ i, (bs i : K) ∈ 𝒪[K]) →
          (∀ i (x : K),
            valuation K (x ^ p) < 1 → valuation K (x ^ p) < valuation K (bs i : K)) →
          ∀ b : 𝒪[K], IsOExtremal (K := K) (pPolynomial p (b : K) (fun i ↦ (bs i : K))) := by
  let := pthPowersValuativeRel K p; constructor
  · intro h L _ _ n bs hbs _ hsmall b
    let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
    have : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
    let bsB := Module.Basis.mk (linearIndependent_of_isValuationBasis hbs) (eq_top_iff.mp hbs.2.1)
    obtain ⟨a, ha⟩ := (isInseparablyDefectless_iff_isKExtremal_pPolynomial
      (K := K) (p := p)).mp h L bsB (b : K)
    have ha' : ∀ a' : Fin n → K,
        valuation K (MvPolynomial.eval a (pPolynomial p (b : K) fun i ↦ (bs i : K))) ≤
        valuation K (MvPolynomial.eval a' (pPolynomial p (b : K) fun i ↦ (bs i : K))) :=
      fun a' ↦ by simpa only [bsB, Module.Basis.mk_apply] using ha a'
    have hle0 : valuation K ((b : K) - ∑ i, (bs i : K) * (a i) ^ p) ≤ valuation K (b : K) := by
      have h0 := ha' 0; rw [eval_pPolynomial, eval_pPolynomial] at h0
      simpa [zero_pow (Fact.out : p.Prime).ne_zero] using h0
    have haO := mem_integer_of_valuation_sub_le_one L bs hbs hsmall b a
      (hle0.trans ((Valuation.mem_integer_iff _ _).mp b.2))
    exact ⟨fun i ↦ ⟨a i, haO i⟩, fun a' ↦ ha' (fun i ↦ (a' i : K))⟩
  · intro hext
    rw [isInseparablyDefectless_iff_isDefectlessOverPthPowers (K := K) (p := p)]
    refine isDefectlessOverPthPowers_of_adjoin_step fun L _ hdefL b _ ↦ ?_
    classical
    let u : pthPowers K p := if valuation K b ≤ 1 then 1 else ⟨(b⁻¹) ^ p, ⟨b⁻¹, rfl⟩⟩
    have hu0 : (u : K) ≠ 0 := by
      dsimp only [u]; split_ifs with hle
      · exact one_ne_zero
      · exact pow_ne_zero p (inv_ne_zero fun h0 ↦ hle (by rw [h0, map_zero]; exact zero_le))
    let b' : K := (u : K) * b
    have hb'O : valuation K b' ≤ 1 := by
      by_cases hle : valuation K b ≤ 1
      · simp [b', u, hle]
      · have hgt : 1 < valuation K b := lt_of_not_ge hle
        simp only [b', u, hle, ↓reduceIte, map_mul, map_pow, map_inv₀]
        rw [(Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm, pow_succ, mul_assoc,
          inv_mul_cancel₀ (ne_of_gt (lt_trans zero_lt_one hgt)), mul_one]
        exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ hgt.le)
    let : ValuativeRel L := ValuativeRel.comap (algebraMap L K)
    have : ValuativeExtension (pthPowers K p) L := ⟨fun _ _ ↦ Iff.rfl⟩
    have : IsPurelyInseparable (pthPowers K p) L := isPurelyInseparable_pthPowers_sub L
    obtain ⟨bs0, hbs0⟩ := exists_isValuationBasis_of_isDefectlessIn (K := pthPowers K p) hdefL
    obtain ⟨bs, hbs, hscO, hsc_small⟩ := exists_scaled_valuationBasis hvg L bs0 hbs0
    let bsB := Module.Basis.mk (linearIndependent_of_isValuationBasis hbs) (eq_top_iff.mp hbs.2.1)
    let b'O : 𝒪[K] := ⟨b', (Valuation.mem_integer_iff _ _).mpr hb'O⟩
    obtain ⟨a, ha⟩ := hext L hdefL bs hbs hscO hsc_small b'O
    let c' : L := ∑ i, (⟨(a i : K) ^ p, ⟨(a i : K), rfl⟩⟩ : pthPowers K p) • bs i
    have hc'_eq : ∑ i, (bs i : K) * (a i : K) ^ p = (c' : K) := by
      change _ = L.val _; rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hle0 : valuation K (b' - (c' : K)) ≤ valuation K b' := by
      have h0 := ha 0; rw [eval_pPolynomial, eval_pPolynomial] at h0
      simpa [hc'_eq, zero_pow (Fact.out : p.Prime).ne_zero] using h0
    have hbest' : ∀ x : L, valuation K (b' - (c' : K)) ≤ valuation K (b' - (x : K)) := fun x ↦ by
      obtain ⟨d, hd⟩ := exists_sum_mul_pow_eq_of_basis bsB x
      simp only [bsB, Module.Basis.mk_apply] at hd
      by_cases hle : valuation K (b' - (x : K)) ≤ 1
      · have hdO := mem_integer_of_valuation_sub_le_one L bs hbs hsc_small b'O d (by rwa [hd])
        simpa [eval_pPolynomial, hc'_eq, hd] using ha (fun i ↦ ⟨d i, hdO i⟩)
      · exact (hle0.trans hb'O).trans (le_of_not_ge hle)
    refine ⟨u⁻¹ • c', fun x ↦ ?_⟩
    have hmul := hbest' (u • x)
    rw [show b' - (c' : K) = (u : K) * (b - ((u⁻¹ • c' : L) : K)) by
        change (u : K) * b - (c' : K) = (u : K) * (b - (u : K)⁻¹ * (c' : K)); field_simp [hu0],
      show b' - ((u • x : L) : K) = (u : K) * (b - (x : K)) by
        change (u : K) * b - (u : K) * (x : K) = (u : K) * (b - (x : K)); ring,
      map_mul, map_mul] at hmul
    exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne zero_le
      ((valuation K).ne_zero_iff.mpr hu0).symm)).mp hmul

/-- **Kuhlmann, Corollary 14.3**: every extremal valued field of positive characteristic whose
value group is divisible or a `ℤ`-group is inseparably defectless. -/
theorem IsExtremal.isInseparablyDefectless {p : ℕ} [Fact p.Prime] [CharP K p]
    (hext : IsExtremal K) (hvg : IsDivisibleValueGroup K ∨ IsZGroupValueGroup K) :
    IsInseparablyDefectless K :=
  (isInseparablyDefectless_iff_isOExtremal_pPolynomial (K := K) (p := p) hvg).mpr
    (fun _ _ _ _ _ _ _ _ _ ↦ hext _ _)
end CharP
end ValuativeRel
