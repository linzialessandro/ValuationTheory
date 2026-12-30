/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Corollary14_11PBasis
public import ValuationTheory.Tame.FiniteInseparability
public import ValuationTheory.Henselian.Immediate

/-!
# Degree of inseparability and valuation `p`-basis for `𝔽_p(t)` and its henselization

This file formalizes the degree of inseparability `[K : K^p] = p` and valuation `p`-basis
`1, t, …, t^{p-1}` clauses of **Kuhlmann, §14.2, Corollary 14.11** for `(𝔽_p(t), v_t)` and
its henselization `(𝔽_p(t), v_t)^h`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.11; §24, Lemma 24.32.
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-! ### General valuation `p`-basis helpers -/

/-- A spanning `p`-tuple of nonzero elements whose `K^p`-multiples have pairwise distinct
valuations is a valuation `p`-basis of `K` (Kuhlmann, §14.2). -/
theorem isValuationPBasis_of_span_of_distinct_val
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {b : Fin p → K} (hb_ne : ∀ i, b i ≠ 0)
    (hspan : Submodule.span (pthPowers K p) (Set.range b) = ⊤)
    (hdist : ∀ i j : Fin p, ∀ c d : pthPowers K p, c ≠ 0 → d ≠ 0 →
      valuation K ((c : K) * b i) = valuation K ((d : K) * b j) → i = j) :
    IsValuationPBasis (K := K) (p := p) b := by
  classical
  let := pthPowersValuativeRel K p
  have := valuativeExtension_pthPowers (K := K) (p := p)
  refine ⟨hb_ne, hspan, fun c ↦ ?_⟩
  set s : Finset (Fin p) := Finset.univ.filter fun i ↦ c i ≠ 0
  by_cases hs : s.Nonempty
  · let g : Fin p → K := fun i ↦ algebraMap (pthPowers K p) K (c i) * b i
    let f : Fin p → ValueGroupWithZero K := fun i ↦ valuation K (g i)
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image s f hs
    have hc0 : c i0 ≠ 0 := (Finset.mem_filter.mp hi0).2
    have hg0 : g i0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff _ (algebraMap (pthPowers K p) K).injective).mpr hc0) (hb_ne i0)
    have hpos : 0 < f i0 := lt_of_le_of_ne zero_le ((valuation K).ne_zero_iff.mpr hg0).symm
    have hlt : ∀ j : Fin p, j ≠ i0 → f j < f i0 := by
      intro j hj
      by_cases hcj : c j = 0
      · simpa [f, g, hcj] using hpos
      · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩
        refine lt_of_le_of_ne (hmax j hjs) fun heq ↦ hj ?_
        exact hdist j i0 (c j) (c i0) hcj hc0 heq
    have hle : ∀ j : Fin p, f j ≤ f i0 :=
      fun j ↦ (eq_or_ne j i0).elim (fun h ↦ h ▸ le_rfl) fun hj ↦ (hlt j hj).le
    have hsup : Finset.univ.sup f = f i0 :=
      le_antisymm (Finset.sup_le fun j _ ↦ hle j) (Finset.le_sup (Finset.mem_univ i0))
    have hsum_lt : ∀ t : Finset (Fin p), (∀ j ∈ t, f j < f i0) →
        valuation K (∑ j ∈ t, g j) < f i0 := fun t ↦ by
      refine Finset.induction_on t (fun _ ↦ by simpa using hpos) fun a t ha ih ht ↦ ?_
      rw [Finset.sum_insert ha]
      exact lt_of_le_of_lt ((valuation K).map_add _ _) (max_lt
        (ht a (Finset.mem_insert_self a t)) (ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)))
    have hrest : valuation K (∑ j ∈ Finset.univ.erase i0, g j) < f i0 :=
      hsum_lt _ fun j hj ↦ hlt j (Finset.ne_of_mem_erase hj)
    have hval_sum : valuation K (∑ i, g i) = f i0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      refine le_antisymm (((valuation K).map_add _ _).trans (max_le le_rfl hrest.le)) ?_
      by_contra hnot
      have hlt' : valuation K (g i0 + ∑ j ∈ Finset.univ.erase i0, g j) < f i0 :=
        lt_of_not_ge hnot
      have h1 := (valuation K).map_add (g i0 + ∑ j ∈ Finset.univ.erase i0, g j)
        (-(∑ j ∈ Finset.univ.erase i0, g j))
      rw [add_neg_cancel_right, (valuation K).map_neg] at h1
      exact (not_lt_of_ge h1) (max_lt hlt' hrest)
    exact hval_sum.trans hsup.symm
  · have h0 : ∀ i, c i = 0 := fun i ↦
      by_contra fun hi ↦ hs ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hsum0 : ∑ i, algebraMap (pthPowers K p) K (c i) * b i = 0 := by simp [h0]
    rw [hsum0, map_zero]
    exact le_antisymm zero_le (Finset.sup_le fun i _ ↦ by simp [h0])

/-- A valued field with a valuation `p`-basis of length `p` has degree of inseparability `p`
(Kuhlmann, §14.2). -/
theorem finrank_pthPowers_eq_of_isValuationPBasis
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {b : Fin p → K} (hb : IsValuationPBasis (K := K) (p := p) b) :
    Module.finrank (pthPowers K p) K = p := by
  let := pthPowersValuativeRel K p
  have := valuativeExtension_pthPowers (K := K) (p := p)
  simpa using Module.finrank_eq_card_basis
    (Module.Basis.mk (linearIndependent_of_isValuationBasis hb) (eq_top_iff.mp hb.2.1))

/-- A valued field with a valuation `p`-basis of length `p` has finite degree of inseparability
(Kuhlmann, §14.2). -/
theorem finiteDimensional_pthPowers_of_isValuationPBasis
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {b : Fin p → K} (hb : IsValuationPBasis (K := K) (p := p) b) :
    FiniteDimensional (pthPowers K p) K :=
  Module.finite_of_finrank_pos
    (by rw [finrank_pthPowers_eq_of_isValuationPBasis hb]; exact (Fact.out : p.Prime).pos)

/-! ### Lemma 24.32 spanning helper for separable extensions -/

/-- **Kuhlmann, Lemma 24.32** (spanning over separable extensions): if `b` spans `K` over `K^p`
and `L / K` is separable, then the image of `b` spans `L` over `L^p`. -/
theorem span_pthPowers_of_isSeparable
    {K L : Type u} [Field K] [Field L] [Algebra K L]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p] [Algebra.IsSeparable K L]
    {b : Fin p → K} (hspan : Submodule.span (pthPowers K p) (Set.range b) = ⊤) :
    Submodule.span (pthPowers L p) (Set.range fun i ↦ algebraMap K L (b i)) = ⊤ := by
  let S : Submodule (pthPowers L p) L :=
    Submodule.span (pthPowers L p) (Set.range fun i ↦ algebraMap K L (b i))
  have hK_mem : ∀ k : K, algebraMap K L k ∈ S := by
    intro k
    refine Submodule.span_induction (p := fun x _ ↦ algebraMap K L x ∈ S)
      (mem := ?_) (zero := ?_) (add := ?_) (smul := ?_) (hspan ▸ Submodule.mem_top)
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · rw [map_zero]; exact S.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.add_mem hx hy
    · intro c x _ hx
      obtain ⟨y, hy⟩ := mem_pthPowers.mp c.2
      let cL : pthPowers L p :=
        ⟨algebraMap K L (c : K), mem_pthPowers.mpr ⟨algebraMap K L y, by rw [← map_pow, hy]⟩⟩
      change algebraMap K L ((c : K) * x) ∈ S
      rw [map_mul]; exact S.smul_mem cL hx
  have h1 : (1 : L) ∈ S := map_one (algebraMap K L) ▸ hK_mem 1
  have hmul_gen : ∀ (i : Fin p) {y : L}, y ∈ S → algebraMap K L (b i) * y ∈ S := by
    intro i y hy
    refine Submodule.span_induction (p := fun z _ ↦ algebraMap K L (b i) * z ∈ S)
      (mem := ?_) (zero := ?_) (add := ?_) (smul := ?_) hy
    · rintro _ ⟨j, rfl⟩; rw [← map_mul]; exact hK_mem (b i * b j)
    · rw [mul_zero]; exact S.zero_mem
    · intro z1 z2 _ _ hz1 hz2; rw [mul_add]; exact S.add_mem hz1 hz2
    · intro c z _ hz; rw [mul_smul_comm]; exact S.smul_mem c hz
  have hmul : ∀ {x y : L}, x ∈ S → y ∈ S → x * y ∈ S := by
    intro x y hx hy
    refine Submodule.span_induction (p := fun z _ ↦ z * y ∈ S)
      (mem := ?_) (zero := ?_) (add := ?_) (smul := ?_) hx
    · rintro _ ⟨i, rfl⟩; exact hmul_gen i hy
    · rw [zero_mul]; exact S.zero_mem
    · intro z1 z2 _ _ hz1 hz2; rw [add_mul]; exact S.add_mem hz1 hz2
    · intro c z _ hz; rw [smul_mul_assoc]; exact S.smul_mem c hz
  have hpow : ∀ {x : L}, x ∈ S → ∀ n : ℕ, x ^ n ∈ S := by
    intro x hx n; induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hmul ih hx
  let E : IntermediateField (pthPowers L p) L :=
    { carrier := S
      mul_mem' := fun hx hy ↦ hmul hx hy
      one_mem' := h1
      add_mem' := fun hx hy ↦ S.add_mem hx hy
      zero_mem' := S.zero_mem
      algebraMap_mem' := fun c ↦ by
        have := S.smul_mem c h1
        simpa [Algebra.smul_def] using this
      inv_mem' := by
        intro x hx
        by_cases hx0 : x = 0
        · simp [hx0, S.zero_mem]
        · let c : pthPowers L p := ⟨(x⁻¹) ^ p, mem_pthPowers.mpr ⟨x⁻¹, rfl⟩⟩
          have hinv : (x⁻¹) ^ p * x ^ (p - 1) = x⁻¹ := by
            have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
            calc (x⁻¹) ^ p * x ^ (p - 1)
                = (x⁻¹) ^ (p - 1 + 1) * x ^ (p - 1) := by rw [hp1]
              _ = x⁻¹ * ((x⁻¹) ^ (p - 1) * x ^ (p - 1)) := by rw [pow_succ', mul_assoc]
              _ = x⁻¹ := by rw [← mul_pow, inv_mul_cancel₀ hx0, one_pow, mul_one]
          have hsmul : c • x ^ (p - 1) ∈ S := S.smul_mem c (hpow hx (p - 1))
          change (x⁻¹) ^ p * x ^ (p - 1) ∈ S at hsmul
          rwa [hinv] at hsmul }
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  change x ∈ E
  let fKE : K →+* E :=
    { toFun := fun k ↦ ⟨algebraMap K L k, hK_mem k⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  let q : Polynomial E := (minpoly K x).map fKE
  have hsepK : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  have hq_sep : q.Separable := hsepK.map
  have hq_aeval : Polynomial.aeval x q = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap E L).comp fKE = algebraMap K L := RingHom.ext fun _ ↦ rfl
    rw [hcomp, ← Polynomial.aeval_def]; exact minpoly.aeval K x
  have hdvd_q : minpoly E x ∣ q := minpoly.dvd E x hq_aeval
  have hsepE : (minpoly E x).Separable := by
    obtain ⟨h, hh⟩ := hdvd_q
    obtain ⟨a, b, hab⟩ := hq_sep
    refine ⟨a * h + b * Polynomial.derivative h, b * h, ?_⟩
    rw [← hab, hh, Polynomial.derivative_mul]; ring
  let cx : E := ⟨x ^ p, E.algebraMap_mem ⟨x ^ p, mem_pthPowers.mpr ⟨x, rfl⟩⟩⟩
  let P : Polynomial E := Polynomial.X ^ p - Polynomial.C cx
  have hP_aeval : Polynomial.aeval x P = 0 := by
    simp only [P, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_self (x ^ p)
  have hint : IsIntegral E x :=
    ⟨P, Polynomial.monic_X_pow_sub_C cx (Fact.out : p.Prime).ne_zero, hP_aeval⟩
  have hdvd_P : minpoly E x ∣ P := minpoly.dvd E x hP_aeval
  have : CharP (Polynomial L) p :=
    charP_of_injective_algebraMap (Polynomial.C_injective : Function.Injective (algebraMap L _)) p
  have hPmap : P.map (algebraMap E L) = (Polynomial.X - Polynomial.C x) ^ p := by
    have hadd : (Polynomial.X - Polynomial.C x) ^ p + (Polynomial.C x) ^ p =
        Polynomial.X ^ p := by rw [← add_pow_char, sub_add_cancel]
    have hsub : Polynomial.X ^ p - (Polynomial.C x) ^ p =
        (Polynomial.X - Polynomial.C x) ^ p := sub_eq_of_eq_add hadd.symm
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    change Polynomial.X ^ p - Polynomial.C (x ^ p) = (Polynomial.X - Polynomial.C x) ^ p
    rw [Polynomial.C_pow]; exact hsub
  let g : Polynomial L := (minpoly E x).map (algebraMap E L)
  have hdvdL : g ∣ (Polynomial.X - Polynomial.C x) ^ p :=
    hPmap ▸ Polynomial.map_dvd (algebraMap E L) hdvd_P
  have hprime : Prime (Polynomial.X - Polynomial.C x) := (Polynomial.irreducible_X_sub_C x).prime
  obtain ⟨k, _, u, hu⟩ := (dvd_prime_pow hprime p).mp hdvdL
  have hu_deg : ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L).natDegree = 0 := by
    have hmul_deg := Polynomial.natDegree_mul (u⁻¹ : (Polynomial L)ˣ).ne_zero u.ne_zero
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Polynomial.natDegree_one] at hmul_deg
    omega
  have hu' : g =
      (Polynomial.X - Polynomial.C x) ^ k * ((u⁻¹ : (Polynomial L)ˣ) : Polynomial L) := by
    rw [← hu, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hpow_ne : (Polynomial.X - Polynomial.C x) ^ k ≠ 0 :=
    ((Polynomial.monic_X_sub_C x).pow k).ne_zero
  have hg_deg : g.natDegree = k := by
    rw [hu', Polynomial.natDegree_mul hpow_ne u⁻¹.ne_zero, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, mul_one, hu_deg, add_zero]
  have hm_deg_eq : g.natDegree = (minpoly E x).natDegree :=
    Polynomial.natDegree_map_eq_of_injective (algebraMap E L).injective _
  have hk_pos : 0 < k := by have := minpoly.natDegree_pos hint; omega
  have hk_lt : k < 2 := by
    by_contra hk2
    have hk_eq : k = 2 + (k - 2) := by omega
    let r : Polynomial L := (Polynomial.X - Polynomial.C x) ^ (k - 2) * (u⁻¹ : (Polynomial L)ˣ).val
    have hg_fac : g = (Polynomial.X - Polynomial.C x) ^ 2 * r := by
      rw [hu', hk_eq, pow_add, mul_assoc]
    obtain ⟨a, b, hab⟩ := (hsepE.map : g.Separable)
    have hg_eval : g.eval x = 0 := by simp [hg_fac]
    have hdg_eval : (Polynomial.derivative g).eval x = 0 := by
      rw [hg_fac, sq, mul_assoc, Polynomial.derivative_mul]; simp
    change a * g + b * Polynomial.derivative g = 1 at hab
    have heval := congrArg (Polynomial.eval x) hab
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      hg_eval, hdg_eval] at heval
    simp at heval
  have hm_deg : (minpoly E x).natDegree = 1 := by omega
  have hm_eq : minpoly E x = Polynomial.X + Polynomial.C ((minpoly E x).coeff 0) := by
    ext n; match n with
    | 0 => simp
    | 1 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
        add_zero, OneMemClass.coe_one, OneMemClass.coe_eq_one];
      rw [← hm_deg, ← Polynomial.leadingCoeff, (minpoly.monic hint).leadingCoeff]
    | n + 2 =>
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (minpoly E x).natDegree < n + 2),
        Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1)]
  have hx0 : x + algebraMap E L ((minpoly E x).coeff 0) = 0 := by
    have h1 := minpoly.aeval E x
    rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h1; exact h1
  have hx_eq : x = algebraMap E L (-((minpoly E x).coeff 0)) := by
    rw [map_neg]; exact eq_neg_of_add_eq_zero_left hx0
  rw [hx_eq]; exact (-((minpoly E x).coeff 0)).2

/-! ### Kuhlmann, §14.2, Corollary 14.11 for `(𝔽_p(t), v_t)` -/

private theorem eq_of_valuation_pthPower_mul_ratFuncPBasis_eq (p : ℕ) [Fact p.Prime]
    {i j : Fin p} {a b : RatFunc (ZMod p)} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : letI := ratFuncValuativeRel (ZMod p)
      valuation (RatFunc (ZMod p)) (a ^ p * ratFuncPBasis (ZMod p) i) =
        valuation (RatFunc (ZMod p)) (b ^ p * ratFuncPBasis (ZMod p) j)) :
    i = j := by
  let := ratFuncValuativeRel (ZMod p)
  have := ratFuncValuation_compatible (ZMod p)
  have hle : (a ^ p * ratFuncPBasis (ZMod p) i) ≤ᵥ (b ^ p * ratFuncPBasis (ZMod p) j) :=
    (Valuation.vle_iff_le (v := valuation (RatFunc (ZMod p)))).mpr h.le
  have hge : (b ^ p * ratFuncPBasis (ZMod p) j) ≤ᵥ (a ^ p * ratFuncPBasis (ZMod p) i) :=
    (Valuation.vle_iff_le (v := valuation (RatFunc (ZMod p)))).mpr h.ge
  have hval :
      (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰) (a ^ p * ratFuncPBasis (ZMod p) i) =
        (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰) (b ^ p * ratFuncPBasis (ZMod p) j) :=
    le_antisymm
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰))).mp hle)
      ((Valuation.vle_iff_le (v := (Valued.v : Valuation (RatFunc (ZMod p)) ℤᵐ⁰))).mp hge)
  exact eq_of_valued_pthPower_mul_ratFuncPBasis_eq (ZMod p) ha hb hval

/-- `𝔽_p(t)` has characteristic `p`. (Kuhlmann, Corollary 14.11) -/
theorem charP_ratFunc_zmod (p : ℕ) [Fact p.Prime] : CharP (RatFunc (ZMod p)) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p

/-- **Kuhlmann, §14.2, Corollary 14.11**: the monomials `1, t, …, t^{p-1}` span `𝔽_p(t)` over
`𝔽_p(t)^p`. -/
theorem span_pthPowers_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    Submodule.span (pthPowers (RatFunc (ZMod p)) p)
      (Set.range (ratFuncPBasis (ZMod p) (p := p))) = ⊤ := by
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  let F := RatFunc (ZMod p)
  let S : Submodule (pthPowers F p) F :=
    Submodule.span (pthPowers F p) (Set.range (ratFuncPBasis (ZMod p) (p := p)))
  have hpoly : ∀ R : Polynomial (ZMod p), algebraMap (Polynomial (ZMod p)) F R ∈ S := fun R ↦ by
    refine Polynomial.induction_on' R (fun P Q hP hQ ↦ by rw [map_add]; exact S.add_mem hP hQ) ?_
    intro n a
    have ha_pow : (algebraMap (Polynomial (ZMod p)) F (Polynomial.C a)) ^ p =
        algebraMap (Polynomial (ZMod p)) F (Polynomial.C a) := by
      rw [← map_pow, ← map_pow, ZMod.pow_card]
    let r : Fin p := ⟨n % p, Nat.mod_lt n (Fact.out : p.Prime).pos⟩
    let c : pthPowers F p :=
      ⟨(algebraMap (Polynomial (ZMod p)) F (Polynomial.C a) * RatFunc.X ^ (n / p)) ^ p,
        mem_pthPowers.mpr ⟨_, rfl⟩⟩
    have hmon : algebraMap (Polynomial (ZMod p)) F (Polynomial.monomial n a) =
        c • ratFuncPBasis (ZMod p) r := by
      change algebraMap (Polynomial (ZMod p)) F (Polynomial.monomial n a) =
        (algebraMap (Polynomial (ZMod p)) F (Polynomial.C a) * RatFunc.X ^ (n / p)) ^ p *
          ratFuncPBasis (ZMod p) r
      simp only [ratFuncPBasis, r]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X,
        mul_pow, ha_pow, ← pow_mul, mul_assoc, ← pow_add, mul_comm (n / p) p,
        Nat.div_add_mod n p]
    rw [hmon]; exact S.smul_mem c (Submodule.subset_span ⟨r, rfl⟩)
  refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
  let P : F := algebraMap (Polynomial (ZMod p)) F x.num
  let Q : F := algebraMap (Polynomial (ZMod p)) F x.denom
  have hQ : Q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod p)) F)).mpr
      (RatFunc.denom_ne_zero x)
  let c : pthPowers F p := ⟨(Q⁻¹) ^ p, mem_pthPowers.mpr ⟨Q⁻¹, rfl⟩⟩
  have hx_eq : x = c • algebraMap (Polynomial (ZMod p)) F (x.num * x.denom ^ (p - 1)) := by
    change x = (Q⁻¹) ^ p * algebraMap (Polynomial (ZMod p)) F (x.num * x.denom ^ (p - 1))
    rw [map_mul, map_pow]; conv_lhs => rw [← RatFunc.num_div_denom x, div_eq_mul_inv]
    change P * Q⁻¹ = _
    calc P * Q⁻¹
        = P * (Q⁻¹ * 1) := by rw [mul_one]
      _ = P * (Q⁻¹ * (Q⁻¹ * Q) ^ (p - 1)) := by rw [inv_mul_cancel₀ hQ, one_pow]
      _ = (Q⁻¹) ^ (p - 1 + 1) * (P * Q ^ (p - 1)) := by rw [mul_pow, pow_succ']; ring
      _ = (Q⁻¹) ^ p * (P * Q ^ (p - 1)) := by rw [Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
  rw [hx_eq]; exact S.smul_mem c (hpoly _)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `1, t, …, t^{p-1}` is a valuation `p`-basis of
`(𝔽_p(t), v_t)`. -/
theorem isValuationPBasis_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    letI := ratFuncValuativeRel (ZMod p)
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    IsValuationPBasis (K := RatFunc (ZMod p)) (p := p)
      (ratFuncPBasis (ZMod p) (p := p)) := by
  let := ratFuncValuativeRel (ZMod p)
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  refine isValuationPBasis_of_span_of_distinct_val
    (ratFuncPBasis_ne_zero (ZMod p)) (span_pthPowers_ratFunc_zmod p) ?_
  intro i j c d hc hd heq
  obtain ⟨a, ha⟩ := mem_pthPowers.mp c.2
  obtain ⟨b, hb⟩ := mem_pthPowers.mp d.2
  have ha0 : a ≠ 0 := fun h0 ↦ hc (Subtype.ext (by
    rw [← ha, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
  have hb0 : b ≠ 0 := fun h0 ↦ hd (Subtype.ext (by
    rw [← hb, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
  exact eq_of_valuation_pthPower_mul_ratFuncPBasis_eq p ha0 hb0 (by simpa [ha, hb] using heq)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `𝔽_p(t)` has finite degree of inseparability. -/
theorem finiteDimensional_pthPowers_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    FiniteDimensional (pthPowers (RatFunc (ZMod p)) p) (RatFunc (ZMod p)) := by
  let := ratFuncValuativeRel (ZMod p)
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  exact finiteDimensional_pthPowers_of_isValuationPBasis (isValuationPBasis_ratFunc_zmod p)

/-- **Kuhlmann, §14.2, Corollary 14.11**: `[𝔽_p(t) : 𝔽_p(t)^p] = p`. -/
theorem finrank_pthPowers_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    Module.finrank (pthPowers (RatFunc (ZMod p)) p) (RatFunc (ZMod p)) = p := by
  let := ratFuncValuativeRel (ZMod p)
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  exact finrank_pthPowers_eq_of_isValuationPBasis (isValuationPBasis_ratFunc_zmod p)

/-! ### Henselization transport and Corollary 14.11 for `(𝔽_p(t), v_t)^h` -/

/-- A henselization of a field of characteristic `p` has characteristic `p`.
(Kuhlmann, Corollary 14.11) -/
theorem charP_henselization {K : Type u} [Field K] [ValuativeRel K]
    {p : ℕ} [CharP K p] (w : extensions K (AlgebraicClosure K)) :
    CharP (henselization w) p :=
  charP_of_injective_algebraMap (algebraMap K (henselization w)).injective p

/-- Transport of a valuation `p`-basis with pairwise distinct `K^p`-multiple valuations
to a henselization `(K, v)^h` (Kuhlmann, §14.2, Lemma 24.32). -/
theorem isValuationPBasis_henselization
    {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (w : extensions K (AlgebraicClosure K))
    {b : Fin p → K} (hb_ne : ∀ i, b i ≠ 0)
    (hspan : Submodule.span (pthPowers K p) (Set.range b) = ⊤)
    (hdist : ∀ i j : Fin p, ∀ a c : K, a ≠ 0 → c ≠ 0 →
      valuation K (a ^ p * b i) = valuation K (c ^ p * b j) → i = j) :
    letI := henselizationValuativeRel w
    haveI : CharP (henselization w) p := charP_henselization w
    IsValuationPBasis (K := henselization w) (p := p)
      (fun i ↦ ⟨algebraMap K (AlgebraicClosure K) (b i),
        (henselization w).algebraMap_mem _⟩) := by
  let := henselizationValuativeRel w
  have := henselization_valuativeExtension w
  let H := henselization w
  have : CharP H p := charP_henselization w
  have himm := henselization_isImmediate w
  let bH : Fin p → H := fun i ↦ algebraMap K H (b i)
  change IsValuationPBasis (K := H) (p := p) bH
  refine isValuationPBasis_of_span_of_distinct_val ?_ ?_ ?_
  · intro i; exact (map_ne_zero_iff _ (algebraMap K H).injective).mpr (hb_ne i)
  · exact span_pthPowers_of_isSeparable (K := K) (L := H) hspan
  · intro i j c d hc hd heq
    obtain ⟨a, ha⟩ := mem_pthPowers.mp c.2
    obtain ⟨e, he⟩ := mem_pthPowers.mp d.2
    have ha0 : a ≠ 0 := fun h0 ↦ hc (Subtype.ext (by
      rw [← ha, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
    have he0 : e ≠ 0 := fun h0 ↦ hd (Subtype.ext (by
      rw [← he, h0, zero_pow (Fact.out : p.Prime).ne_zero]; rfl))
    obtain ⟨γa, hγa⟩ := himm.1 (valuation H a)
    obtain ⟨a0, rfl⟩ := valuation_surjective (K := K) γa
    rw [mapValueGroupWithZero_valuation (A := K) (B := H)] at hγa
    obtain ⟨γe, hγe⟩ := himm.1 (valuation H e)
    obtain ⟨e0, rfl⟩ := valuation_surjective (K := K) γe
    rw [mapValueGroupWithZero_valuation (A := K) (B := H)] at hγe
    have ha0_ne : a0 ≠ 0 := fun h0 ↦ (valuation H).ne_zero_iff.mpr ha0
      (by rw [← hγa, h0, map_zero, map_zero])
    have he0_ne : e0 ≠ 0 := fun h0 ↦ (valuation H).ne_zero_iff.mpr he0
      (by rw [← hγe, h0, map_zero, map_zero])
    have hvalH : valuation H (algebraMap K H (a0 ^ p * b i)) =
        valuation H (algebraMap K H (e0 ^ p * b j)) := by
      simp only [map_mul, map_pow, hγa, hγe]
      rw [← map_pow, ← map_pow, ha, he]
      simpa [bH, map_mul] using heq
    have hvalK : valuation K (a0 ^ p * b i) = valuation K (e0 ^ p * b j) := by
      apply (mapValueGroupWithZero_strictMono (A := K) (B := H)).injective
      rw [mapValueGroupWithZero_valuation (A := K) (B := H),
        mapValueGroupWithZero_valuation (A := K) (B := H)]
      exact hvalH
    exact hdist i j a0 e0 ha0_ne he0_ne hvalK

/-- The images of `1, t, …, t^{p-1}` in a henselization `(𝔽_p(t), v_t)^h`
(Kuhlmann, §14.2, Corollary 14.11). -/
noncomputable def henselizationRatFuncPBasis (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))))
    (i : Fin p) :
    letI := ratFuncValuativeRel (ZMod p)
    henselization w :=
  letI := ratFuncValuativeRel (ZMod p)
  ⟨algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))
    (ratFuncPBasis (ZMod p) i), (henselization w).algebraMap_mem _⟩

/-- **Kuhlmann, §14.2, Corollary 14.11**: `1, t, …, t^{p-1}` is a valuation `p`-basis of the
henselization `(𝔽_p(t), v_t)^h`. -/
theorem isValuationPBasis_henselization_ratFunc_zmod (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := ratFuncValuativeRel (ZMod p)
    letI := henselizationValuativeRel w
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    haveI : CharP (henselization w) p := charP_henselization w
    IsValuationPBasis (K := henselization w) (p := p) (henselizationRatFuncPBasis p w) := by
  let := ratFuncValuativeRel (ZMod p)
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  exact isValuationPBasis_henselization w (ratFuncPBasis_ne_zero (ZMod p))
    (span_pthPowers_ratFunc_zmod p)
    fun _ _ _ _ ha hb h ↦ eq_of_valuation_pthPower_mul_ratFuncPBasis_eq p ha hb h
/-- **Kuhlmann, §14.2, Corollary 14.11**: the henselization `(𝔽_p(t), v_t)^h` has finite degree
of inseparability. -/
theorem finiteDimensional_pthPowers_henselization_ratFunc_zmod (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := ratFuncValuativeRel (ZMod p)
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    haveI : CharP (henselization w) p := charP_henselization w
    FiniteDimensional (pthPowers (henselization w) p) (henselization w) := by
  let := ratFuncValuativeRel (ZMod p)
  let := henselizationValuativeRel w
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  have : CharP (henselization w) p := charP_henselization w
  exact finiteDimensional_pthPowers_of_isValuationPBasis
    (isValuationPBasis_henselization_ratFunc_zmod p w)
/-- **Kuhlmann, §14.2, Corollary 14.11**: `[(𝔽_p(t), v_t)^h : ((𝔽_p(t), v_t)^h)^p] = p`. -/
theorem finrank_pthPowers_henselization_ratFunc_zmod (p : ℕ) [Fact p.Prime]
    (w : letI := ratFuncValuativeRel (ZMod p)
      extensions (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) :
    letI := ratFuncValuativeRel (ZMod p)
    haveI : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
    haveI : CharP (henselization w) p := charP_henselization w
    Module.finrank (pthPowers (henselization w) p) (henselization w) = p := by
  let := ratFuncValuativeRel (ZMod p)
  let := henselizationValuativeRel w
  have : CharP (RatFunc (ZMod p)) p := charP_ratFunc_zmod p
  have : CharP (henselization w) p := charP_henselization w
  exact finrank_pthPowers_eq_of_isValuationPBasis
    (isValuationPBasis_henselization_ratFunc_zmod p w)
end ValuativeRel
