/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.InseparablyDefectlessExtremal

/-!
# Monomial `p`-bases for finite extensions of `K^p` (Kuhlmann, §14.2, Corollary 14.4)

Algebraic bridge for **Kuhlmann, §14.2, Corollary 14.4**: every finite intermediate field
`L / K^p` inside `K` admits a `p`-basis `a : Fin ν → K` whose `p ^ ν` monomials
`∏ j, a j ^ ((k / p ^ j) % p)` form a `K^p`-basis of `L`, and conversely any `K^p`-linearly
independent monomial tuple forms a `K^p`-basis of `K^p(a)`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.2, Corollary 14.4 (p. 361).
-/

@[expose] public section

open ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section

variable {K : Type u} [Field K] [ValuativeRel K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [ValuativeRel K] [Fact p.Prime] [CharP K p] in

/-- Kuhlmann, Corollary 14.4. -/
def pBasisMonom {ν : ℕ} (a : Fin ν → K) (k : Fin (p ^ ν)) : K :=
  ∏ j : Fin ν, a j ^ ((k.1 / p ^ j.1) % p)

omit [ValuativeRel K] [CharP K p] in

/-- Kuhlmann, Corollary 14.4. -/
lemma pBasisMonom_snoc {ν : ℕ} (a : Fin ν → K) (b : K) (k : Fin (p ^ (ν + 1))) :
    pBasisMonom (p := p) (Fin.snoc a b) k =
      pBasisMonom (p := p) a
          ⟨k.1 % p ^ ν, Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos ν)⟩ *
        b ^ (k.1 / p ^ ν) := by
  have hp : p.Prime := Fact.out
  have hexp (j : Fin ν) : (k.1 / p ^ j.1) % p = ((k.1 % p ^ ν) / p ^ j.1) % p := by
    have hpow : p ^ ν = p ^ j.1 * (p * p ^ (ν - (j.1 + 1))) := by
      calc p ^ ν = p ^ (j.1 + (1 + (ν - (j.1 + 1)))) := by congr 1; omega
        _ = p ^ j.1 * (p ^ 1 * p ^ (ν - (j.1 + 1))) := by rw [pow_add, pow_add]
        _ = p ^ j.1 * (p * p ^ (ν - (j.1 + 1))) := by rw [pow_one]
    have hk_eq : k.1 = k.1 % p ^ ν + p ^ j.1 * (p * (p ^ (ν - (j.1 + 1)) * (k.1 / p ^ ν))) := by
      calc k.1 = k.1 % p ^ ν + p ^ ν * (k.1 / p ^ ν) := (Nat.mod_add_div k.1 (p ^ ν)).symm
        _ = k.1 % p ^ ν + p ^ j.1 * (p * p ^ (ν - (j.1 + 1))) * (k.1 / p ^ ν) :=
          congrArg (fun m ↦ k.1 % p ^ ν + m * (k.1 / p ^ ν)) hpow
        _ = k.1 % p ^ ν + p ^ j.1 * (p * (p ^ (ν - (j.1 + 1)) * (k.1 / p ^ ν))) := by
          simp only [mul_assoc]
    conv_lhs => rw [hk_eq]
    rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos j.1), Nat.add_mul_mod_self_left]
  have hlt : k.1 / p ^ ν < p :=
    (Nat.div_lt_iff_lt_mul (pow_pos hp.pos ν)).mpr (by simpa only [pow_succ'] using k.2)
  unfold pBasisMonom
  rw [Fin.prod_univ_castSucc, Fin.snoc_last]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fin.snoc_castSucc]
    exact congrArg (a j ^ ·) (hexp j)
  · exact congrArg (b ^ ·) (Nat.mod_eq_of_lt hlt)

omit [ValuativeRel K] in

/-- Kuhlmann, Corollary 14.4. -/
lemma pBasisMonom_indep_iff {ν : ℕ} (a : Fin ν → K) :
    (∀ c : Fin (p ^ ν) → K,
      (∑ k : Fin (p ^ ν), pBasisMonom (p := p) a k * (c k) ^ p = 0) → ∀ k, c k = 0) ↔
      LinearIndependent (pthPowers K p) (pBasisMonom (p := p) a) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg k
    let c : Fin (p ^ ν) → K :=
      fun i ↦ (frobeniusEquivPthPowers (K := K) (p := p)).symm (g i)
    have hcp (i : Fin (p ^ ν)) : (c i) ^ p = (g i : K) :=
      congrArg Subtype.val
        ((frobeniusEquivPthPowers (K := K) (p := p)).apply_symm_apply (g i))
    have hsum : ∑ i : Fin (p ^ ν), pBasisMonom (p := p) a i * (c i) ^ p = 0 := by
      rw [← hg]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcp i, mul_comm]
      rfl
    exact Subtype.ext (by
      rw [← hcp k, h c hsum k, zero_pow (Fact.out : p.Prime).ne_zero]
      rfl)
  · intro h c hc k
    let g : Fin (p ^ ν) → pthPowers K p := fun i ↦ ⟨(c i) ^ p, ⟨c i, rfl⟩⟩
    have hg : ∑ i : Fin (p ^ ν), g i • pBasisMonom (p := p) a i = 0 := by
      rw [← hc]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (c i) ^ p * pBasisMonom (p := p) a i = pBasisMonom (p := p) a i * (c i) ^ p
      exact mul_comm _ _
    have h0 : (c k) ^ p = 0 := congrArg Subtype.val (h g hg k)
    by_contra hck
    have h1 : (1 : K) = 0 := by
      calc (1 : K) = ((c k)⁻¹ * c k) ^ p := by rw [inv_mul_cancel₀ hck, one_pow]
        _ = (c k)⁻¹ ^ p * (c k) ^ p := mul_pow _ _ _
        _ = 0 := by rw [h0, mul_zero]
    exact one_ne_zero h1

omit [ValuativeRel K] in

/-- Kuhlmann, Corollary 14.4. -/
lemma pBasisMonom_adjoin_basis {ν : ℕ} (a : Fin ν → K)
    (hli : LinearIndependent (pthPowers K p) (pBasisMonom (p := p) a)) :
    let L := IntermediateField.adjoin (pthPowers K p) (Set.range a)
    FiniteDimensional (pthPowers K p) L ∧
      ∃ ms : Module.Basis (Fin (p ^ ν)) (pthPowers K p) L,
        ∀ k, (ms k : K) = pBasisMonom (p := p) a k := by
  have hp : p.Prime := Fact.out
  have hspan : ∀ (n : ℕ) (x : Fin n → K),
      Submodule.span (pthPowers K p) (Set.range (pBasisMonom (p := p) x)) =
        (IntermediateField.adjoin (pthPowers K p) (Set.range x)).toSubmodule := by
    intro n
    induction n with
    | zero =>
      intro x
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change pBasisMonom (p := p) x k ∈ IntermediateField.adjoin (pthPowers K p) (Set.range x)
        exact prod_mem fun j _ ↦
          pow_mem (IntermediateField.subset_adjoin (pthPowers K p) (Set.range x) ⟨j, rfl⟩) _
      · intro y hy
        have hbot : IntermediateField.adjoin (pthPowers K p) (Set.range x) = ⊥ := by
          rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
        have hy' : y ∈ (⊥ : IntermediateField (pthPowers K p) K) :=
          hbot ▸ (hy : y ∈ IntermediateField.adjoin (pthPowers K p) (Set.range x))
        obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.mp hy'
        have h1 : (1 : K) ∈
            Submodule.span (pthPowers K p) (Set.range (pBasisMonom (p := p) x)) :=
          Submodule.subset_span ⟨⟨0, by simp⟩, by simp [pBasisMonom]⟩
        simpa only [Algebra.smul_def, mul_one] using Submodule.smul_mem _ r h1
    | succ n ih =>
      intro x
      let a' : Fin n → K := Fin.init x
      let b : K := x (Fin.last n)
      have hx_eq : Fin.snoc a' b = x := Fin.snoc_init_self x
      let S : Submodule (pthPowers K p) K :=
        Submodule.span (pthPowers K p) (Set.range (pBasisMonom (p := p) x))
      let L : IntermediateField (pthPowers K p) K :=
        IntermediateField.adjoin (pthPowers K p) (Set.range x)
      let L' : IntermediateField (pthPowers K p) K :=
        IntermediateField.adjoin (pthPowers K p) (Set.range a')
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        change pBasisMonom (p := p) x k ∈ L
        exact prod_mem fun j _ ↦
          pow_mem (IntermediateField.subset_adjoin (pthPowers K p) (Set.range x) ⟨j, rfl⟩) _
      · let mulR (u : K) : K →ₗ[pthPowers K p] K :=
          { toFun := fun y ↦ y * u
            map_add' := fun _ _ ↦ add_mul _ _ _
            map_smul' := fun _ _ ↦ smul_mul_assoc _ _ _ }
        let mulL (u : K) : K →ₗ[pthPowers K p] K :=
          { toFun := fun y ↦ u * y
            map_add' := fun _ _ ↦ mul_add _ _ _
            map_smul' := fun _ _ ↦ mul_smul_comm _ _ _ }
        have hmem_mul : ∀ y ∈ L', ∀ r < p, y * b ^ r ∈ S := by
          intro y hy r hr
          have hle : L'.toSubmodule ≤ S.comap (mulR (b ^ r)) := by
            rw [← ih a']
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨k', rfl⟩
            have hklt : k'.1 + p ^ n * r < p ^ (n + 1) := by
              calc k'.1 + p ^ n * r < p ^ n + p ^ n * r := Nat.add_lt_add_right k'.2 _
                _ = p ^ n * (r + 1) := by ring
                _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hr
                _ = p ^ (n + 1) := (pow_succ p n).symm
            let k : Fin (p ^ (n + 1)) := ⟨k'.1 + p ^ n * r, hklt⟩
            have hmod : k.1 % p ^ n = k'.1 := by
              dsimp only [k]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k'.2]
            have hdiv : k.1 / p ^ n = r := by
              dsimp only [k]
              rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos n), Nat.div_eq_of_lt k'.2, zero_add]
            have hmon : pBasisMonom (p := p) x k = pBasisMonom (p := p) a' k' * b ^ r := by
              rw [← hx_eq, pBasisMonom_snoc, hdiv]
              rw [show (⟨k.1 % p ^ n, Nat.mod_lt _ (pow_pos hp.pos n)⟩ : Fin (p ^ n)) = k' from
                Fin.ext hmod]
            change pBasisMonom (p := p) a' k' * b ^ r ∈ S
            rw [← hmon]
            exact Submodule.subset_span ⟨k, rfl⟩
          exact hle hy
        have hmem_mul_all : ∀ y ∈ L', ∀ r : ℕ, y * b ^ r ∈ S := by
          intro y hy r
          have hrb : y * b ^ r =
              (⟨(b ^ (r / p)) ^ p, ⟨b ^ (r / p), rfl⟩⟩ : pthPowers K p) • (y * b ^ (r % p)) := by
            change y * b ^ r = (b ^ (r / p)) ^ p * (y * b ^ (r % p))
            rw [← pow_mul, mul_left_comm, ← pow_add, mul_comm (r / p) p, Nat.add_comm,
              Nat.mod_add_div]
          rw [hrb]
          exact S.smul_mem _ (hmem_mul y hy (r % p) (Nat.mod_lt r hp.pos))
        have hmul_gen (k1 : Fin (p ^ (n + 1))) :
            S ≤ S.comap (mulL (pBasisMonom (p := p) x k1)) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨k2, rfl⟩
          change pBasisMonom (p := p) x k1 * pBasisMonom (p := p) x k2 ∈ S
          rw [← hx_eq, pBasisMonom_snoc, pBasisMonom_snoc]
          set m1 := pBasisMonom (p := p) a' ⟨k1.1 % p ^ n, Nat.mod_lt _ (pow_pos hp.pos n)⟩
          set m2 := pBasisMonom (p := p) a' ⟨k2.1 % p ^ n, Nat.mod_lt _ (pow_pos hp.pos n)⟩
          have hm1 : m1 ∈ L' := by
            change m1 ∈ L'.toSubmodule
            rw [← ih a']
            exact Submodule.subset_span ⟨_, rfl⟩
          have hm2 : m2 ∈ L' := by
            change m2 ∈ L'.toSubmodule
            rw [← ih a']
            exact Submodule.subset_span ⟨_, rfl⟩
          have heq : m1 * b ^ (k1.1 / p ^ n) * (m2 * b ^ (k2.1 / p ^ n)) =
              (m1 * m2) * b ^ (k1.1 / p ^ n + k2.1 / p ^ n) := by
            rw [pow_add b]
            ring
          rw [heq]
          exact hmem_mul_all (m1 * m2) (mul_mem hm1 hm2) _
        have hmul : ∀ {z1 z2 : K}, z1 ∈ S → z2 ∈ S → z1 * z2 ∈ S := by
          intro z1 z2 hz1 hz2
          have hle : S ≤ S.comap (mulR z2) := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨k1, rfl⟩
            exact hmul_gen k1 hz2
          exact hle hz1
        have hone : (1 : K) ∈ S := by
          simpa only [pow_zero, mul_one] using hmem_mul_all 1 (one_mem L') 0
        have hpow_mem : ∀ z ∈ S, ∀ m : ℕ, z ^ m ∈ S := by
          intro z hz m
          induction m with
          | zero => simpa only [pow_zero] using hone
          | succ m ihm => rw [pow_succ]; exact hmul ihm hz
        have hinv_mem : ∀ {z : K}, z ∈ S → z⁻¹ ∈ S := by
          intro z hz
          by_cases hz0 : z = 0
          · simp [hz0, S.zero_mem]
          · have hzpow : (z⁻¹) ^ p = z⁻¹ * (z⁻¹) ^ (p - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hp.one_le, pow_succ']
            have hinv : (z⁻¹) ^ p * z ^ (p - 1) = z⁻¹ := by
              rw [hzpow, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]
            rw [← hinv]
            exact S.smul_mem (⟨(z⁻¹) ^ p, ⟨z⁻¹, rfl⟩⟩ : pthPowers K p) (hpow_mem z hz (p - 1))
        have halg : ∀ c : pthPowers K p, algebraMap (pthPowers K p) K c ∈ S := by
          intro c
          simpa only [Algebra.smul_def, mul_one] using S.smul_mem c hone
        let F : IntermediateField (pthPowers K p) K :=
          { carrier := (S : Set K)
            mul_mem' := hmul
            one_mem' := hone
            add_mem' := fun hx hy ↦ S.add_mem hx hy
            zero_mem' := S.zero_mem
            inv_mem' := fun _ hx ↦ hinv_mem hx
            algebraMap_mem' := halg }
        have hLF : L ≤ F := by
          refine IntermediateField.adjoin_le_iff.mpr ?_
          rintro _ ⟨j, rfl⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · change b ∈ S
            simpa only [one_mul, pow_one] using hmem_mul_all 1 (one_mem L') 1
          · change a' i ∈ S
            simpa only [pow_zero, mul_one] using
              hmem_mul_all (a' i) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) 0
        exact fun y hy ↦ hLF hy
  intro L
  have hspan_a : Submodule.span (pthPowers K p) (Set.range (pBasisMonom (p := p) a)) =
      L.toSubmodule := hspan ν a
  have hmem (k : Fin (p ^ ν)) : pBasisMonom (p := p) a k ∈ L := by
    change pBasisMonom (p := p) a k ∈ L.toSubmodule
    rw [← hspan_a]
    exact Submodule.subset_span ⟨k, rfl⟩
  let v : Fin (p ^ ν) → L := fun k ↦ ⟨pBasisMonom (p := p) a k, hmem k⟩
  have hv_li : LinearIndependent (pthPowers K p) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine Fintype.linearIndependent_iff.mp hli g ?_
    have h := congrArg (IntermediateField.val L) hg
    simpa [v] using h
  have hv_span : ⊤ ≤ Submodule.span (pthPowers K p) (Set.range v) := by
    intro x _
    have hx : (x : K) ∈ Submodule.span (pthPowers K p) (Set.range (pBasisMonom (p := p) a)) :=
      hspan_a.symm ▸ x.2
    have hrange : Set.range (pBasisMonom (p := p) a) = L.val.toLinearMap '' Set.range v := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨v k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [hrange, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hxy : y = x := Subtype.ext hyx
    exact hxy ▸ hy
  let ms : Module.Basis (Fin (p ^ ν)) (pthPowers K p) L := Module.Basis.mk hv_li hv_span
  exact ⟨Module.Finite.of_basis ms, ms, fun k ↦ by simp only [ms, Module.Basis.mk_apply]; rfl⟩

end

private lemma c14_4_snoc_linearIndependent {K : Type u} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {ν : ℕ} (a : Fin ν → K) (b : K)
    (hli : LinearIndependent (pthPowers K p) (pBasisMonom (p := p) a))
    (hb : b ∉ IntermediateField.adjoin (pthPowers K p) (Set.range a)) :
    LinearIndependent (pthPowers K p) (pBasisMonom (p := p) (Fin.snoc a b)) := by
  have hp : p.Prime := Fact.out
  let M : IntermediateField (pthPowers K p) K :=
    IntermediateField.adjoin (pthPowers K p) (Set.range a)
  let bp : M := algebraMap (pthPowers K p) M ⟨b ^ p, ⟨b, rfl⟩⟩
  have hbp : (bp : K) = b ^ p := rfl
  have haeval : Polynomial.aeval b (Polynomial.X ^ p - Polynomial.C bp) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    exact sub_eq_zero.mpr hbp.symm
  have hint : IsIntegral M b :=
    ⟨Polynomial.X ^ p - Polynomial.C bp, Polynomial.monic_X_pow_sub_C _ hp.ne_zero, haeval⟩
  have hmap_eq : (Polynomial.X ^ p - Polynomial.C bp).map (algebraMap M K) =
      (Polynomial.X - Polynomial.C b) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      show algebraMap M K bp = b ^ p from hbp, map_pow]
  obtain ⟨k, hkp, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C b).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap M K) (minpoly.dvd M b haeval))
  have hmap_eq' : (minpoly M b).map (algebraMap M K) = (Polynomial.X - Polynomial.C b) ^ k :=
    (Polynomial.eq_of_monic_of_associated ((Polynomial.monic_X_sub_C b).pow k)
      ((minpoly.monic hint).map _) hassoc.symm).symm
  have hdeg : (minpoly M b).natDegree = k := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap M K).injective,
      hmap_eq', Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hk_p : k = p := by
    by_contra hne
    have hcop : Nat.Coprime k p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hdeg ▸ minpoly.natDegree_pos hint)
        (lt_of_le_of_ne hkp hne))).symm
    have h0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) hmap_eq'
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero
      ((Polynomial.X - Polynomial.C b) ^ k), Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, zero_sub] at h0
    let c : M := (-1) ^ k * (minpoly M b).coeff 0
    have hc : algebraMap M K c = b ^ k := by
      rw [map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hbez := Nat.gcd_eq_gcd_ab k p
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hval : ((c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p : M) : K) = b := by
      change algebraMap M K (c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p) = b
      rw [map_mul, map_zpow₀, map_zpow₀, hc, show algebraMap M K bp = b ^ p from hbp,
        ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
        ← zpow_add₀ fun h0 : b = 0 ↦ hb (h0.symm ▸ zero_mem M), ← hbez, zpow_one]
    exact hb (hval ▸ (c ^ Nat.gcdA k p * bp ^ Nat.gcdB k p).2)
  have hmin_deg : (minpoly M b).natDegree = p := hdeg.trans hk_p
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let e : Fin p × Fin (p ^ ν) ≃ Fin (p ^ (ν + 1)) :=
    { toFun := fun qr ↦ ⟨qr.2.1 + p ^ ν * qr.1.1, by
        calc qr.2.1 + p ^ ν * qr.1.1 < p ^ ν + p ^ ν * qr.1.1 := Nat.add_lt_add_right qr.2.2 _
          _ = p ^ ν * (qr.1.1 + 1) := by ring
          _ ≤ p ^ ν * p := Nat.mul_le_mul_left _ qr.1.2
          _ = p ^ (ν + 1) := (pow_succ p ν).symm⟩
      invFun := fun k ↦
        (⟨k.1 / p ^ ν, (Nat.div_lt_iff_lt_mul (pow_pos hp.pos ν)).mpr
            (by simpa only [pow_succ'] using k.2)⟩,
          ⟨k.1 % p ^ ν, Nat.mod_lt _ (pow_pos hp.pos ν)⟩)
      left_inv := fun ⟨q, r⟩ ↦ Prod.ext
        (Fin.ext (by
          dsimp only
          rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos ν), Nat.div_eq_of_lt r.2, zero_add]))
        (Fin.ext (by
          dsimp only
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]))
      right_inv := fun k ↦ Fin.ext (Nat.mod_add_div k.1 (p ^ ν)) }
  have hmon (q : Fin p) (r : Fin (p ^ ν)) :
      pBasisMonom (p := p) (Fin.snoc a b) (e (q, r)) = pBasisMonom (p := p) a r * b ^ q.1 := by
    rw [pBasisMonom_snoc]
    have hmod : (e (q, r)).1 % p ^ ν = r.1 := by
      change (r.1 + p ^ ν * q.1) % p ^ ν = r.1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
    have hdiv : (e (q, r)).1 / p ^ ν = q.1 := by
      change (r.1 + p ^ ν * q.1) / p ^ ν = q.1
      rw [Nat.add_mul_div_left _ _ (pow_pos hp.pos ν), Nat.div_eq_of_lt r.2, zero_add]
    rw [hdiv, show (⟨(e (q, r)).1 % p ^ ν, Nat.mod_lt _ (pow_pos hp.pos ν)⟩ : Fin (p ^ ν)) = r
      from Fin.ext hmod]
  have hmon_mem (r : Fin (p ^ ν)) : pBasisMonom (p := p) a r ∈ M :=
    prod_mem fun j _ ↦
      pow_mem (IntermediateField.subset_adjoin (pthPowers K p) (Set.range a) ⟨j, rfl⟩) _
  let f : Fin p → M := fun q ↦
    ⟨∑ r : Fin (p ^ ν), g (e (q, r)) • pBasisMonom (p := p) a r,
      sum_mem fun r _ ↦ M.toSubmodule.smul_mem (g (e (q, r))) (hmon_mem r)⟩
  have hsum : ∑ q : Fin p, (f q : K) * b ^ q.1 = 0 := by
    rw [← hg, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [f]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmon q r, smul_mul_assoc]
  let P : Polynomial M := ∑ q : Fin p, Polynomial.C (f q) * Polynomial.X ^ q.1
  have hP_aeval : Polynomial.aeval b P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    exact hsum
  have hP_coeff_ge : ∀ n ≥ p, P.coeff n = 0 := by
    intro n hn
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> [omega; simp]
  have hP_coeff_lt (q0 : Fin p) : P.coeff q0.1 = f q0 := by
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single q0]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp
    · intro q _ hq
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h
      · exact absurd (Fin.ext h.symm) hq
      · simp
    · intro h; exact absurd (Finset.mem_univ q0) h
  have hP_zero : P = 0 := by
    by_contra hP
    have hle : p ≤ P.natDegree :=
      hmin_deg.symm.trans_le (Polynomial.natDegree_le_of_dvd (minpoly.dvd M b hP_aeval) hP)
    exact Polynomial.leadingCoeff_ne_zero.mpr hP (hP_coeff_ge P.natDegree hle)
  have hfq (q : Fin p) : f q = 0 := by
    rw [← hP_coeff_lt q, hP_zero, Polynomial.coeff_zero]
  intro k
  rw [← e.apply_symm_apply k]
  exact Fintype.linearIndependent_iff.mp hli (fun r ↦ g (e ((e.symm k).1, r)))
    (congrArg Subtype.val (hfq (e.symm k).1)) (e.symm k).2

/-- Every finite intermediate field `L / K^p` inside `K` admits a `p`-basis `a : Fin ν → K`
whose `p ^ ν` monomials form a `K^p`-basis of `L` (Kuhlmann, §14.2, Corollary 14.4). -/
theorem exists_pBasisMonom_basis {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (L : IntermediateField (pthPowers K p) K) [FiniteDimensional (pthPowers K p) L] :
    ∃ (ν : ℕ) (a : Fin ν → K) (ms : Module.Basis (Fin (p ^ ν)) (pthPowers K p) L),
      ∀ k, (ms k : K) = pBasisMonom (p := p) a k := by
  classical
  have hp : p.Prime := Fact.out
  let P : ℕ → Prop := fun ν ↦ ∃ a : Fin ν → K, (∀ j, a j ∈ L) ∧
    LinearIndependent (pthPowers K p) (pBasisMonom (p := p) a)
  have hP0 : P 0 := ⟨Fin.elim0, fun j ↦ j.elim0, by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h1 : pBasisMonom (p := p) (Fin.elim0 : Fin 0 → K) k = 1 := by simp [pBasisMonom]
    have hk0 : Finset.univ = ({k} : Finset (Fin (p ^ 0))) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have hi := i.2; have hk' := k.2; simp only [pow_zero] at hi hk'; omega)
    have h0 : algebraMap (pthPowers K p) K (g k) = 0 := by
      simpa only [hk0, Finset.sum_singleton, h1, Algebra.smul_def, mul_one] using hg
    exact Subtype.ext h0⟩
  have hbound : ∀ ν, P ν → ν ≤ Module.finrank (pthPowers K p) L := by
    intro ν ⟨a, haL, hli⟩
    let M := IntermediateField.adjoin (pthPowers K p) (Set.range a)
    obtain ⟨_, msM, _⟩ := pBasisMonom_adjoin_basis (p := p) a hli
    have hML : M ≤ L := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact haL j)
    let incl : M →ₗ[pthPowers K p] L :=
      { toFun := fun x ↦ ⟨x.1, hML x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hrank_le : p ^ ν ≤ Module.finrank (pthPowers K p) L := by
      rw [← Fintype.card_fin (p ^ ν), ← Module.finrank_eq_card_basis msM]
      exact LinearMap.finrank_le_finrank_of_injective (f := incl)
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : L ↦ (z : K)) h)
    have hle_pow : ν ≤ p ^ ν := Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)
    exact hle_pow.trans hrank_le
  let N := Module.finrank (pthPowers K p) L
  let ν := Nat.findGreatest P N
  have hPν : P ν := Nat.findGreatest_spec (Nat.zero_le N) hP0
  obtain ⟨a, haL, hli⟩ := hPν
  let M := IntermediateField.adjoin (pthPowers K p) (Set.range a)
  have hML : M ≤ L := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact haL j)
  have hMeqL : M = L := by
    refine le_antisymm hML fun b hbL ↦ ?_
    by_contra hbM
    have hPsucc : P (ν + 1) :=
      ⟨Fin.snoc a b,
        Fin.lastCases (by simpa only [Fin.snoc_last] using hbL)
          (fun i ↦ by simpa only [Fin.snoc_castSucc] using haL i),
        c14_4_snoc_linearIndependent a b hli hbM⟩
    have hle : ν + 1 ≤ ν := Nat.le_findGreatest (hbound (ν + 1) hPsucc) hPsucc
    omega
  obtain ⟨_, msM, hmsM⟩ := pBasisMonom_adjoin_basis (p := p) a hli
  let e : M ≃ₗ[pthPowers K p] L :=
    { toFun := fun x ↦ ⟨x.1, hMeqL ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hMeqL.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨ν, a, msM.map e, fun k ↦ ?_⟩
  rw [Module.Basis.map_apply]
  exact hmsM k

end ValuativeRel

