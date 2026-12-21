/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import FundamentalInequality.Tame.ArtinSchreierCompletion
public import FundamentalInequality.Tame.ArtinSchreierDefect
public import FundamentalInequality.Tame.ArtinSchreierImmediate

/-!
# Independent Artin–Schreier defect extensions over purely inseparable bases (Kuhlmann, §14.7)

This file formalizes **Kuhlmann, Lemma 14.28**: if `K ⊂ K₁ ⊂ K₂` are
extensions of valued fields of characteristic `p > 0` with `K₁ / K` finite
purely inseparable and `K₂ / K₁` an independent Artin–Schreier defect
extension, then there exists an Artin–Schreier extension `L / K` with
`K₂ = K₁ · L`, and every such extension `L / K` is an independent
Artin–Schreier defect extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.7, Lemma 14.28.
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section PurelyInseparableHelpers

private theorem add_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (x y : R) (ν : ℕ) : (x + y) ^ (p ^ ν) = x ^ (p ^ ν) + y ^ (p ^ ν) := by
  induction ν with
  | zero => simp
  | succ ν ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]

private theorem sub_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (x y : R) (ν : ℕ) : (x - y) ^ (p ^ ν) = x ^ (p ^ ν) - y ^ (p ^ ν) := by
  induction ν with
  | zero => simp
  | succ ν ih => rw [pow_succ, pow_mul, ih, sub_pow_char, ← pow_mul, ← pow_mul]

/-- **Kuhlmann, §14.7, (14.19)**: if `ϑ ^ p - ϑ = a` in a field of characteristic `p > 0`, then
for every `ν : ℕ`, `ϑ ^ (p ^ ν) = ϑ + ∑ i ∈ Finset.range ν, a ^ (p ^ i)`. -/
theorem artinSchreier_pow_prime_pow {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {ϑ a : F} (hϑ : ϑ ^ p - ϑ = a) (ν : ℕ) :
    ϑ ^ (p ^ ν) = ϑ + ∑ i ∈ Finset.range ν, a ^ (p ^ i) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have hϑp : ϑ ^ p = ϑ + a := by linear_combination hϑ
    rw [pow_succ', pow_mul, hϑp, add_pow_prime_pow, ih, Finset.sum_range_succ, add_assoc]

/-- For a finite purely inseparable extension `K₁ / K` of fields of characteristic `p > 0`,
there exists `ν ≥ 1` such that `x ^ (p ^ ν) ∈ K` for all `x ∈ K₁`
(used in **Kuhlmann, §14.7, Lemma 14.28**). -/
theorem exists_pow_prime_pow_mem_range {K K₁ : Type u} [Field K] [Field K₁] [Algebra K K₁]
    {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP K₁ p]
    [FiniteDimensional K K₁] [IsPurelyInseparable K K₁] :
    ∃ ν : ℕ, 1 ≤ ν ∧ ∀ x : K₁, x ^ (p ^ ν) ∈ Set.range (algebraMap K K₁) := by
  have : ExpChar K p := .prime hp.out
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite K K₁).fg_top
  choose n hn using fun x : K₁ ↦
    (isPurelyInseparable_iff_pow_mem K p).mp (inferInstance : IsPurelyInseparable K K₁) x
  let ν : ℕ := max 1 (s.sup n)
  let M : Submodule K K₁ :=
    { carrier := {x : K₁ | x ^ (p ^ ν) ∈ Set.range (algebraMap K K₁)}
      add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦
        ⟨a + b, by rw [map_add, ha, hb, add_pow_prime_pow]⟩
      zero_mem' := ⟨0, by rw [map_zero, zero_pow (pow_ne_zero ν hp.out.ne_zero)]⟩
      smul_mem' := fun c {x} ⟨a, ha⟩ ↦
        ⟨c ^ (p ^ ν) * a, by rw [Algebra.smul_def, mul_pow, map_mul, map_pow, ha]⟩ }
  have hle : Submodule.span K (s : Set K₁) ≤ M := Submodule.span_le.mpr fun x hx ↦ by
    obtain ⟨c, hc⟩ := hn x
    have hnx : n x ≤ ν :=
      (Finset.le_sup (f := n) (Finset.mem_coe.mp hx)).trans (le_max_right 1 _)
    refine ⟨c ^ (p ^ (ν - n x)), ?_⟩
    rw [map_pow, hc, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hnx]
  exact ⟨ν, le_max_left 1 _, fun x ↦ hle (hs ▸ Submodule.mem_top)⟩

end PurelyInseparableHelpers

section Lemma14_28

variable {K K₁ : Type u} [Field K] [Field K₁] [Algebra K K₁]
  [ValuativeRel K] [ValuativeRel K₁] [ValuativeExtension K K₁]
  [IsHenselian K] [IsHenselian K₁]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p] [CharP K₁ p]

local notation "K̃" => AlgebraicClosure K
local notation "K₁̃" => AlgebraicClosure K₁

omit [ValuativeRel K] [ValuativeRel K₁] [ValuativeExtension K K₁]
  [IsHenselian K] [IsHenselian K₁] in
/-- **Kuhlmann, §14.7, Lemma 14.28** (existence part): if `K₁ / K` is a finite purely
inseparable extension of fields of characteristic `p > 0` and `K₁(ϑ₁) / K₁` is an
Artin–Schreier extension with `ϑ₁ ^ p - ϑ₁ = a₁ ∈ K₁`, then there exist
`a ∈ K` and `ϑ ∈ K̃ \ K` with `ϑ ^ p - ϑ = a` such that `K₁(φ ϑ) = K₁(ϑ₁)`. -/
theorem exists_artinSchreier_of_isPurelyInseparable
    [FiniteDimensional K K₁] [IsPurelyInseparable K K₁]
    (φ : K̃ →ₐ[K] K₁̃) {a₁ : K₁} {ϑ₁ : K₁̃}
    (hϑ₁ : ϑ₁ ^ p - ϑ₁ = algebraMap K₁ K₁̃ a₁)
    (hmem : ϑ₁ ∉ (⊥ : IntermediateField K₁ K₁̃)) :
    ∃ (a : K) (ϑ : K̃),
      ϑ ^ p - ϑ = algebraMap K K̃ a ∧
      ϑ ∉ (⊥ : IntermediateField K K̃) ∧
      K₁⟮φ ϑ⟯ = K₁⟮ϑ₁⟯ := by
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : CharP K₁̃ p := charP_of_injective_algebraMap (algebraMap K₁ K₁̃).injective p
  have : Algebra.IsAlgebraic K K₁̃ := Algebra.IsAlgebraic.trans K K₁ K₁̃
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    have hz : IsIntegral K z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
    set f : K[X] := minpoly K z
    have hsplit : (f.map (algebraMap K K̃)).Splits := IsAlgClosed.splits _
    have hprod : f.map (algebraMap K K̃) =
        ((f.map (algebraMap K K̃)).roots.map fun r ↦ X - C r).prod := by
      simpa [f, Polynomial.leadingCoeff_map_of_injective (algebraMap K K̃).injective,
        (minpoly.monic hz).leadingCoeff] using hsplit.eq_prod_roots
    have hmap : f.map (algebraMap K K₁̃) =
        ((f.map (algebraMap K K̃)).roots.map fun r ↦ X - C (φ r)).prod := by
      have hcomp : φ.toRingHom.comp (algebraMap K K̃) = algebraMap K K₁̃ :=
        RingHom.ext fun c ↦ φ.commutes c
      conv_lhs => rw [← hcomp, ← Polynomial.map_map, hprod]
      change Polynomial.mapRingHom φ.toRingHom _ = _
      rw [map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ ↦ by simp)
    have heval : ((f.map (algebraMap K K̃)).roots.map fun r ↦ z - φ r).prod = 0 := by
      have h0 : (f.map (algebraMap K K₁̃)).eval z = 0 := by
        rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact minpoly.aeval K z
      rw [hmap, Polynomial.eval_multiset_prod, Multiset.map_map] at h0
      simpa [Function.comp] using h0
    obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp heval)
    exact ⟨r, (sub_eq_zero.mp hr).symm⟩
  obtain ⟨ν, -, hν⟩ := exists_pow_prime_pow_mem_range (K := K) (K₁ := K₁) (p := p)
  obtain ⟨a, ha⟩ := hν a₁
  set ϑ₀ : K₁̃ := ϑ₁ ^ (p ^ ν)
  have hϑ₀ : ϑ₀ ^ p - ϑ₀ = algebraMap K K₁̃ a := by
    have h1 : ϑ₀ ^ p - ϑ₀ = (ϑ₁ ^ p - ϑ₁) ^ (p ^ ν) := by
      dsimp only [ϑ₀]
      rw [sub_pow_prime_pow, ← pow_mul, ← pow_mul, mul_comm]
    rw [h1, hϑ₁, ← map_pow, ← ha, ← IsScalarTower.algebraMap_apply K K₁ K₁̃]
  obtain ⟨ϑ, hφϑ⟩ := hφ_surj ϑ₀
  have hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a := (RingHom.injective φ.toRingHom) (by
    change φ (ϑ ^ p - ϑ) = φ (algebraMap K K̃ a)
    rw [map_sub, map_pow, hφϑ, φ.commutes a, hϑ₀])
  have hϑ₀_mem : ϑ₀ ∉ (⊥ : IntermediateField K₁ K₁̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have hint : IsIntegral K₁ ϑ₁ := (Algebra.IsAlgebraic.isAlgebraic ϑ₁).isIntegral
    have hsep : (minpoly K₁ ϑ₁).Separable :=
      (artinSchreierPoly_separable a₁).of_dvd
        (minpoly.dvd K₁ ϑ₁ (by simp [artinSchreierPoly, hϑ₁]))
    have haev : aeval ϑ₁ (X ^ (p ^ ν) - C c) = 0 := by simp [hc, ϑ₀]
    have hmap_eq :
        (X ^ (p ^ ν) - C c).map (algebraMap K₁ K₁̃) = (X - C ϑ₁) ^ (p ^ ν) := by
      rw [sub_pow_prime_pow, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hc]
      dsimp only [ϑ₀]
      rw [map_pow]
    obtain ⟨k, -, hassoc⟩ :=
      (dvd_prime_pow (Polynomial.irreducible_X_sub_C ϑ₁).prime (p ^ ν)).mp
        (hmap_eq ▸ Polynomial.map_dvd (algebraMap K₁ K₁̃) (minpoly.dvd K₁ ϑ₁ haev))
    have heq : (minpoly K₁ ϑ₁).map (algebraMap K₁ K₁̃) = (X - C ϑ₁) ^ k :=
      (Polynomial.eq_of_monic_of_associated ((monic_X_sub_C ϑ₁).pow k)
        ((minpoly.monic hint).map _) hassoc.symm).symm
    have hsep' : ((X - C ϑ₁) ^ k).Separable := heq ▸ hsep.map
    have hk_eq : k = (minpoly K₁ ϑ₁).natDegree := by
      have := congrArg Polynomial.natDegree heq
      rw [Polynomial.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
      exact this.symm
    have hk_pos : 0 < k := hk_eq ▸ minpoly.natDegree_pos hint
    have hk_le1 : k ≤ 1 := by
      by_contra hk2; push Not at hk2
      have hdvd2 : (X - C ϑ₁) * (X - C ϑ₁) ∣ (X - C ϑ₁) ^ k := by
        rw [← sq]; exact pow_dvd_pow _ (Nat.succ_le_of_lt hk2)
      have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (hsep'.squarefree _ hdvd2)
      rw [natDegree_X_sub_C] at hdeg0; exact one_ne_zero hdeg0
    have hdeg1 : Module.finrank K₁ K₁⟮ϑ₁⟯ = 1 := by
      rw [IntermediateField.adjoin.finrank hint, ← hk_eq]; omega
    exact hmem
      ((IntermediateField.finrank_eq_one_iff.mp hdeg1) ▸ mem_adjoin_simple_self K₁ ϑ₁)
  have hϑ_mem : ϑ ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    refine hϑ₀_mem (IntermediateField.mem_bot.mpr ⟨algebraMap K K₁ c, ?_⟩)
    rw [← IsScalarTower.algebraMap_apply K K₁ K₁̃, ← φ.commutes c, hc, hφϑ]
  have hle : K₁⟮φ ϑ⟯ ≤ K₁⟮ϑ₁⟯ :=
    adjoin_simple_le_iff.mpr (hφϑ.symm ▸ pow_mem (mem_adjoin_simple_self K₁ ϑ₁) _)
  have hdeg₁ : Module.finrank K₁ K₁⟮φ ϑ⟯ = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier (a := algebraMap K K₁ a)
      (by rw [hφϑ, hϑ₀, IsScalarTower.algebraMap_apply K K₁ K₁̃])
      (hφϑ.symm ▸ hϑ₀_mem)).1
  have hdeg₂ : Module.finrank K₁ K₁⟮ϑ₁⟯ = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier hϑ₁ hmem).1
  have : FiniteDimensional K₁ K₁⟮ϑ₁⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ₁).isIntegral
  exact ⟨a, ϑ, hϑ, hϑ_mem,
    IntermediateField.eq_of_le_of_finrank_eq hle (hdeg₁.trans hdeg₂.symm)⟩

/-- **Kuhlmann, §14.7, Lemma 14.28** (independence part): if `K₁ / K` is a finite purely
inseparable extension of henselian valued fields of characteristic `p > 0` and `ϑ ∈ K̃ \ K`
with `ϑ ^ p - ϑ = a ∈ K` generates an independent Artin–Schreier defect extension
`K₁(φ ϑ) / K₁`, then `K(ϑ) / K` is also an independent Artin–Schreier defect
extension. -/
theorem isIndependentArtinSchreierDefect_of_isPurelyInseparable
    [FiniteDimensional K K₁] [IsPurelyInseparable K K₁]
    (φ : K̃ →ₐ[K] K₁̃) {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a)
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (hmem₁ : φ ϑ ∉ (⊥ : IntermediateField K₁ K₁̃))
    (himm₁ : IsImmediateIn K₁ K₁⟮φ ϑ⟯)
    (hind₁ : IsIndependentArtinSchreierDefect p (φ ϑ)) :
    IsImmediateIn K K⟮ϑ⟯ ∧ IsIndependentArtinSchreierDefect p ϑ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := absoluteValuativeRel K₁; have := absoluteValuativeExtension K₁
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : CharP K₁̃ p := charP_of_injective_algebraMap (algebraMap K₁ K₁̃).injective p
  have hcomap : ValuativeRel.comap φ.toRingHom = absoluteValuativeRel K := by
    let w : extensions K K̃ := ⟨ValuativeRel.comap φ.toRingHom, by
      let := ValuativeRel.comap φ.toRingHom
      exact ⟨fun x y ↦ by
        rw [ValuativeRel.comap_vle_iff]
        change φ (algebraMap K K̃ x) ≤ᵥ φ (algebraMap K K̃ y) ↔ _
        rw [φ.commutes x, φ.commutes y, IsScalarTower.algebraMap_apply K K₁ K₁̃ x,
          IsScalarTower.algebraMap_apply K K₁ K₁̃ y, (valuation K₁̃).vle_iff_le,
          ← mapValueGroupWithZero_valuation (A := K₁) (B := K₁̃),
          ← mapValueGroupWithZero_valuation (A := K₁) (B := K₁̃),
          (mapValueGroupWithZero_strictMono (A := K₁) (B := K₁̃)).le_iff_le,
          ← mapValueGroupWithZero_valuation (A := K) (B := K₁),
          ← mapValueGroupWithZero_valuation (A := K) (B := K₁),
          (mapValueGroupWithZero_strictMono (A := K) (B := K₁)).le_iff_le,
          ← (valuation K).vle_iff_le]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian K w).symm
  let : Algebra K̃ K₁̃ := RingHom.toAlgebra φ.toRingHom
  have hφ_ext : ValuativeExtension K̃ K₁̃ := ⟨fun x y ↦ by
    change (absoluteValuativeRel K₁).vle (φ x) (φ y) ↔ (absoluteValuativeRel K).vle x y
    rw [← hcomap, ValuativeRel.comap_vle_iff]; rfl⟩
  let m := mapValueGroupWithZero K̃ K₁̃
  have hm_val (x : K̃) : m (valuation K̃ x) = valuation K₁̃ (φ x) :=
    mapValueGroupWithZero_valuation (A := K̃) (B := K₁̃) x
  have hφϑ : (φ ϑ) ^ p - φ ϑ = algebraMap K₁ K₁̃ (algebraMap K K₁ a) := by
    rw [← map_pow, ← map_sub, hϑ, φ.commutes a, IsScalarTower.algebraMap_apply K K₁ K₁̃]
  have hidem₁ : IsIdempotentDistance p (φ ϑ) :=
    (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hφϑ hmem₁ himm₁).mp hind₁
  have hidem₁_pow (k : ℕ) :
      ∀ γ ∈ distance (φ ϑ), γ ^ (p ^ k) ∈ distance (φ ϑ) := by
    induction k with
    | zero => intro γ hγ; simpa using hγ
    | succ k ih => intro γ hγ; rw [pow_succ, pow_mul]; exact hidem₁ _ (ih γ hγ)
  obtain ⟨ν, -, hν⟩ := exists_pow_prime_pow_mem_range (K := K) (K₁ := K₁) (p := p)
  set a₀ : K := ∑ i ∈ Finset.range ν, a ^ (p ^ i)
  have hφϑ_pow : (φ ϑ) ^ (p ^ ν) = φ ϑ + algebraMap K K₁̃ a₀ := by
    have h1 := artinSchreier_pow_prime_pow (F := K₁̃)
      (show (φ ϑ) ^ p - φ ϑ = algebraMap K K₁̃ a by
        rw [← map_pow, ← map_sub, hϑ, φ.commutes]) ν
    simpa only [a₀, map_sum, map_pow] using h1
  have hdist (γ : ValueGroupWithZero K̃) : γ ∈ distance ϑ ↔ m γ ∈ distance (φ ϑ) := by
    constructor
    · intro h
      obtain ⟨t, ht⟩ := valuation_surjective (K := K₁̃) (m γ)
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (pow_pos hp.out.pos ν)
      let η : ValueGroupWithZero K₁̃ := valuation K₁̃ s
      have hη_pow : η ^ (p ^ ν) = m γ := by rw [← map_pow, hs, ht]
      have hη_mem : η ∈ distance (φ ϑ) := by
        rw [mem_distance_iff]; intro x; by_contra hlt; push Not at hlt
        obtain ⟨y, hy⟩ := hν x
        have hpow_lt : valuation K₁̃ (φ ϑ - algebraMap K₁ K₁̃ x) ^ (p ^ ν) < m γ := by
          rw [← hη_pow]
          exact pow_lt_pow_left₀ hlt zero_le (pow_ne_zero ν hp.out.ne_zero)
        have hpow_eq : valuation K₁̃ (φ ϑ - algebraMap K₁ K₁̃ x) ^ (p ^ ν) =
            m (valuation K̃ (ϑ - algebraMap K K̃ (y - a₀))) := by
          rw [← map_pow, sub_pow_prime_pow, hφϑ_pow, ← map_pow, ← hy,
            ← IsScalarTower.algebraMap_apply K K₁ K₁̃, hm_val]
          congr 1
          rw [map_sub, φ.commutes, map_sub]
          ring
        rw [hpow_eq] at hpow_lt
        exact not_lt_of_ge ((mapValueGroupWithZero_strictMono (A := K̃) (B := K₁̃)).monotone
          ((mem_distance_iff.mp h) (y - a₀))) hpow_lt
      exact hη_pow ▸ hidem₁_pow ν η hη_mem
    · intro h; rw [mem_distance_iff]; intro c
      refine (mapValueGroupWithZero_strictMono (A := K̃) (B := K₁̃)).le_iff_le.mp ?_
      rw [hm_val, map_sub, φ.commutes c, IsScalarTower.algebraMap_apply K K₁ K₁̃]
      exact (mem_distance_iff.mp h) (algebraMap K K₁ c)
  have hidem : IsIdempotentDistance p ϑ := fun γ hγ ↦
    (hdist (γ ^ p)).mpr (by rw [map_pow]; exact hidem₁ (m γ) ((hdist γ).mp hγ))
  have hno : ¬ ∃ γ, IsLeast (artinSchreierValueSet p a) γ := by
    rintro ⟨γ₀, hleast⟩
    obtain ⟨c₀, hc₀⟩ := hleast.1
    dsimp only at hc₀
    rcases eq_or_lt_of_le (one_le_of_mem_artinSchreierValueSet hϑ hmem hleast.1) with h1 | hgt1
    · let c₁ : K₁ := algebraMap K K₁ c₀
      have hsub1 :
          (φ ϑ - algebraMap K₁ K₁̃ c₁) ^ p - (φ ϑ - algebraMap K₁ K₁̃ c₁) =
            algebraMap K₁ K₁̃ (algebraMap K K₁ (a - (c₀ ^ p - c₀))) := by
        simp only [c₁, sub_pow_char, map_sub, map_pow]; linear_combination hφϑ
      have hv1 : valuation K₁̃ (φ ϑ - algebraMap K₁ K₁̃ c₁) = 1 :=
        valuation_eq_one_of_artinSchreier_eq_one (by
          rw [hsub1, ← mapValueGroupWithZero_valuation (A := K₁) (B := K₁̃),
            ← mapValueGroupWithZero_valuation (A := K) (B := K₁),
            hc₀, ← h1, map_one, map_one])
      obtain ⟨c₂, hc₂⟩ := no_least_valuation_sub_of_isImmediate hmem₁ himm₁ c₁
      have hv2 : valuation K₁̃ (φ ϑ - algebraMap K₁ K₁̃ c₂) < 1 := hv1 ▸ hc₂
      have hsub2 :
          (φ ϑ - algebraMap K₁ K₁̃ c₂) ^ p - (φ ϑ - algebraMap K₁ K₁̃ c₂) =
            algebraMap K₁ K₁̃ (algebraMap K K₁ a - (c₂ ^ p - c₂)) := by
        rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hφϑ
      have hlt1 : valuation K₁ (algebraMap K K₁ a - (c₂ ^ p - c₂)) < 1 :=
        (mapValueGroupWithZero_strictMono (A := K₁) (B := K₁̃)).lt_iff_lt.mp <| by
          rw [mapValueGroupWithZero_valuation, map_one, ← hsub2, sub_eq_add_neg]
          refine lt_of_le_of_lt
            (Valuation.map_add_le_max' (valuation K₁̃) _ _) (max_lt ?_ ?_)
          · change valuation K₁̃ _ < 1
            rw [map_pow]
            exact pow_lt_one₀ zero_le hv2 hp.out.ne_zero
          · change valuation K₁̃ _ < 1; rwa [Valuation.map_neg]
      exact not_lt_of_ge (one_le_of_mem_artinSchreierValueSet hφϑ hmem₁ ⟨c₂, rfl⟩) hlt1
    · have hv_pow (c : K) : valuation K̃ (ϑ - algebraMap K K̃ c) ^ p =
          mapValueGroupWithZero K K̃ (valuation K (a - (c ^ p - c))) := by
        have hgt : 1 < valuation K (a - (c ^ p - c)) := hgt1.trans_le (hleast.2 ⟨c, rfl⟩)
        have hsub : (ϑ - algebraMap K K̃ c) ^ p - (ϑ - algebraMap K K̃ c) =
            algebraMap K K̃ (a - (c ^ p - c)) := by
          rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ
        exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (by
          rw [hsub, ← mapValueGroupWithZero_valuation (A := K) (B := K̃),
            ← map_one (mapValueGroupWithZero K K̃)]
          exact mapValueGroupWithZero_strictMono hgt)).2.trans
            (by rw [hsub, ← mapValueGroupWithZero_valuation])
      have hmem_dist : valuation K̃ (ϑ - algebraMap K K̃ c₀) ∈ distance ϑ := by
        rw [mem_distance_iff]; intro c; by_contra hlt; push Not at hlt
        have hpow := pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero
        rw [hv_pow c, hv_pow c₀, hc₀] at hpow
        exact not_lt_of_ge ((mapValueGroupWithZero_strictMono (A := K) (B := K̃)).monotone
          (hleast.2 ⟨c, rfl⟩)) hpow
      have hmem_dist₁ :
          valuation K₁̃ (φ ϑ - algebraMap K₁ K₁̃ (algebraMap K K₁ c₀)) ∈
            distance (φ ϑ) := by
        have h1 := (hdist _).mp hmem_dist
        rwa [hm_val, map_sub, φ.commutes c₀,
          IsScalarTower.algebraMap_apply K K₁ K₁̃] at h1
      obtain ⟨c₁, hc₁⟩ :=
        no_least_valuation_sub_of_isImmediate hmem₁ himm₁ (algebraMap K K₁ c₀)
      exact not_lt_of_ge ((mem_distance_iff.mp hmem_dist₁) c₁) hc₁
  have himm : IsImmediateIn K K⟮ϑ⟯ := (artinSchreier_case3 hϑ hmem hno).1
  exact ⟨himm,
    (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mpr hidem⟩

/-- **Kuhlmann, §14.7, Lemma 14.28**: if `K₁ / K` is a finite purely inseparable extension of
henselian valued fields of characteristic `p > 0` and `K₁(ϑ₁) / K₁` is an independent
Artin–Schreier defect extension, then there exists an Artin–Schreier extension `K(ϑ) / K`
with `K₁(φ ϑ) = K₁(ϑ₁)`, and every such extension `K(ϑ) / K` is an independent
Artin–Schreier defect extension. -/
theorem lemma14_28
    [FiniteDimensional K K₁] [IsPurelyInseparable K K₁]
    (φ : K̃ →ₐ[K] K₁̃) {a₁ : K₁} {ϑ₁ : K₁̃}
    (hϑ₁ : ϑ₁ ^ p - ϑ₁ = algebraMap K₁ K₁̃ a₁)
    (hmem : ϑ₁ ∉ (⊥ : IntermediateField K₁ K₁̃))
    (himm : IsImmediateIn K₁ K₁⟮ϑ₁⟯)
    (hind : IsIndependentArtinSchreierDefect p ϑ₁) :
    (∃ (a : K) (ϑ : K̃),
      ϑ ^ p - ϑ = algebraMap K K̃ a ∧
      ϑ ∉ (⊥ : IntermediateField K K̃) ∧
      K₁⟮φ ϑ⟯ = K₁⟮ϑ₁⟯) ∧
    ∀ (a : K) (ϑ : K̃),
      ϑ ^ p - ϑ = algebraMap K K̃ a →
      ϑ ∉ (⊥ : IntermediateField K K̃) →
      K₁⟮φ ϑ⟯ = K₁⟮ϑ₁⟯ →
      IsImmediateIn K K⟮ϑ⟯ ∧ IsIndependentArtinSchreierDefect p ϑ := by
  refine ⟨exists_artinSchreier_of_isPurelyInseparable φ hϑ₁ hmem,
    fun a ϑ hϑ hϑ_mem heq ↦ ?_⟩
  have hmem₁ : φ ϑ ∉ (⊥ : IntermediateField K₁ K₁̃) := fun hbot ↦
    hmem ((heq.symm.trans (le_antisymm (adjoin_simple_le_iff.mpr hbot) bot_le)) ▸
      mem_adjoin_simple_self K₁ ϑ₁)
  have himm₁ : IsImmediateIn K₁ K₁⟮φ ϑ⟯ := heq.symm ▸ himm
  have hφϑ : (φ ϑ) ^ p - φ ϑ = algebraMap K₁ K₁̃ (algebraMap K K₁ a) := by
    rw [← map_pow, ← map_sub, hϑ, φ.commutes a, IsScalarTower.algebraMap_apply K K₁ K₁̃]
  have hind₁ : IsIndependentArtinSchreierDefect p (φ ϑ) := by
    rw [isIndependentArtinSchreierDefect_iff_isIdempotentDistance hφϑ hmem₁ himm₁]
    let := absoluteValuativeRel K₁
    have hidem : IsIdempotentDistance p ϑ₁ :=
      (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ₁ hmem himm).mp hind
    have hdist_eq : distance (φ ϑ) = distance ϑ₁ :=
      distance_eq_of_artinSchreier_adjoin_eq hϑ₁ hφϑ hmem heq.symm
    intro γ hγ
    rw [hdist_eq] at hγ ⊢
    exact hidem γ hγ
  exact isIndependentArtinSchreierDefect_of_isPurelyInseparable
    φ hϑ hϑ_mem hmem₁ himm₁ hind₁

end Lemma14_28

end ValuativeRel
