/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierImmediate
public import ValuationTheory.Tame.Diameter

/-!
# Classification of Artin–Schreier defect extensions (Kuhlmann, §14.3)

For a henselian valued field `(K, v)` of characteristic `p > 0`, we formalize Kuhlmann's
classification of Artin–Schreier defect extensions into dependent and independent extensions
(Lemma 14.14, Proposition 14.15, Corollary 14.16).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.3 (Lemma 14.14, Proposition 14.15,
  Corollary 14.16).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma14_14

variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

private theorem zpow_apply_eq_self {F E : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} {y : E} (h : σ y = y) (n : ℤ) : (σ ^ n) y = y := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
  | pred k ih =>
    have hinv : σ⁻¹ y = y := by conv_lhs => rw [← h]; exact σ.symm_apply_apply y
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

/-- **Kuhlmann, §14.3, (14.4)**: if `ϑ, ϑ' ∈ K̃` both generate the same Artin–Schreier extension
`K(ϑ) = K(ϑ')` of `K` with `ϑ ^ p - ϑ, ϑ' ^ p - ϑ' ∈ K`, then `ϑ' = i * ϑ + c` for some
`1 ≤ i ≤ p - 1` and `c ∈ K`. -/
theorem artinSchreier_generator_eq_mul_add {a a' : K} {ϑ ϑ' : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hϑ' : ϑ' ^ p - ϑ' = algebraMap K K̃ a')
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) (heq : K⟮ϑ⟯ = K⟮ϑ'⟯) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ p - 1 ∧ ∃ c : K, ϑ' = (i : K̃) * ϑ + algebraMap K K̃ c := by
  have : CharP K⟮ϑ⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮ϑ⟯).injective p
  have : IsGalois K K⟮ϑ⟯ := isGalois_adjoin_artinSchreier hϑ
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have hint : IsIntegral K ϑ := (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  have : FiniteDimensional K K⟮ϑ⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hcard : Nat.card (K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯) = p := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have : Nontrivial (K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯) :=
    Finite.one_lt_card_iff_nontrivial.mp (hcard.symm ▸ hp.out.one_lt)
  obtain ⟨σ, hσ1⟩ := exists_ne (1 : K⟮ϑ⟯ ≃ₐ[K] K⟮ϑ⟯)
  let ϑ₀ : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  let ϑ₀' : K⟮ϑ⟯ := ⟨ϑ', heq ▸ mem_adjoin_simple_self K ϑ'⟩
  obtain ⟨j, hj⟩ := artinSchreier_eq_add_zmod (x := σ ϑ₀) (y := ϑ₀) (by
    rw [← map_pow, ← map_sub, show ϑ₀ ^ p - ϑ₀ = algebraMap K K⟮ϑ⟯ a from Subtype.ext hϑ,
      σ.commutes])
  obtain ⟨k, hk⟩ := artinSchreier_eq_add_zmod (x := σ ϑ₀') (y := ϑ₀') (by
    rw [← map_pow, ← map_sub, show ϑ₀' ^ p - ϑ₀' = algebraMap K K⟮ϑ⟯ a' from Subtype.ext hϑ',
      σ.commutes])
  have hj0 : j ≠ 0 := fun hj0 ↦ hσ1 <| AlgEquiv.ext fun x ↦
    congrArg (fun f : K⟮ϑ⟯ →ₐ[K] K⟮ϑ⟯ ↦ f x) <|
      (IntermediateField.adjoin.powerBasis hint).algHom_ext (f := σ.toAlgHom) (g := AlgHom.id K _)
        (by change σ ϑ₀ = ϑ₀; rw [hj, hj0, map_zero, add_zero])
  have hk0 : k ≠ 0 := fun hk0 ↦ by
    have hfix' : σ ϑ₀' = ϑ₀' := by rw [hk, hk0, map_zero, add_zero]
    have hle : K⟮ϑ'⟯ ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)).map K⟮ϑ⟯.val :=
      adjoin_simple_le_iff.mpr ⟨ϑ₀', (IntermediateField.mem_fixedField_iff _ _).mpr
        (by rintro _ ⟨n, rfl⟩; exact zpow_apply_eq_self hfix' n), rfl⟩
    refine hσ1 (AlgEquiv.ext fun x ↦ ?_)
    have hx : x.1 ∈ (IntermediateField.fixedField (Subgroup.zpowers σ)).map K⟮ϑ⟯.val :=
      hle (heq ▸ x.2)
    obtain ⟨y, hy, hyx⟩ := hx
    rw [← (Subtype.ext hyx : y = x)]
    exact (IntermediateField.mem_fixedField_iff _ _).mp hy σ (Subgroup.mem_zpowers σ)
  let iz : ZMod p := k * j⁻¹
  have hiz0 : iz ≠ 0 := mul_ne_zero hk0 (inv_ne_zero hj0)
  let i : ℕ := iz.val
  have hi_pos : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hiz0 (by
    change iz.val = 0 at h0; rw [← ZMod.natCast_zmod_val iz, h0, Nat.cast_zero])
  let x : K⟮ϑ⟯ := ϑ₀' - (i : K⟮ϑ⟯) * ϑ₀
  have hσx : σ x = x := by
    have hiz_cast : (i : K⟮ϑ⟯) = ZMod.castHom (dvd_refl p) K⟮ϑ⟯ iz := by
      rw [← ZMod.natCast_zmod_val iz, map_natCast]
    simp only [x, map_sub, map_mul, map_natCast, hk, hj]; rw [hiz_cast]
    have hmul : ZMod.castHom (dvd_refl p) K⟮ϑ⟯ iz * ZMod.castHom (dvd_refl p) K⟮ϑ⟯ j =
        ZMod.castHom (dvd_refl p) K⟮ϑ⟯ k := by
      rw [← map_mul, show iz * j = k by simp [iz, inv_mul_cancel_right₀ hj0]]
    linear_combination -hmul
  have hH_card : Nat.card (Subgroup.zpowers σ) = p := by
    refine (hp.out.eq_one_or_self_of_dvd _ (hcard ▸ Subgroup.card_subgroup_dvd_card _)).resolve_left
      fun h1 ↦ hσ1 ?_
    have := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact congrArg Subtype.val
      (Subsingleton.elim ⟨σ, Subgroup.mem_zpowers σ⟩ (1 : Subgroup.zpowers σ))
  have hfix_bot : IntermediateField.fixedField (Subgroup.zpowers σ) = ⊥ := by
    rw [← IntermediateField.finrank_eq_one_iff]
    have hmul :=
      Module.finrank_mul_finrank K (IntermediateField.fixedField (Subgroup.zpowers σ)) K⟮ϑ⟯
    rw [IntermediateField.finrank_fixedField_eq_card, hH_card, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by simpa using hmul)
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (show x ∈ (⊥ : IntermediateField K K⟮ϑ⟯) by
    rw [← hfix_bot, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, rfl⟩; exact zpow_apply_eq_self hσx n)
  refine ⟨i, hi_pos, Nat.le_sub_one_of_lt iz.val_lt, c, ?_⟩
  have hval : algebraMap K K̃ c = ϑ' - (i : K̃) * ϑ := congrArg Subtype.val hc
  linear_combination -hval

/-- **Kuhlmann, §14.3, Lemma 14.14**: the distance `distance ϑ` of an Artin–Schreier generator `ϑ`
over `K` depends only on the extension `K(ϑ) / K`, not on the choice of Artin–Schreier
generator. -/
theorem distance_eq_of_artinSchreier_adjoin_eq [ValuativeRel (AlgebraicClosure K)]
    {a a' : K} {ϑ ϑ' : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hϑ' : ϑ' ^ p - ϑ' = algebraMap K K̃ a')
    (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) (heq : K⟮ϑ⟯ = K⟮ϑ'⟯) :
    distance ϑ' = distance ϑ := by
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  obtain ⟨i, hi1, hile, c, rfl⟩ := artinSchreier_generator_eq_mul_add hϑ hϑ' hmem heq
  have hi_ne : (i : K) ≠ 0 := fun h0 ↦ by
    have : p ≤ i := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p i).mp h0)
    have := hp.out.pos; omega
  have hi_ne' : (i : K̃) ≠ 0 := by
    rw [← map_natCast (algebraMap K K̃)]; exact (map_ne_zero (algebraMap K K̃)).mpr hi_ne
  have hvi : valuation K̃ (i : K̃) = 1 := by
    have hiz : (i : ZMod p) ≠ 0 := fun h0 ↦ hi_ne
      ((CharP.cast_eq_zero_iff K p i).mpr ((ZMod.natCast_eq_zero_iff i p).mp h0))
    have hpow : (i : K̃) ^ (p - 1) = 1 := by
      simpa [map_pow, map_natCast, map_one] using
        congrArg (ZMod.castHom (dvd_refl p) K̃) (ZMod.pow_card_sub_one_eq_one hiz)
    have hvpow : valuation K̃ (i : K̃) ^ (p - 1) = 1 := by rw [← map_pow, hpow, map_one]
    have hp1 : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
    rcases lt_trichotomy (valuation K̃ (i : K̃)) 1 with hlt | heq | hgt
    · exact ((pow_lt_one₀ zero_le hlt hp1).ne hvpow).elim
    · exact heq
    · exact ((one_lt_pow₀ hgt hp1).ne' hvpow).elim
  ext γ; change γ ∈ distance _ ↔ γ ∈ distance _; simp only [mem_distance_iff]
  refine ⟨fun h b ↦ ?_, fun h b ↦ ?_⟩
  · have h1 := h ((i : K) * b + c)
    rw [show (i : K̃) * ϑ + algebraMap K K̃ c - algebraMap K K̃ ((i : K) * b + c) =
        (i : K̃) * (ϑ - algebraMap K K̃ b) by rw [map_add, map_mul, map_natCast]; ring,
      map_mul, hvi, one_mul] at h1
    exact h1
  · have h1 := h ((i : K)⁻¹ * (b - c))
    rwa [show (i : K̃) * ϑ + algebraMap K K̃ c - algebraMap K K̃ b =
        (i : K̃) * (ϑ - algebraMap K K̃ ((i : K)⁻¹ * (b - c))) by
      rw [map_mul, map_inv₀, map_natCast, map_sub, mul_sub, ← mul_assoc,
        mul_inv_cancel₀ hi_ne', one_mul]; ring, map_mul, hvi, one_mul]

end Lemma14_14

/-- An intermediate field `L` of `K̃ / K` is immediate over a henselian valued field `(K, v)`
with respect to the unique extension of `v` to `K̃`. (Kuhlmann, Lemma 14.14) -/
abbrev IsImmediateIn (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (L : IntermediateField K (AlgebraicClosure K)) : Prop :=
  letI := absoluteValuativeRel K
  haveI : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  haveI : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  ValuativeExtension.IsImmediate K L

section PurelyInseparableImmediate

variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- If `η ^ p = d ∈ K` and `η ∉ K` in characteristic `p`, then `[K(η) : K] = p`.
(Kuhlmann, Lemma 14.14) -/
theorem finrank_adjoin_eq_prime_of_pow_mem {d : K} {η : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃)) :
    Module.finrank K K⟮η⟯ = p := by
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have haeval : aeval η (X ^ p - C d) = 0 := by simp [hη]
  have hint : IsIntegral K η := ⟨X ^ p - C d, (monic_X_pow p).sub_of_left (by
    rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)), haeval⟩
  have hmap_eq : (X ^ p - C d).map (algebraMap K K̃) = (X - C η) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hη, map_pow]
  obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C η).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap K K̃) (minpoly.dvd K η haeval))
  have heq : (minpoly K η).map (algebraMap K K̃) = (X - C η) ^ k :=
    (Polynomial.eq_of_monic_of_associated ((monic_X_sub_C η).pow k) ((minpoly.monic hint).map _)
      hassoc.symm).symm
  have hk_eq : k = (minpoly K η).natDegree := by
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
    exact this.symm
  have hk_p : k = p := by
    by_contra hne
    have hcop : Nat.Coprime k p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hk_eq ▸ minpoly.natDegree_pos hint)
        (lt_of_le_of_ne hk_le hne))).symm
    have h0 := congrArg (fun q : K̃[X] ↦ q.coeff 0) heq
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero ((X - C η) ^ k), eval_pow,
      eval_sub, eval_X, eval_C, zero_sub, neg_pow] at h0
    let c : K := (-1) ^ k * (minpoly K η).coeff 0
    have hc : algebraMap K K̃ c = η ^ k := by
      simp only [c, map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hbez := Nat.gcd_eq_gcd_ab k p; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    refine hmem (IntermediateField.mem_bot.mpr ⟨c ^ Nat.gcdA k p * d ^ Nat.gcdB k p, ?_⟩)
    rw [map_mul, map_zpow₀, map_zpow₀, hc, ← hη, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul, ← zpow_add₀ (fun h0 : η = 0 ↦ hmem (h0.symm ▸ zero_mem _)), ← hbez, zpow_one]
  rw [IntermediateField.adjoin.finrank hint, ← hk_eq, hk_p]

private theorem valuation_prod_sub_lt {F : Type*} [Field F] [ValuativeRel F]
    {η c : F} (s : Multiset F) (hs : ∀ β ∈ s, valuation F (η - c) < valuation F (η - β)) :
    valuation F ((s.map (η - ·)).prod - (s.map (c - ·)).prod) <
      valuation F (s.map (η - ·)).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons β s ih =>
    have hβ := hs β (Multiset.mem_cons_self β s)
    have ih' := ih fun γ hγ ↦ hs γ (Multiset.mem_cons_of_mem hγ)
    have hB : valuation F (c - β) = valuation F (η - β) := by
      rw [show c - β = (η - β) - (η - c) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation F) hβ
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [show (η - β) * (s.map (η - ·)).prod - (c - β) * (s.map (c - ·)).prod = (η - c) *
        (s.map (η - ·)).prod + (c - β) * ((s.map (η - ·)).prod - (s.map (c - ·)).prod) by ring]
    refine lt_of_le_of_lt (Valuation.map_add_le_max' (valuation F) _ _) (max_lt ?_ ?_)
    · change valuation F _ < _; rw [map_mul, map_mul]
      exact mul_lt_mul_of_pos_right hβ (lt_of_le_of_lt zero_le ih')
    · change valuation F _ < _; rw [map_mul, map_mul, hB]
      exact mul_lt_mul_of_pos_left ih' (lt_of_le_of_lt zero_le hβ)

/-- If `(K, v)` is henselian of characteristic `p > 0`, `η ∈ K̃ \ K` satisfies `η ^ p ∈ K`, and
`{ v(η - b) | b ∈ K }` has no multiplicative least element (additive: no maximum), then
`K(η) / K` is an immediate extension (used in Kuhlmann, §14.3, Proposition 14.15). -/
theorem isImmediate_adjoin_of_pow_mem_of_no_least [ValuativeRel K] [IsHenselian K]
    {d : K} {η : K̃} (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (hno : letI := absoluteValuativeRel K
      ∀ b : K, ∃ b₁ : K,
        valuation K̃ (η - algebraMap K K̃ b₁) < valuation K̃ (η - algebraMap K K̃ b)) :
    IsImmediateIn K K⟮η⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮η⟯ K̃)
  have hKL : ValuativeExtension K K⟮η⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮η⟯
  have : ValuativeExtension K⟮η⟯ K̃ := ValuativeExtension.of_comap K⟮η⟯ _
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hfix : ∀ σ : K̃ ≃ₐ[K] K̃, σ η = η := fun σ ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p)
    (by rw [sub_pow_char, ← map_pow, hη, σ.commutes, sub_self]))
  have happrox_root : ∀ β : K̃, Module.finrank K K⟮β⟯ < p →
      ∃ c : K, valuation K̃ (η - algebraMap K K̃ c) < valuation K̃ (η - β) := fun β hβdeg ↦ by
    have : FiniteDimensional K K⟮β⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic β).isIntegral
    have hax := valuation_sub_inv_finrank_mul_trace_le_diameter β (by
      rw [ringChar_residueField]; exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hβdeg)
    set c₀ : K := (Module.finrank K K⟮β⟯ : K)⁻¹ *
      Algebra.trace K K⟮β⟯ ⟨β, mem_adjoin_simple_self K β⟩
    have hdiam : diameter β ≤ valuation K̃ (η - β) := diameter_le_iff.mpr fun σ ↦ by
      have hσ := valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
        ((IntermediateField.topEquiv.trans σ).trans IntermediateField.topEquiv.symm)
          ⟨η - β, trivial⟩
      rw [show β - σ β = σ (η - β) - (η - β) by rw [map_sub, hfix σ]; ring]
      exact Valuation.map_sub_le (valuation K̃) hσ.le le_rfl
    obtain ⟨c₁, hc₁⟩ := hno c₀
    exact ⟨c₁, lt_of_lt_of_le hc₁ (by
      rw [show η - algebraMap K K̃ c₀ = (η - β) + (β - algebraMap K K̃ c₀) by ring]
      exact (Valuation.map_add_le_max' (valuation K̃) _ _).trans (max_le le_rfl (hax.trans hdiam)))⟩
  have happrox_poly : ∀ g : K[X], g ≠ 0 → g.natDegree < p →
      ∃ c : K, valuation K̃ (aeval η g - algebraMap K K̃ (g.eval c)) <
        valuation K̃ (aeval η g) := fun g hg0 hgdeg ↦ by
    have hsplit : (g.map (algebraMap K K̃)).Splits := IsAlgClosed.splits _
    set s : Multiset K̃ := (g.map (algebraMap K K̃)).roots
    have hroots :
        ∀ β ∈ s, ∃ c : K, valuation K̃ (η - algebraMap K K̃ c) < valuation K̃ (η - β) :=
      fun β hβ ↦ happrox_root β (by
        rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic β).isIntegral]
        have haev : aeval β g = 0 := by
          rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots (Polynomial.map_ne_zero hg0)).mp hβ
        exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd K β haev) hg0) hgdeg)
    obtain ⟨c, hc⟩ :
        ∃ c : K, ∀ β ∈ s, valuation K̃ (η - algebraMap K K̃ c) < valuation K̃ (η - β) := by
      classical
      by_cases hs : s.toFinset.Nonempty
      · choose f hf using fun (β : s.toFinset) ↦ hroots β.1 (Multiset.mem_toFinset.mp β.2)
        obtain ⟨β₀, -, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hs)
          (fun β ↦ valuation K̃ (η - algebraMap K K̃ (f β)))
        refine ⟨f β₀, fun β hβ ↦ lt_of_le_of_lt ?_ (hf ⟨β, Multiset.mem_toFinset.mpr hβ⟩)⟩
        rw [← hmin]; exact Finset.inf'_le _ (Finset.mem_attach _ _)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨0, fun β hβ ↦ (by simpa [hs] using Multiset.mem_toFinset.mpr hβ)⟩
    have hval_eval (x : K̃) : (g.map (algebraMap K K̃)).eval x =
        algebraMap K K̃ g.leadingCoeff * (s.map (x - ·)).prod := by
      conv_lhs =>
        rw [hsplit.eq_prod_roots,
          Polynomial.leadingCoeff_map_of_injective (algebraMap K K̃).injective]
      simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, s]
    refine ⟨c, ?_⟩
    rw [aeval_def, eval₂_eq_eval_map, ← Polynomial.eval_map_apply, hval_eval, hval_eval,
      ← mul_sub, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (valuation_prod_sub_lt s hc)
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (by simp [hg0])))
  have hdeg : Module.finrank K K⟮η⟯ = p := finrank_adjoin_eq_prime_of_pow_mem hη hmem
  have hint : IsIntegral K η := (Algebra.IsAlgebraic.isAlgebraic η).isIntegral
  have happrox_elem : ∀ x : K⟮η⟯, x ≠ 0 →
      ∃ y : K, valuation K⟮η⟯ (x - algebraMap K K⟮η⟯ y) < valuation K⟮η⟯ x := fun x hx0 ↦ by
    let pb := IntermediateField.adjoin.powerBasis hint
    let g : K[X] := ∑ i : Fin pb.dim, C (pb.basis.repr x i) * X ^ (i : ℕ)
    have hgx : aeval η g = x.1 := by
      simpa [g, map_sum, PowerBasis.coe_basis, Algebra.smul_def, aeval_X, aeval_C, pb,
        IntermediateField.adjoin.powerBasis_gen] using congrArg Subtype.val (pb.basis.sum_repr x)
    have hg0 : g ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (by rw [← hgx, h0, map_zero]; rfl))
    have hgdeg : g.natDegree < p := by
      have hdim : pb.dim = p := by rw [← pb.finrank, hdeg]
      have hle : g.natDegree ≤ p - 1 := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (hdim ▸ i.isLt))
      have := hp.out.pos; omega
    obtain ⟨c, hc⟩ := happrox_poly g hg0 hgdeg
    refine ⟨g.eval c, (ValuativeExtension.mapValueGroupWithZero_strictMono
      (A := K⟮η⟯) (B := K̃)).lt_iff_lt.mp ?_⟩
    simpa [ValuativeExtension.mapValueGroupWithZero_valuation, hgx] using hc
  refine ⟨fun γ ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := valuation_surjective (K := K⟮η⟯) γ
    rcases eq_or_ne x 0 with rfl | hx0
    · exact ⟨0, by simp⟩
    · obtain ⟨y, hy⟩ := happrox_elem x hx0
      refine ⟨valuation K y, ?_⟩
      rw [ValuativeExtension.mapValueGroupWithZero_valuation,
        show algebraMap K K⟮η⟯ y = x - (x - algebraMap K K⟮η⟯ y) by ring]
      exact Valuation.map_sub_eq_of_lt_left (valuation K⟮η⟯) hy
  · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    rcases eq_or_ne x.1 0 with hx0 | hx0
    · exact ⟨0, by rw [map_zero, show x = 0 from Subtype.ext hx0, map_zero]⟩
    · obtain ⟨z, hz⟩ := happrox_elem x.1 hx0
      have hzv : valuation K z ≤ 1 := by
        have heq : valuation K⟮η⟯ (algebraMap K K⟮η⟯ z) = valuation K⟮η⟯ x.1 := by
          rw [show algebraMap K K⟮η⟯ z = x.1 - (x.1 - algebraMap K K⟮η⟯ z) by ring]
          exact Valuation.map_sub_eq_of_lt_left (valuation K⟮η⟯) hz
        rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮η⟯)] at heq
        exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
          (B := K⟮η⟯)).le_iff_le.mp (by rw [map_one, heq]; exact x.2)
      refine ⟨IsLocalRing.residue 𝒪[K] ⟨z, hzv⟩, ?_⟩
      rw [← sub_eq_zero]
      change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮η⟯])
        (IsLocalRing.residue 𝒪[K] ⟨z, hzv⟩) - IsLocalRing.residue 𝒪[K⟮η⟯] x = 0
      rw [IsLocalRing.ResidueField.map_residue, ← map_sub, IsLocalRing.residue_eq_zero_iff,
        mem_maximalIdeal_iff_valuation_lt_one]
      change valuation K⟮η⟯ (algebraMap K K⟮η⟯ z - x.1) < 1
      rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le hz x.2

end PurelyInseparableImmediate

section Classification

variable {K : Type u} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- Approximation equivalence `ϑ ~_K η` (Kuhlmann, §14.3): `v(ϑ - η) ∈ distance ϑ` and
`v(ϑ - η) < v(ϑ - c)` for all `c ∈ K` (multiplicative convention). -/
def ApproxEquiv [ValuativeRel (AlgebraicClosure K)] (ϑ η : K̃) : Prop :=
  valuation K̃ (ϑ - η) ∈ distance ϑ ∧
    ∀ c : K, valuation K̃ (ϑ - η) < valuation K̃ (ϑ - algebraMap K K̃ c)

/-- A **dependent** Artin–Schreier defect extension (Kuhlmann, §14.3, (14.5)): there exists an
immediate purely inseparable degree-`p` extension `K(η) / K` with `η ^ p ∈ K` and `ϑ ~_K η`. -/
def IsDependentArtinSchreierDefect (p : ℕ) [ValuativeRel K] [IsHenselian K] (ϑ : K̃) : Prop :=
  ∃ η : K̃, η ∉ (⊥ : IntermediateField K K̃) ∧ η ^ p ∈ Set.range (algebraMap K K̃) ∧
    IsImmediateIn K K⟮η⟯ ∧ (letI := absoluteValuativeRel K; ApproxEquiv ϑ η)

/-- An **independent** Artin–Schreier defect extension (Kuhlmann, §14.3): not dependent. -/
def IsIndependentArtinSchreierDefect (p : ℕ) [ValuativeRel K] [IsHenselian K] (ϑ : K̃) : Prop :=
  ¬ IsDependentArtinSchreierDefect p ϑ

/-- Multiplicative **idempotence** of the distance (`p · dist = dist` additively,
Kuhlmann, §14.3, Proposition 14.15): `γ ∈ distance ϑ → γ ^ p ∈ distance ϑ`. -/
def IsIdempotentDistance (p : ℕ) [ValuativeRel (AlgebraicClosure K)] (ϑ : K̃) : Prop :=
  ∀ γ : ValueGroupWithZero K̃, γ ∈ distance ϑ → γ ^ p ∈ distance ϑ

private theorem no_least_valuation_sub_of_isImmediate_artinSchreier [ValuativeRel K] [IsHenselian K]
    {a : K} {ϑ : K̃} (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮ϑ⟯) :
    letI := absoluteValuativeRel K
    ∀ c : K, ∃ c₁ : K,
      valuation K̃ (ϑ - algebraMap K K̃ c₁) < valuation K̃ (ϑ - algebraMap K K̃ c) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have hno_val : ¬ ∃ γ, IsLeast (artinSchreierValueSet p a) γ := by
    rintro ⟨γ, hleast⟩
    rcases eq_or_lt_of_le (one_le_of_mem_artinSchreierValueSet hϑ hmem hleast.1) with h1 | hgt
    · obtain ⟨-, -, _, _, _, _, _, hf⟩ := artinSchreier_case1 hϑ hmem (h1 ▸ hleast)
      have hf1 :=
        (ValuativeExtension.isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm).2
      exact hp.out.ne_one (hf.symm.trans hf1)
    · have hdef := (artinSchreier_case2 hϑ hmem ⟨γ, hleast, hgt⟩).1
      have : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
      exact hp.out.ne_one
        (hdeg.symm.trans (finrank_eq_one_of_isImmediate_of_isDefectlessIn K K⟮ϑ⟯ himm hdef))
  have hv_pow (c : K) : valuation K̃ (ϑ - algebraMap K K̃ c) ^ p =
      ValuativeExtension.mapValueGroupWithZero K K̃ (valuation K (a - (c ^ p - c))) := by
    have hgt1 : 1 < valuation K (a - (c ^ p - c)) :=
      lt_of_le_of_ne (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨c, rfl⟩) fun h1 ↦
        hno_val ⟨1, ⟨c, h1.symm⟩, fun _ hγ ↦ one_le_of_mem_artinSchreierValueSet hϑ hmem hγ⟩
    have h1 : (ϑ - algebraMap K K̃ c) ^ p - (ϑ - algebraMap K K̃ c) =
        algebraMap K K̃ (a - (c ^ p - c)) := by
      rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination hϑ
    exact (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (by
      rw [h1, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K̃),
        ← map_one (ValuativeExtension.mapValueGroupWithZero K K̃)]
      exact ValuativeExtension.mapValueGroupWithZero_strictMono hgt1)).2.trans
        (by rw [h1, ← ValuativeExtension.mapValueGroupWithZero_valuation])
  intro c
  have hex : ∃ c₁ : K, valuation K (a - (c₁ ^ p - c₁)) < valuation K (a - (c ^ p - c)) := by
    by_contra hall; push Not at hall
    exact hno_val ⟨_, ⟨c, rfl⟩, by rintro _ ⟨c₁, rfl⟩; exact hall c₁⟩
  obtain ⟨c₁, hc₁⟩ := hex; refine ⟨c₁, ?_⟩; by_contra hge; push Not at hge
  have hpow := pow_le_pow_left₀ zero_le hge p; rw [hv_pow c, hv_pow c₁] at hpow
  exact not_lt_of_ge hpow (ValuativeExtension.mapValueGroupWithZero_strictMono hc₁)

/-- **Kuhlmann, §14.3, Proposition 14.15**: an Artin–Schreier defect extension `K(ϑ) / K` of a
henselian valued field `(K, v)` of characteristic `p > 0` is independent if and only if its
distance `distance ϑ` is idempotent (`γ ∈ distance ϑ → γ ^ p ∈ distance ϑ`). -/
theorem isIndependentArtinSchreierDefect_iff_isIdempotentDistance [ValuativeRel K] [IsHenselian K]
    {a : K} {ϑ : K̃} (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮ϑ⟯) :
    IsIndependentArtinSchreierDefect p ϑ ↔
      (letI := absoluteValuativeRel K; IsIdempotentDistance p ϑ) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hno := no_least_valuation_sub_of_isImmediate_artinSchreier hϑ hmem himm
  rw [IsIndependentArtinSchreierDefect, ← not_iff_not, not_not]
  constructor
  · rintro ⟨η, -, ⟨d, hd⟩, -, hγ_mem, -⟩ hidem
    have hpow : valuation K̃ (ϑ - η) ^ p = valuation K̃ (ϑ - algebraMap K K̃ (d - a)) := by
      rw [← map_pow, sub_pow_char, ← hd]; congr 1; rw [map_sub]; linear_combination hϑ
    obtain ⟨c₁, hc₁⟩ := hno (d - a); exact not_lt_of_ge (hidem _ hγ_mem c₁) (hpow ▸ hc₁)
  · intro hnid
    simp only [IsIdempotentDistance, mem_distance_iff, not_forall, not_le] at hnid
    obtain ⟨γ, hγ, c, hc⟩ := hnid
    obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K K̃ (a + c)) hp.out.pos
    have hdiff_pow : (ϑ - η) ^ p = ϑ - algebraMap K K̃ c := by
      rw [sub_pow_char, hη, map_add]; linear_combination hϑ
    have hv_lt_γ : valuation K̃ (ϑ - η) < γ := by
      by_contra hge; push Not at hge; have := pow_le_pow_left₀ zero_le hge p
      rw [← map_pow, hdiff_pow] at this; exact not_lt_of_ge this hc
    have hv_lt : ∀ b : K, valuation K̃ (ϑ - η) < valuation K̃ (ϑ - algebraMap K K̃ b) :=
      fun b ↦ lt_of_lt_of_le hv_lt_γ (hγ b)
    have hη_mem : η ∉ (⊥ : IntermediateField K K̃) := fun h ↦ by
      obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp h; exact lt_irrefl _ (hb ▸ hv_lt b)
    have hno_η : ∀ b : K, ∃ b₁ : K,
        valuation K̃ (η - algebraMap K K̃ b₁) < valuation K̃ (η - algebraMap K K̃ b) := fun b ↦ by
      have heq (x : K) :
          valuation K̃ (η - algebraMap K K̃ x) = valuation K̃ (ϑ - algebraMap K K̃ x) := by
        rw [show η - algebraMap K K̃ x = (ϑ - algebraMap K K̃ x) - (ϑ - η) by ring]
        exact Valuation.map_sub_eq_of_lt_left (valuation K̃) (hv_lt x)
      obtain ⟨b₁, hb₁⟩ := hno b; exact ⟨b₁, by rwa [heq b₁, heq b]⟩
    exact ⟨η, hη_mem, ⟨a + c, hη.symm⟩,
      isImmediate_adjoin_of_pow_mem_of_no_least hη hη_mem hno_η,
      fun b ↦ (hv_lt b).le, hv_lt⟩

/-- **Kuhlmann, §14.3, Corollary 14.16**: if `(K, v)` admits no proper immediate purely inseparable
extension in `K̃`, then every Artin–Schreier defect extension of `K` is independent. -/
theorem isIndependentArtinSchreierDefect_of_no_proper_immediate_purelyInseparable
    [ValuativeRel K] [IsHenselian K]
    (hno : ∀ L : IntermediateField K K̃, IsPurelyInseparable K L → IsImmediateIn K L → L = ⊥)
    (ϑ : K̃) : IsIndependentArtinSchreierDefect p ϑ := by
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : ExpChar K p := ExpChar.prime hp.out
  rintro ⟨η, hη_mem, ⟨d, hd⟩, himm_η, -⟩
  have hpi : IsPurelyInseparable K K⟮η⟯ := by
    rw [isPurelyInseparable_iff_pow_mem K p]
    let S : IntermediateField K K̃ :=
      { carrier := {x | x ^ p ∈ Set.range (algebraMap K K̃)}
        mul_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a * b, by rw [map_mul, ha, hb, mul_pow]⟩
        one_mem' := ⟨1, by simp⟩
        add_mem' := fun {x y} ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [map_add, ha, hb, add_pow_char]⟩
        zero_mem' := ⟨0, by simp [zero_pow hp.out.ne_zero]⟩
        inv_mem' := fun {x} ⟨a, ha⟩ ↦ ⟨a⁻¹, by rw [map_inv₀, ha, inv_pow]⟩
        algebraMap_mem' := fun c ↦ ⟨c ^ p, by rw [map_pow]⟩ }
    intro x; obtain ⟨c, hc⟩ := (adjoin_simple_le_iff.mpr ⟨d, hd⟩ : K⟮η⟯ ≤ S) x.2
    exact ⟨1, by rw [pow_one]; exact ⟨c, Subtype.ext hc⟩⟩
  exact hη_mem ((hno K⟮η⟯ hpi himm_η) ▸ mem_adjoin_simple_self K η)

end Classification

end ValuativeRel
