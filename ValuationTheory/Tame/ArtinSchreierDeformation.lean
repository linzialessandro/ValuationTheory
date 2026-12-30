/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierCompletion

/-!
# Deformation of Artin–Schreier defect extensions (Kuhlmann, §14.4)

For a henselian valued field `(K, v)` of characteristic `p > 0`, `a ∈ K`, and `b ∈ Kˣ`, we
define Kuhlmann's deformation polynomial families
* `deformPoly p a b` (`f_{a,b}(Y) = Y^p - b^{p-1} Y - a`, (14.12)),
* `deformASPoly p a b` (`g_{a,b}(X) = X^p - X - a / b^p`, (14.13)),
and formalize **Theorem 14.19** (parts (a), (b), (c)) and equation **(14.17)**
(`p dist(a^{1/p}, K) = dist(a, K^p)`).

## Notes on hypotheses in Theorem 14.19

* In part (a), the inequality for `g_{a,b}(X) = X^p - X - a / b^p` is `v(a / b^p) ≤ 1`
  (respectively `< 1`) in multiplicative valuation, corresponding to `v(a) ≥ p v(b)`
  (respectively `v(a) > p v(b)`) in additive valuation.
* In part (c), the hypothesis `IsImmediateIn K K⟮ϑ₁⟯` (carried over from Proposition 14.15,
  which Kuhlmann cites in the proof of 14.19(c)) is stated explicitly: without it, e.g.
  `a = t⁻¹` over `𝔽_p((t))` satisfies (14.15) while `X^p - a` is totally ramified.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.4 (Theorem 14.19, (14.12)–(14.17)).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section DeformationPolys

variable (p : ℕ)

/-- **Kuhlmann, §14.4, (14.12)**: the deformation polynomial
`f_{a,b}(Y) = Y^p - b^{p-1} Y - a ∈ K[Y]`. -/
noncomputable def deformPoly {K : Type*} [CommRing K] (a b : K) : K[X] :=
  X ^ p - C (b ^ (p - 1)) * X - C a

/-- **Kuhlmann, §14.4, (14.13)**: the associated Artin–Schreier polynomial
`g_{a,b}(X) = X^p - X - a / b^p ∈ K[X]`. -/
noncomputable def deformASPoly {K : Type*} [Field K] (a b : K) : K[X] :=
  artinSchreierPoly p (a / b ^ p)

/-- `ϑ` is a root of `g_{a,b}` if and only if `b * ϑ` is a root of `f_{a,b}`.
(Kuhlmann, Theorem 14.19) -/
theorem aeval_deformPoly_mul_eq_zero_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (hp : 0 < p) {a b : K} (hb : b ≠ 0) (ϑ : L) :
    aeval (algebraMap K L b * ϑ) (deformPoly p a b) = 0 ↔
      aeval ϑ (deformASPoly p a b) = 0 := by
  set bL : L := algebraMap K L b
  have hbL : bL ≠ 0 := (map_ne_zero (algebraMap K L)).mpr hb
  have hfac : aeval (bL * ϑ) (deformPoly p a b) = bL ^ p * aeval ϑ (deformASPoly p a b) := by
    simp only [deformPoly, deformASPoly, artinSchreierPoly, map_sub, map_mul, map_pow, aeval_X,
      aeval_C, map_div₀]
    rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, mul_sub, mul_sub,
      mul_div_cancel₀ _ (pow_ne_zero p hbL)]
  rw [hfac, mul_eq_zero, or_iff_right (pow_ne_zero p hbL)]

end DeformationPolys

section Theorem14_19

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, §14.4, Theorem 14.19(a)** (first part): if `b ≠ 0` and
`valuation K a ≤ valuation K (b ^ p)` (i.e. `valuation K (a / b ^ p) ≤ 1`), then every root `ϑ`
of `g_{a,b}(X)` generates a defectless extension `K(ϑ)/K` (equality holds in the fundamental
inequality). -/
theorem theorem14_19_a_defectless {a b : K} {ϑ : K̃}
    (hb : b ≠ 0) (hle : valuation K a ≤ valuation K (b ^ p))
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (a / b ^ p)) :
    IsDefectlessIn K K⟮ϑ⟯ := by
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  by_cases hmem : ϑ ∈ (⊥ : IntermediateField K K̃)
  · let := absoluteValuativeRel K; have := absoluteValuativeExtension K
    let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
    have : ValuativeExtension K K⟮ϑ⟯ :=
      ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
    have : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
    rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton]
    have hdeg1 : Module.finrank K K⟮ϑ⟯ = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr (le_antisymm (adjoin_simple_le_iff.mpr hmem) bot_le)
    have hle1 := ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
    have he1 : 1 ≤ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ :=
      Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))
    have hf1 : 1 ≤ ValuativeExtension.inertiaDeg K K⟮ϑ⟯ :=
      ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯)
    have hge1 : 1 ≤ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
        ValuativeExtension.inertiaDeg K K⟮ϑ⟯ := Nat.mul_pos he1 hf1
    omega
  · have hbp : 0 < valuation K (b ^ p) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero p hb))
    have hle1 : valuation K (a / b ^ p) ≤ 1 := by
      rw [map_div₀, div_eq_mul_inv, ← mul_inv_cancel₀ hbp.ne']
      exact mul_le_mul_of_nonneg_right hle (inv_pos.mpr hbp).le
    have heq1 : valuation K (a / b ^ p) = 1 := le_antisymm hle1
      (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨0, by simp [zero_pow hp.out.ne_zero]⟩)
    exact ((isTame_and_isUnramified_of_valuation_eq_one hϑ hmem heq1).1
      K⟮ϑ⟯ le_rfl inferInstance).2.2

/-- **Kuhlmann, §14.4, Theorem 14.19(a)** (second part): if `b ≠ 0` and
`valuation K a < valuation K (b ^ p)` (i.e. `valuation K (a / b ^ p) < 1`), then every root `ϑ`
of `g_{a,b}(X)` lies in `K` (which is henselian). -/
theorem theorem14_19_a_mem_bot {a b : K} {ϑ : K̃}
    (hb : b ≠ 0) (hlt : valuation K a < valuation K (b ^ p))
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (a / b ^ p)) :
    ϑ ∈ (⊥ : IntermediateField K K̃) := by
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hbp : 0 < valuation K (b ^ p) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero p hb))
  have hlt1 : valuation K (a / b ^ p) < 1 := by
    rw [map_div₀, div_eq_mul_inv, ← mul_inv_cancel₀ hbp.ne']
    exact mul_lt_mul_of_pos_right hlt (inv_pos.mpr hbp)
  obtain ⟨c, hc⟩ := mem_artinSchreierRange_of_valuation_lt_one (p := p) hlt1
  dsimp only at hc
  obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := ϑ) (y := algebraMap K K̃ c)
    (by rw [hϑ, ← map_pow, ← map_sub, hc])
  have hi_m : ZMod.castHom (dvd_refl p) K̃ i = algebraMap K K̃ (ZMod.castHom (dvd_refl p) K i) := by
    rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
  exact IntermediateField.mem_bot.mpr
    ⟨c + ZMod.castHom (dvd_refl p) K i, by rw [map_add, ← hi_m, ← hi]⟩

/-- **Kuhlmann, §14.4, Theorem 14.19(b)** (existence & positive direction): if `Y^p - a` induces
an immediate extension `K(η)/K` not in the completion `K^c`, then there exists `b ∈ Kˣ`
satisfying `(14.14)`, and for every `b ∈ Kˣ` satisfying `(14.14)` and every root `ϑ` of
`g_{a,b}(X)`, `K(ϑ)/K` is a dependent Artin–Schreier defect extension with `b * ϑ ~_K η`. -/
theorem theorem14_19_b {a b : K} {η ϑ : K̃}
    (hη : η ^ p = algebraMap K K̃ a) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hb : b ≠ 0)
    (h14_14 : letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
        valuation K̃ (η - algebraMap K K̃ c) ^ p)
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (a / b ^ p)) :
    ϑ ∉ (⊥ : IntermediateField K K̃) ∧
      IsImmediateIn K K⟮ϑ⟯ ∧
      IsDependentArtinSchreierDefect p ϑ ∧
      (letI := absoluteValuativeRel K; ApproxEquiv (algebraMap K K̃ b * ϑ) η) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ :=
    artinSchreier_root_of_purelyInseparable hη hmem himm hb h14_14 hϑ
  exact ⟨h1, h2, h3, h5⟩

/-- **Kuhlmann, §14.4, Theorem 14.19(b)** (negative direction): if `(14.14)` is violated for
`b ∈ Kˣ`, then `b * ϑ ~_K η` does not hold for any root `ϑ` of `g_{a,b}(X)`. -/
theorem theorem14_19_b_not_approxEquiv {a b : K} {η ϑ : K̃}
    (hη : η ^ p = algebraMap K K̃ a) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hb : b ≠ 0)
    (hnot : ¬ (letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
        valuation K̃ (η - algebraMap K K̃ c) ^ p))
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (a / b ^ p)) :
    ¬ (letI := absoluteValuativeRel K; ApproxEquiv (algebraMap K K̃ b * ϑ) η) := fun h ↦
  not_approxEquiv_of_not_cond14_6 hη hmem himm hb hnot hϑ ((approxEquiv_mul_left_iff hb).mp h)

/-- **Kuhlmann, §14.4, Theorem 14.19(c)** (equivalence with `(14.15)`): for `ϑ₁^p - ϑ₁ = a` and
`η^p = a`, `ϑ₁ ~_K η` holds if and only if `(14.15)` holds
(`v(ϑ₁) < v(ϑ₁ - c)^p` for all `c ∈ K` in multiplicative valuation). -/
theorem theorem14_19_c_approxEquiv_iff {a : K} {ϑ₁ η : K̃}
    (hϑ₁ : ϑ₁ ^ p - ϑ₁ = algebraMap K K̃ a) (hη : η ^ p = algebraMap K K̃ a) :
    (letI := absoluteValuativeRel K; ApproxEquiv ϑ₁ η) ↔
      (letI := absoluteValuativeRel K;
        ∀ c : K, valuation K̃ ϑ₁ < valuation K̃ (ϑ₁ - algebraMap K K̃ c) ^ p) := by
  let := absoluteValuativeRel K
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hpow : valuation K̃ (ϑ₁ - η) ^ p = valuation K̃ ϑ₁ := by
    rw [← map_pow, sub_pow_char, hη]; congr 1; linear_combination hϑ₁
  refine ⟨fun h c ↦ hpow ▸ pow_lt_pow_left₀ (h.2 c) zero_le hp.out.ne_zero, fun h ↦ ?_⟩
  have hlt (c : K) : valuation K̃ (ϑ₁ - η) < valuation K̃ (ϑ₁ - algebraMap K K̃ c) := by
    by_contra hge; push Not at hge
    exact not_lt_of_ge (hpow ▸ pow_le_pow_left₀ zero_le hge p) (h c)
  exact ⟨fun c ↦ (hlt c).le, hlt⟩

/-- **Kuhlmann, §14.4, Theorem 14.19(c)**: if `ϑ₁` is a root of `X^p - X - a` generating an
immediate extension `K(ϑ₁)/K` and satisfying `(14.15)`, and `η^p = a`, then `K(η)/K` is an
immediate extension not in the completion `K^c`, and for every nonzero `b ∈ 𝒪[K]` and every root
`ϑ` of `g_{a,b}(X)`, `K(ϑ)/K` is a dependent Artin–Schreier defect extension with
`b * ϑ ~_K η`. -/
theorem theorem14_19_c {a : K} {ϑ₁ η : K̃}
    (hϑ₁ : ϑ₁ ^ p - ϑ₁ = algebraMap K K̃ a) (himm : IsImmediateIn K K⟮ϑ₁⟯)
    (h14_15 : letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ ϑ₁ < valuation K̃ (ϑ₁ - algebraMap K K̃ c) ^ p)
    (hη : η ^ p = algebraMap K K̃ a) :
    (η ∉ (⊥ : IntermediateField K K̃) ∧ IsImmediateIn K K⟮η⟯ ∧ ¬ InCompletion K η) ∧
      ∀ b : K, b ≠ 0 → valuation K b ≤ 1 →
        ∀ ϑ : K̃, ϑ ^ p - ϑ = algebraMap K K̃ (a / b ^ p) →
          ϑ ∉ (⊥ : IntermediateField K K̃) ∧
            IsImmediateIn K K⟮ϑ⟯ ∧
            IsDependentArtinSchreierDefect p ϑ ∧
            (letI := absoluteValuativeRel K; ApproxEquiv (algebraMap K K̃ b * ϑ) η) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have happrox : ApproxEquiv ϑ₁ η := (theorem14_19_c_approxEquiv_iff hϑ₁ hη).mpr h14_15
  have hϑ₁_mem : ϑ₁ ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have hlt := h14_15 c
    rw [hc, sub_self, map_zero, zero_pow hp.out.ne_zero] at hlt
    exact not_lt_of_ge zero_le hlt
  have hη_mem : η ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hbot
    have hlt := happrox.2 c; rw [hc] at hlt; exact lt_irrefl _ hlt
  have hϑ₁_gt : 1 < valuation K̃ ϑ₁ := by
    have h0 := h14_15 0; rw [map_zero, sub_zero] at h0
    by_contra hle; push Not at hle
    have hle' : valuation K̃ ϑ₁ ^ p ≤ valuation K̃ ϑ₁ := by
      rw [← Nat.sub_add_cancel hp.out.one_le, pow_add, pow_one]
      exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hle)
    exact not_lt_of_ge hle' h0
  have hvη_eq : valuation K̃ η = valuation K̃ ϑ₁ := by
    simpa [map_zero, sub_zero] using (approxEquiv_valuation_sub_eq happrox 0).symm
  have hno_η : ∀ c : K, ∃ c₁ : K,
      valuation K̃ (η - algebraMap K K̃ c₁) < valuation K̃ (η - algebraMap K K̃ c) := fun c ↦ by
    obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hϑ₁_mem himm c
    exact ⟨c₁, by rwa [← approxEquiv_valuation_sub_eq happrox c₁,
      ← approxEquiv_valuation_sub_eq happrox c]⟩
  have hη_imm : IsImmediateIn K K⟮η⟯ :=
    isImmediate_adjoin_of_pow_mem_of_no_least hη hη_mem hno_η
  have hη_nc : ¬ InCompletion K η := fun hcomp ↦ by
    obtain ⟨c, hc⟩ := hcomp 1; rw [Units.val_one, map_one] at hc
    have h1 := h14_15 c; rw [approxEquiv_valuation_sub_eq happrox c] at h1
    exact not_lt_of_ge (pow_le_one₀ zero_le hc.le) (hϑ₁_gt.trans h1)
  refine ⟨⟨hη_mem, hη_imm, hη_nc⟩, fun b hb hvb ϑ hϑ ↦ ?_⟩
  have h14_14 : ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
      valuation K̃ (η - algebraMap K K̃ c) ^ p := fun c ↦ by
    have hvbK : valuation K̃ (algebraMap K K̃ b) ≤ 1 := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K̃),
        ← map_one (ValuativeExtension.mapValueGroupWithZero K K̃)]
      exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := K̃)).monotone hvb
    rw [map_mul, map_pow, hvη_eq, ← approxEquiv_valuation_sub_eq happrox c]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hvbK)).trans_lt (h14_15 c)
  exact theorem14_19_b hη hη_mem hη_imm hb h14_14 hϑ

/-- **Kuhlmann, §14.4, (14.17)**: `p dist(a^{1/p}, K) = dist(a, K^p)` in multiplicative
valuation. -/
theorem distance_pow_iff {a : K} {η : K̃} (hη : η ^ p = algebraMap K K̃ a)
    (γ : letI := absoluteValuativeRel K; ValueGroupWithZero K̃) :
    letI := absoluteValuativeRel K;
    γ ∈ distance η ↔ ∀ c : K, γ ^ p ≤ valuation K̃ (algebraMap K K̃ (a - c ^ p)) := by
  let := absoluteValuativeRel K
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hsub (c : K) : valuation K̃ (η - algebraMap K K̃ c) ^ p =
      valuation K̃ (algebraMap K K̃ (a - c ^ p)) := by
    rw [← map_pow, sub_pow_char, hη]
    congr 1
    rw [map_sub, map_pow]
  simp only [mem_distance_iff]
  refine ⟨fun h c ↦ hsub c ▸ pow_le_pow_left₀ zero_le (h c) p, fun h c ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have h1 := pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero
  rw [hsub c] at h1
  exact not_lt_of_ge (h c) h1

end Theorem14_19

end ValuativeRel
