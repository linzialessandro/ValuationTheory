/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerOneUnitPowers
public import ValuationTheory.Tame.KummerOneUnitImmediate

/-!
# Kummer extensions of henselian fields of mixed characteristic (Kuhlmann, §13.5)

We formalize the value set and upper bound of Kuhlmann §13.5, Lemma 13.22, for degree-`p` Kummer
extensions `K(ϑ) / K` of a henselian valued field `(K, v)` of mixed characteristic `(0, p)`
where `ϑ ^ p = 1 + a` with `v(a) < v(p)` (additive `v(a) > v(p)`):

* `ValuativeRel.kummerMixedValueSet`: `{ v(a - c ^ p - p * c) | c ∈ K }`.
* `ValuativeRel.kummerMixed_le_bound`: for all `c : K`,
  `v(p) ^ p ≤ v(a - c ^ p - p * c) ^ (p - 1)` (additive `v(a - ℘̃(K)) ≤ (p / (p - 1)) v(p)`).

Cases 1, 2, and 3 of Lemma 13.22 are proved in `KummerMixedCase1.lean`,
`KummerMixedValuation.lean`, `KummerMixedCase2.lean`, and `KummerMixedImmediate.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.22).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_22

variable {p : ℕ} [hp : Fact p.Prime]

/-- The value set `v(a - ℘̃(K)) = {v(a - c ^ p - p * c) | c ∈ K}` for Kuhlmann §13.5,
Lemma 13.22 (mixed characteristic Kummer extensions). -/
def kummerMixedValueSet (p : ℕ) {F : Type*} [Field F] [ValuativeRel F] (a : F) :
    Set (ValueGroupWithZero F) :=
  Set.range fun c : F ↦ valuation F (a - c ^ p - (p : F) * c)

/-! ### Private valuation and algebraic helpers -/

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem valuation_mul_lt_pow_of_prime_le {F : Type*} [Field F] [ValuativeRel F]
    [CharZero F] [CharP 𝓀[F] p] {c : F} (hle : valuation F (p : F) ≤ valuation F (c ^ p)) :
    valuation F ((p : F) * c) < valuation F (c ^ p) := by
  have hvp1 : valuation F (p : F) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation F (p : F) := valuation_natCast_prime_pos
  have hc0 : 0 < valuation F c := by
    by_contra h
    have h0 : valuation F c = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [map_pow, h0, zero_pow hp.out.ne_zero] at hle
    exact not_lt_of_ge hle hvp0
  by_contra hge; push Not at hge
  rw [map_mul, map_pow, show valuation F c ^ p = valuation F c ^ (p - 1) * valuation F c by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]] at hge
  have h1 : valuation F c ^ (p - 1) ≤ valuation F (p : F) :=
    le_of_mul_le_mul_right hge hc0
  have h2 : valuation F (p : F) ≤ valuation F (p : F) * valuation F c := by
    calc valuation F (p : F) ≤ valuation F c ^ p := by rwa [map_pow] at hle
      _ = valuation F c ^ (p - 1) * valuation F c := by
          rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      _ ≤ valuation F (p : F) * valuation F c := mul_le_mul_of_nonneg_right h1 zero_le
  have hc1 : 1 ≤ valuation F c :=
    le_of_mul_le_mul_left (a := valuation F (p : F)) (b := 1) (c := valuation F c)
      (by simpa using h2) hvp0
  have : 1 ≤ valuation F (p : F) :=
    (one_le_pow₀ hc1).trans h1
  exact not_lt_of_ge this hvp1

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem valuation_pow_lt_prime_of_sub_pow_le {F : Type*} [Field F] [ValuativeRel F]
    [CharZero F] [CharP 𝓀[F] p] {a c : F} (ha : valuation F a < valuation F (p : F))
    (hb : valuation F (a - c ^ p - (p : F) * c) ^ (p - 1) ≤ valuation F (p : F) ^ p) :
    valuation F (c ^ p) < valuation F (p : F) := by
  by_contra hge; push Not at hge
  have hvp1 : valuation F (p : F) < 1 := valuation_natCast_prime_lt_one
  have hvp0 : 0 < valuation F (p : F) := valuation_natCast_prime_pos
  have hpc : valuation F ((p : F) * c) < valuation F (c ^ p) :=
    valuation_mul_lt_pow_of_prime_le hge
  have ha' : valuation F a < valuation F (c ^ p) := ha.trans_le hge
  have hval : valuation F (a - c ^ p - (p : F) * c) = valuation F (c ^ p) := by
    rw [show a - c ^ p - (p : F) * c = -(c ^ p) + (a - (p : F) * c) by ring]
    have hlt : valuation F (a - (p : F) * c) < valuation F (-(c ^ p)) := by
      rw [Valuation.map_neg]
      exact lt_of_le_of_lt ((valuation F).map_sub _ _) (max_lt ha' hpc)
    rw [Valuation.map_add_eq_of_lt_left (valuation F) hlt, Valuation.map_neg]
  rw [hval] at hb
  have hlt : valuation F (p : F) ^ p < valuation F (p : F) ^ (p - 1) := by
    rw [show valuation F (p : F) ^ p = valuation F (p : F) ^ (p - 1) * valuation F (p : F) by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]]
    exact (mul_lt_mul_of_pos_left hvp1 (pow_pos hvp0 _)).trans_eq (mul_one _)
  exact not_lt_of_ge hb (lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hge (p - 1)))

section Henselian

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]

local notation "K̃" => AlgebraicClosure K

omit [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p] in

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem exists_pow_sub_one_eq_neg_natCast :
    ∃ C : K̃, C ^ (p - 1) = -(p : K̃) := by
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hdeg : (X ^ (p - 1) - Polynomial.C (-(p : K̃))).degree ≠ 0 := by
    rw [degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ hp1).ne_zero, natDegree_X_pow_sub_C]
    exact ne_of_gt (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hp1))
  obtain ⟨C, hC_root⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨C, sub_eq_zero.mp (by simpa [IsRoot.def] using hC_root)⟩

omit [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p] in

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem not_exists_pow_eq_in_adjoin_root {a : K} (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    {C : K̃} (hC : C ^ (p - 1) = -(p : K̃)) {x : K⟮C⟯}
    (hx : x ^ p = algebraMap K K⟮C⟯ (1 + a)) : False := by
  have hx' : (x : K̃) ^ p = algebraMap K K̃ (1 + a) := congrArg Subtype.val hx
  have hdeg_x : Module.finrank K K⟮(x : K̃)⟯ = p :=
    (finrank_adjoin_eq_prime_of_kummer (p := p) hx' hnp).1
  obtain ⟨hfinC, hleC⟩ := finrank_adjoin_le_of_pow_sub_one_eq_neg_natCast hC
  have hle : K⟮(x : K̃)⟯ ≤ K⟮C⟯ := adjoin_simple_le_iff.mpr x.2
  have hfin_le : Module.finrank K K⟮(x : K̃)⟯ ≤ Module.finrank K K⟮C⟯ :=
    Submodule.finrank_mono (show K⟮(x : K̃)⟯.toSubalgebra.toSubmodule ≤
      K⟮C⟯.toSubalgebra.toSubmodule from hle)
  have := hp.out.pos
  omega

/-- Helper for Kuhlmann Lemma 13.22. -/
theorem exists_one_add_sub_mul_in_adjoin_root {a c : K}
    (ha : valuation K a < valuation K (p : K))
    (hc : valuation K (c ^ p) < valuation K (p : K))
    {C : K̃} (hC : C ^ (p - 1) = -(p : K̃)) :
    ∃ u : K⟮C⟯, u ≠ 0 ∧
      algebraMap K K⟮C⟯ (1 + (a - c ^ p - (p : K) * c)) =
        algebraMap K K⟮C⟯ (1 + a) * u ^ p := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮C⟯ K̃)
  have hKL : ValuativeExtension K K⟮C⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮C⟯
  have : IsHenselian K⟮C⟯ := IsHenselian.of_algebraic (K := K) (L := K⟮C⟯)
  have : CharZero K⟮C⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮C⟯).injective
  have : CharP 𝓀[K⟮C⟯] p :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[K⟮C⟯]).injective p
  let c₀ : K⟮C⟯ := ⟨C, mem_adjoin_simple_self K C⟩
  have hc₀ : c₀ ^ (p - 1) = -(p : K⟮C⟯) := Subtype.ext (by simpa [c₀] using hC)
  have hroots : ∀ ζ : AlgebraicClosure K⟮C⟯, ζ ^ p = 1 →
      ζ ∈ (⊥ : IntermediateField K⟮C⟯ (AlgebraicClosure K⟮C⟯)) :=
    (mem_bot_iff_forall_pow_eq_one (K := K⟮C⟯) (C := algebraMap K⟮C⟯ (AlgebraicClosure K⟮C⟯) c₀)
      (by rw [← map_pow, hc₀, map_neg, map_natCast])).mp ⟨c₀, rfl⟩
  have hvp1 : valuation K (p : K) < 1 := valuation_natCast_prime_lt_one
  have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  have hab_lt : valuation K (a - c ^ p) < valuation K (p : K) :=
    lt_of_le_of_lt ((valuation K).map_sub _ _) (max_lt ha hc)
  have hab_pow : valuation K (a - c ^ p) ^ (p - 1) ≤ valuation K (p : K) :=
    (pow_le_of_le_one zero_le (hab_lt.trans hvp1).le hp1).trans hab_lt.le
  have hab_L : valuation K⟮C⟯ (algebraMap K K⟮C⟯ (a - c ^ p)) ^ (p - 1) ≤
      valuation K⟮C⟯ (p : K⟮C⟯) := by
    rw [show (p : K⟮C⟯) = algebraMap K K⟮C⟯ (p : K) by simp,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮C⟯),
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮C⟯), ← map_pow]
    exact (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮C⟯)).monotone hab_pow
  have hc_L : valuation K⟮C⟯ (algebraMap K K⟮C⟯ c ^ p) < valuation K⟮C⟯ (p : K⟮C⟯) := by
    rw [← map_pow, show (p : K⟮C⟯) = algebraMap K K⟮C⟯ (p : K) by simp,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮C⟯),
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮C⟯)]
    exact ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := K⟮C⟯) hc
  obtain ⟨u, hu0, hu⟩ := exists_one_add_sub_mul_eq_mul_pow (K := K⟮C⟯) hroots hab_L hc_L
  refine ⟨u, hu0, ?_⟩
  have h1 : algebraMap K K⟮C⟯ (1 + (a - c ^ p - (p : K) * c)) =
      1 + algebraMap K K⟮C⟯ (a - c ^ p) - (p : K⟮C⟯) * algebraMap K K⟮C⟯ c := by
    simp only [map_add, map_sub, map_one, map_mul, map_natCast, map_pow]; ring
  have h2 : 1 + algebraMap K K⟮C⟯ (a - c ^ p) + algebraMap K K⟮C⟯ c ^ p =
      algebraMap K K⟮C⟯ (1 + a) := by
    simp only [map_add, map_sub, map_one, map_pow]; ring
  rw [h1, hu, h2]

/-! ### Upper bound on `v(a - ℘̃(K))` -/

/-- **Kuhlmann, §13.5, Lemma 13.22 (upper bound)**: for a henselian valued field `(K, v)` of mixed
characteristic `(0, p)` and a degree-`p` Kummer extension `K(ϑ) / K` with `ϑ ^ p = 1 + a`,
`1 + a ∉ K ^ p`, and `v(a) < v(p)`, every `c : K` satisfies
`v(p) ^ p ≤ v(a - c ^ p - p * c) ^ (p - 1)` (additive: `v(a - ℘̃(K)) ≤ (p / (p - 1)) v(p)`). -/
theorem kummerMixed_le_bound {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K)) (c : K) :
    valuation K (p : K) ^ p ≤ valuation K (a - c ^ p - (p : K) * c) ^ (p - 1) := by
  by_contra hlt; push Not at hlt
  have _ := hϑ
  set b : K := a - c ^ p - (p : K) * c
  have hc : valuation K (c ^ p) < valuation K (p : K) :=
    valuation_pow_lt_prime_of_sub_pow_le ha hlt.le
  obtain ⟨C, hC⟩ := exists_pow_sub_one_eq_neg_natCast (K := K) (p := p)
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮C⟯ K̃)
  have hKL : ValuativeExtension K K⟮C⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮C⟯
  have : IsHenselian K⟮C⟯ := IsHenselian.of_algebraic (K := K) (L := K⟮C⟯)
  have : CharZero K⟮C⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮C⟯).injective
  have : CharP 𝓀[K⟮C⟯] p :=
    charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[K⟮C⟯]).injective p
  obtain ⟨u, hu0, hu⟩ := exists_one_add_sub_mul_in_adjoin_root ha hc hC
  let c₀ : K⟮C⟯ := ⟨C, mem_adjoin_simple_self K C⟩
  have hc₀ : c₀ ^ (p - 1) = -(p : K⟮C⟯) := Subtype.ext (by simpa [c₀] using hC)
  have hbL : valuation K⟮C⟯ (algebraMap K K⟮C⟯ b) ^ (p - 1) < valuation K⟮C⟯ (p : K⟮C⟯) ^ p := by
    have h1 := ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := K⟮C⟯) hlt
    simpa only [map_pow, ValuativeExtension.mapValueGroupWithZero_valuation, map_natCast] using h1
  obtain ⟨x, hx0, hx⟩ := exists_pow_eq_one_add_of_pow_sub_one_eq_neg_natCast hc₀ hbL
  refine not_exists_pow_eq_in_adjoin_root hnp hC (x := x / u) ?_
  rw [div_pow, hx, show 1 + algebraMap K K⟮C⟯ b = algebraMap K K⟮C⟯ (1 + b) by simp, hu,
    mul_div_cancel_right₀ _ (pow_ne_zero p hu0)]


end Henselian

end Lemma13_22

end ValuativeRel
