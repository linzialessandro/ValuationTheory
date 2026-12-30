/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreierDefect
public import ValuationTheory.Tame.ArtinSchreierPurelyWild

/-!
# Completion criterion and independence for Artin–Schreier defect extensions (Kuhlmann, §14.3)

Formalization of Kuhlmann's *Valuation Theory*, §14.3 (Propositions 14.17 and 14.18) for a
henselian valued field `(K, v)` of characteristic `p > 0`: `InCompletion` (`K^c`),
`artinSchreier_root_of_purelyInseparable`, `artinSchreier_of_purelyInseparable_iff`,
`exists_dependentArtinSchreierDefect_of_not_inCompletion`,
`not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect`, and
`distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect`.
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel
universe u
namespace ValuativeRel
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]
local notation "K̃" => AlgebraicClosure K

/-- An element `x ∈ K̃` lies in the completion `K^c` of `(K, v)` if it can be approximated
arbitrarily closely by elements of `K` with respect to the value group of `K`. (Kuhlmann, §14.3) -/
def InCompletion (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (x : AlgebraicClosure K) : Prop :=
  letI := absoluteValuativeRel K;
  haveI : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  ∀ γ : (ValueGroupWithZero K)ˣ, ∃ c : K,
    valuation (AlgebraicClosure K) (x - algebraMap K (AlgebraicClosure K) c) <
      ValuativeExtension.mapValueGroupWithZero K (AlgebraicClosure K) (γ : ValueGroupWithZero K)

section ApproxEquivHelpers
/-- If `x ~_K y`, then `v(x - c) = v(y - c)` for all `c ∈ K`. (Kuhlmann, §14.3) -/
theorem approxEquiv_valuation_sub_eq {x y : K̃}
    (h : letI := absoluteValuativeRel K; ApproxEquiv x y) (c : K) :
    letI := absoluteValuativeRel K;
    valuation K̃ (x - algebraMap K K̃ c) = valuation K̃ (y - algebraMap K K̃ c) := by
  let := absoluteValuativeRel K
  rw [show y - algebraMap K K̃ c = (x - algebraMap K K̃ c) - (x - y) by ring]
  exact (Valuation.map_sub_eq_of_lt_left (valuation K̃) (h.2 c)).symm

/-- If `x ~_K y`, then `distance x = distance y`. (Kuhlmann, §14.3) -/
theorem approxEquiv_distance_eq {x y : K̃} (h : letI := absoluteValuativeRel K; ApproxEquiv x y) :
    letI := absoluteValuativeRel K; distance x = distance y := by
  let := absoluteValuativeRel K; ext γ; change γ ∈ distance x ↔ γ ∈ distance y
  simp only [mem_distance_iff, approxEquiv_valuation_sub_eq h]

/-- Symmetry of approximation equivalence `~_K`. (Kuhlmann, §14.3) -/
theorem approxEquiv_symm {x y : K̃} (h : letI := absoluteValuativeRel K; ApproxEquiv x y) :
    letI := absoluteValuativeRel K; ApproxEquiv y x := by
  let := absoluteValuativeRel K
  exact ⟨by rw [Valuation.map_sub_swap, ← approxEquiv_distance_eq h]; exact h.1,
    fun c ↦ by rw [Valuation.map_sub_swap, ← approxEquiv_valuation_sub_eq h c]; exact h.2 c⟩

/-- Scaling `~_K` by a nonzero element `b ∈ Kˣ`: `b * x ~_K y ↔ x ~_K y / b`. (Kuhlmann, §14.3) -/
theorem approxEquiv_mul_left_iff {x y : K̃} {b : K} (hb : b ≠ 0) :
    (letI := absoluteValuativeRel K; ApproxEquiv (algebraMap K K̃ b * x) y) ↔
      (letI := absoluteValuativeRel K; ApproxEquiv x (y / algebraMap K K̃ b)) := by
  let := absoluteValuativeRel K; let aK := algebraMap K K̃; set bK : K̃ := aK b
  have hbK : bK ≠ 0 := (map_ne_zero aK).mpr hb
  have hd : bK * x - y = bK * (x - y / bK) := by rw [mul_sub, mul_div_cancel₀ _ hbK]
  have hs (c : K) : bK * x - aK c = bK * (x - aK (c / b)) := by rw [map_div₀, mul_sub,
    mul_div_cancel₀ _ hbK]
  have mk (x' y' : K̃) (h : ∀ c, valuation K̃ (x' - y') < valuation K̃ (x' - aK c)) :
      ApproxEquiv x' y' := ⟨fun c ↦ (h c).le, h⟩
  constructor
  · rintro ⟨-, hlt⟩; refine mk _ _ fun c ↦ by_contra fun hge ↦ ?_
    have h1 := hlt (b * c); rw [hd, hs, mul_div_cancel_left₀ c hb, map_mul, map_mul] at h1
    exact not_lt_of_ge (mul_le_mul_of_nonneg_left (not_lt.mp hge) zero_le) h1
  · rintro ⟨-, hlt⟩; refine mk _ _ fun c ↦ ?_; rw [hd, hs, map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hlt (c / b))
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hbK))

/-- For any element `η ∉ K` generating an immediate extension `K(η)/K`, the value set
`{v(η - c) | c ∈ K}` has no least element (in multiplicative valuation). (Kuhlmann, §14.3) -/
theorem no_least_valuation_sub_of_isImmediate {η : K̃}
    (hmem : η ∉ (⊥ : IntermediateField K K̃)) (himm : IsImmediateIn K K⟮η⟯) :
    letI := absoluteValuativeRel K;
    ∀ c : K, ∃ c₁ : K,
      valuation K̃ (η - algebraMap K K̃ c₁) < valuation K̃ (η - algebraMap K K̃ c) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮η⟯ K̃)
  have := valuativeExtension_of_intermediateField K⟮η⟯; have := of_comap K⟮η⟯ K̃
  intro c; let x : K⟮η⟯ := ⟨η, mem_adjoin_simple_self K η⟩ - algebraMap K K⟮η⟯ c
  have hx0 : x ≠ 0 :=
    fun h0 ↦ hmem <| mem_bot.mpr ⟨c, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩
  obtain ⟨γ, hγ⟩ := himm.1 (valuation K⟮η⟯ x); obtain ⟨d, rfl⟩ := valuation_surjective (K := K) γ
  rw [mapValueGroupWithZero_valuation] at hγ; let u : K⟮η⟯ := x / algebraMap K K⟮η⟯ d
  let uO : 𝒪[K⟮η⟯] := ⟨u, mem_integer_iff_valuation_le_one.mpr
    (by rw [map_div₀, hγ, div_self ((Valuation.ne_zero_iff _).mpr hx0)])⟩
  obtain ⟨y, hy⟩ := himm.2 (IsLocalRing.residue 𝒪[K⟮η⟯] uO)
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨c + d * r.1, ?_⟩
  have hd0 : algebraMap K K⟮η⟯ d ≠ 0 :=
    fun h0 ↦ hx0 <| (Valuation.zero_iff (valuation K⟮η⟯)).mp (by rw [← hγ, h0, map_zero])
  have hsub : (⟨η, mem_adjoin_simple_self K η⟩ : K⟮η⟯) - algebraMap K K⟮η⟯ (c + d * r.1) =
      algebraMap K K⟮η⟯ d * (u - algebraMap K K⟮η⟯ r.1) := by
    simp only [u, x, map_add, map_mul, mul_sub, mul_div_cancel₀ _ hd0]; ring
  have hlt : valuation K⟮η⟯
      (⟨η, mem_adjoin_simple_self K η⟩ - algebraMap K K⟮η⟯ (c + d * r.1)) < valuation K⟮η⟯ x := by
    rw [hsub, map_mul, hγ]
    simpa [mul_one] using mul_lt_mul_of_pos_left ((mem_maximalIdeal_iff_valuation_lt_one
      (uO - algebraMap 𝒪[K] 𝒪[K⟮η⟯] r)).mp ((IsLocalRing.residue_eq_zero_iff _).mp (by
        rw [map_sub, ← IsLocalRing.ResidueField.map_residue]; exact sub_eq_zero.mpr hy.symm)))
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0))
  simpa [mapValueGroupWithZero_valuation, x] using
    mapValueGroupWithZero_strictMono (A := K⟮η⟯) (B := K̃) hlt

end ApproxEquivHelpers
section Proposition14_17
omit [ValuativeRel K] [IsHenselian K] [CharP K p] in
private theorem exists_artinSchreier_root (a : K) : ∃ ϑ : K̃, ϑ ^ p - ϑ = algebraMap K K̃ a := by
  obtain ⟨ϑ, hϑ⟩ := IsAlgClosed.exists_root (artinSchreierPoly p (algebraMap K K̃ a)) (by
    rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero, artinSchreierPoly_natDegree]
    exact_mod_cast hp.out.ne_zero)
  exact ⟨ϑ, sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hϑ)⟩

/-- **Kuhlmann, §14.3, Proposition 14.17** (forward direction): if `K(η)/K` is an immediate purely
inseparable degree-`p` extension and `b ∈ Kˣ` satisfies `(14.6)`, every root `ϑ` of
`X ^ p - X - (η / b) ^ p` generates a dependent Artin–Schreier defect extension with `ϑ ~_K η / b`,
`b * ϑ ~_K η`, `v(ϑ) = v(η / b)`, and `dist(ϑ, K) = dist(η, K) - v(b)`. -/
theorem artinSchreier_root_of_purelyInseparable {d b : K} {η ϑ : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hb : b ≠ 0)
    (h14_6 : letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
        valuation K̃ (η - algebraMap K K̃ c) ^ p)
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (d / b ^ p)) :
    ϑ ∉ (⊥ : IntermediateField K K̃) ∧ IsImmediateIn K K⟮ϑ⟯ ∧
      IsDependentArtinSchreierDefect p ϑ ∧ (letI := absoluteValuativeRel K;
        ApproxEquiv ϑ (η / algebraMap K K̃ b) ∧ ApproxEquiv (algebraMap K K̃ b * ϑ) η ∧
        valuation K̃ ϑ = valuation K̃ (η / algebraMap K K̃ b) ∧
        ∀ γ : ValueGroupWithZero K̃,
          γ ∈ distance ϑ ↔ γ * valuation K̃ (algebraMap K K̃ b) ∈ distance η) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  let aK := algebraMap K K̃; set bK : K̃ := aK b; set η' : K̃ := η / bK
  have hbK : bK ≠ 0 := (map_ne_zero aK).mpr hb
  have hvb : 0 < valuation K̃ bK := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hbK)
  have hps (x : ValueGroupWithZero K̃) : x ^ p = x ^ (p - 1) * x :=
    (Nat.sub_add_cancel hp.out.one_le ▸ pow_succ x (p - 1))
  have hη'p : η' ^ p = aK (d / b ^ p) := by simp only [η', bK, aK, div_pow, hη, map_div₀, map_pow]
  have hvb_lt : valuation K̃ bK < valuation K̃ η := by_contra fun hle ↦
    let h0 := h14_6 0; not_lt_of_ge (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le
      (not_lt.mp hle) _) zero_le) (by rwa [map_zero, sub_zero, map_mul, map_pow, hps] at h0)
  have hvϑ : valuation K̃ ϑ = valuation K̃ η' := by
    have h1 : 1 < valuation K̃ η' := by
      rw [show η' = η / bK from rfl, map_div₀, div_eq_mul_inv]
      simpa [mul_inv_cancel₀ hvb.ne'] using mul_lt_mul_of_pos_right hvb_lt (inv_pos.mpr hvb)
    have hpow := (one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := ϑ) (by
      rw [hϑ, ← hη'p, map_pow]; exact one_lt_pow₀ h1 hp.out.ne_zero)).2
    rw [hϑ, ← hη'p, map_pow] at hpow
    rcases lt_trichotomy (valuation K̃ ϑ) (valuation K̃ η') with h | h | h <;>
      first | exact h | exact ((pow_lt_pow_left₀ h zero_le hp.out.ne_zero).ne hpow).elim
            | exact ((pow_lt_pow_left₀ h zero_le hp.out.ne_zero).ne' hpow).elim
  have hlt_η (c : K) : valuation K̃ (bK * ϑ - η) < valuation K̃ (η - aK c) := by_contra fun hge ↦ by
    push Not at hge; refine not_lt_of_ge ((pow_le_pow_left₀ zero_le hge p).trans_eq ?_) (h14_6 c)
    have hpe : (bK * ϑ - η) ^ p = bK ^ p * ϑ := by
      have h1 : η ^ p = bK ^ p * (ϑ ^ p - ϑ) := by
        rw [hη, hϑ, show bK = algebraMap K K̃ b from rfl, ← map_pow, ← map_mul,
          mul_div_cancel₀ _ (pow_ne_zero p hb)]
      rw [sub_pow_char, mul_pow, h1]; ring
    rw [← map_pow, hpe, map_mul, map_pow, hvϑ, show η' = η / bK from rfl, map_div₀, hps,
      mul_assoc, mul_div_cancel₀ _ hvb.ne', map_mul, map_pow]
  have hvs (c : K) : valuation K̃ (bK * ϑ - aK c) = valuation K̃ (η - aK c) :=
    (show (η - aK c) - -(bK * ϑ - η) = bK * ϑ - aK c by ring) ▸
      Valuation.map_sub_eq_of_lt_left (valuation K̃) (by rw [Valuation.map_neg]; exact hlt_η c)
  have happrox_mul : ApproxEquiv (bK * ϑ) η :=
    ⟨fun c ↦ (hvs c ▸ hlt_η c).le, fun c ↦ hvs c ▸ hlt_η c⟩
  have happrox : ApproxEquiv ϑ η' := (approxEquiv_mul_left_iff hb).mp happrox_mul
  have hsub (c : K) :
      valuation K̃ (η - aK (b * c)) = valuation K̃ (ϑ - aK c) * valuation K̃ bK := by
    rw [← hvs (b * c), show bK * ϑ - aK (b * c) = (ϑ - aK c) * bK by rw [map_mul]; ring, map_mul]
  have hϑ_mem : ϑ ∉ (⊥ : IntermediateField K K̃) := fun hbot ↦ by
    obtain ⟨c, hc⟩ := mem_bot.mp hbot
    exact not_lt_of_ge (zero_le (a := valuation K̃ (ϑ - η'))) (by simpa [hc] using happrox.2 c)
  have hno_least : ¬ ∃ γ, IsLeast (artinSchreierValueSet p (d / b ^ p)) γ := by
    rintro ⟨_, hleast⟩; obtain ⟨c, rfl⟩ := hleast.1
    obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm (b * c)
    have hvp (x : K) : mapValueGroupWithZero K K̃ (valuation K (d / b ^ p - (x ^ p - x))) =
        valuation K̃ (ϑ - aK x) ^ p := by
      have h1 : 1 < valuation K̃ (ϑ - aK x) := by_contra fun hle ↦ by
        push Not at hle
        have hle' : valuation K̃ (η - aK (b * x)) ≤ valuation K̃ bK := by
          rw [hsub x]; exact mul_le_of_le_one_left zero_le hle
        have h2 := (h14_6 (b * x)).trans_le (pow_le_pow_left₀ zero_le hle' p)
        rw [map_mul, map_pow, hps] at h2
        exact not_lt_of_ge (mul_le_mul_of_nonneg_left hvb_lt.le zero_le) h2
      have h2 : aK (d / b ^ p - (x ^ p - x)) = (ϑ - aK x) ^ p - (ϑ - aK x) := by
        dsimp only [aK]; rw [sub_pow_char, map_sub, map_sub, map_pow]; linear_combination -hϑ
      have hlt1 : valuation K̃ (ϑ - aK x) < valuation K̃ ((ϑ - aK x) ^ p) := by
        rw [map_pow]; exact lt_self_pow₀ h1 hp.out.one_lt
      rw [mapValueGroupWithZero_valuation, h2,
        Valuation.map_sub_eq_of_lt_left (valuation K̃) hlt1, map_pow]
    refine not_lt_of_ge (hleast.2 ⟨c₁ / b, rfl⟩)
      ((mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt.mp ?_)
    rw [hvp, hvp]; refine pow_lt_pow_left₀ ?_ zero_le hp.out.ne_zero
    rw [← mul_div_cancel₀ c₁ hb, hsub (c₁ / b), hsub c] at hc₁
    exact by_contra fun hge ↦
      not_lt_of_ge (mul_le_mul_of_nonneg_right (not_lt.mp hge) zero_le) hc₁
  refine ⟨hϑ_mem, (artinSchreier_case3 hϑ hϑ_mem hno_least).1, ⟨η', fun hbot ↦
      let ⟨c, hc⟩ := mem_bot.mp hbot; hmem (mem_bot.mpr ⟨b * c, by
        rw [map_mul, hc, show η' = η / bK from rfl, mul_div_cancel₀ _ hbK]⟩),
    ⟨d / b ^ p, hη'p.symm⟩, (le_antisymm (adjoin_simple_le_iff.mpr (div_mem
      (mem_adjoin_simple_self K η) (IntermediateField.algebraMap_mem K⟮η⟯ b)))
      (adjoin_simple_le_iff.mpr (by
        have h := mul_mem (IntermediateField.algebraMap_mem K⟮η'⟯ b) (mem_adjoin_simple_self K η')
        rwa [show algebraMap K K̃ b * η' = η from mul_div_cancel₀ η hbK] at h))).symm ▸ himm,
    happrox⟩, happrox, happrox_mul, hvϑ, fun γ ↦ (by
      simp only [mem_distance_iff]; refine ⟨fun h c ↦ ?_, fun h c ↦ by_contra fun hgt ↦
        not_lt_of_ge (hsub c ▸ h (b * c)) (mul_lt_mul_of_pos_right (not_le.mp hgt) hvb)⟩
      have h1 := mul_le_mul_of_nonneg_right (h (c / b)) hvb.le
      rwa [← hsub (c / b), mul_div_cancel₀ c hb] at h1)⟩

/-- **Kuhlmann, §14.3, Proposition 14.17** (converse direction): if `(14.6)` fails for `b ∈ Kˣ`,
then no root `ϑ ∈ K̃` of `X ^ p - X - (η / b) ^ p` satisfies `ϑ ~_K η / b`. -/
theorem not_approxEquiv_of_not_cond14_6 {d b : K} {η ϑ : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hb : b ≠ 0)
    (hnot : ¬ (letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
        valuation K̃ (η - algebraMap K K̃ c) ^ p))
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ (d / b ^ p)) :
    ¬ (letI := absoluteValuativeRel K; ApproxEquiv ϑ (η / algebraMap K K̃ b)) := by
  let := absoluteValuativeRel K; let aK := algebraMap K K̃; set bK : K̃ := aK b
  have : CharP K̃ p := charP_of_injective_algebraMap aK.injective p
  intro happrox; push Not at hnot; obtain ⟨c, hc⟩ := hnot
  obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm c
  have hvϑ : valuation K̃ ϑ = valuation K̃ (η / bK) := by
    simpa [map_zero, sub_zero] using approxEquiv_valuation_sub_eq happrox 0
  have hlt : valuation K̃ ((η - aK c₁) ^ p) < valuation K̃ (bK ^ p * ϑ) := by
    rw [map_pow, map_mul, map_pow, hvϑ, map_div₀,
      show valuation K̃ bK ^ p = valuation K̃ bK ^ (p - 1) * valuation K̃ bK by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le], mul_assoc,
      mul_div_cancel₀ _ ((Valuation.ne_zero_iff _).mpr ((map_ne_zero aK).mpr hb))]
    exact (pow_lt_pow_left₀ hc₁ zero_le hp.out.ne_zero).trans_le (by rwa [map_mul, map_pow] at hc)
  have hveq : valuation K̃ ((bK * ϑ - aK c₁) ^ p) = valuation K̃ (bK ^ p * ϑ) :=
    (show (bK * ϑ - aK c₁) ^ p = bK ^ p * ϑ - -((η - aK c₁) ^ p) by
      rw [sub_neg_eq_add, sub_pow_char, sub_pow_char, mul_pow]
      have h1 : bK ^ p * (ϑ ^ p - ϑ) = η ^ p := by
        rw [hϑ, hη, show bK = algebraMap K K̃ b from rfl, ← map_pow, ← map_mul,
          mul_div_cancel₀ _ (pow_ne_zero p hb)]
      linear_combination h1) ▸
    Valuation.map_sub_eq_of_lt_left (valuation K̃) (by rwa [Valuation.map_neg])
  rw [map_pow, approxEquiv_valuation_sub_eq ((approxEquiv_mul_left_iff hb).mpr happrox) c₁,
    ← map_pow] at hveq; exact hlt.ne hveq

/-- **Kuhlmann, §14.3, Proposition 14.17** (characterization of `(14.6)`): `(14.6)` holds iff
there exists `ϑ` with `ϑ ^ p - ϑ = (η / b) ^ p`, `ϑ ~_K η / b`, `v(ϑ) = v(η / b)`, and
`dist(ϑ, K) = dist(η, K) - v(b)`. -/
theorem artinSchreier_of_purelyInseparable_iff {d b : K} {η : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hb : b ≠ 0) :
    (letI := absoluteValuativeRel K;
      ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
        valuation K̃ (η - algebraMap K K̃ c) ^ p) ↔
      ∃ ϑ : K̃, ϑ ^ p - ϑ = algebraMap K K̃ (d / b ^ p) ∧ ϑ ∉ (⊥ : IntermediateField K K̃) ∧
        IsImmediateIn K K⟮ϑ⟯ ∧ (letI := absoluteValuativeRel K;
          ApproxEquiv ϑ (η / algebraMap K K̃ b) ∧
          valuation K̃ ϑ = valuation K̃ (η / algebraMap K K̃ b) ∧
          ∀ γ : ValueGroupWithZero K̃,
            γ ∈ distance ϑ ↔ γ * valuation K̃ (algebraMap K K̃ b) ∈ distance η) := by
  constructor
  · intro h14_6; obtain ⟨ϑ, hϑ⟩ := exists_artinSchreier_root (p := p) (d / b ^ p)
    obtain ⟨h1, h2, -, h4, -, h6, h7⟩ :=
      artinSchreier_root_of_purelyInseparable hη hmem himm hb h14_6 hϑ
    exact ⟨ϑ, hϑ, h1, h2, h4, h6, h7⟩
  · rintro ⟨ϑ, hϑ, -, -, happrox, -⟩
    exact by_contra fun hnot ↦ not_approxEquiv_of_not_cond14_6 hη hmem himm hb hnot hϑ happrox

omit [CharP K p] in
/-- **Kuhlmann, §14.3, Proposition 14.17** (existence of `b ∈ Kˣ` satisfying `(14.6)` when
`η ∉ K^c`). -/
theorem exists_cond14_6_of_not_inCompletion {d : K} {η : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hnc : ¬ InCompletion K η) :
    ∃ b : K, b ≠ 0 ∧
      (letI := absoluteValuativeRel K;
        ∀ c : K, valuation K̃ (algebraMap K K̃ b ^ (p - 1) * η) <
          valuation K̃ (η - algebraMap K K̃ c) ^ p) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K; let aK := algebraMap K K̃
  unfold InCompletion at hnc; push Not at hnc; obtain ⟨γ, hγ⟩ := hnc
  obtain ⟨c₁, hc₁⟩ := no_least_valuation_sub_of_isImmediate hmem himm 0
  obtain ⟨c₂, hc₂⟩ := no_least_valuation_sub_of_isImmediate hmem himm c₁
  have hvc (a b : K) (h : valuation K̃ (η - aK b) < valuation K̃ (η - aK a)) :=
    (show (η - aK a) - (η - aK b) = aK (b - a) by rw [map_sub]; ring) ▸
      Valuation.map_sub_eq_of_lt_left (valuation K̃) h
  have hc1p : 0 < valuation K̃ (η - aK c₁) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
    fun h0 ↦ hmem (mem_bot.mpr ⟨c₁, (sub_eq_zero.mp h0).symm⟩))
  set x : K := (c₂ - c₁) / (c₁ - 0); have hx0 : x ≠ 0 := div_ne_zero (fun h0 ↦ hc1p.ne' (by
    rw [← hvc c₁ c₂ hc₂, h0, map_zero, map_zero])) (fun h0 ↦ (hc1p.trans hc₁).ne' (by
    rw [← hvc 0 c₁ hc₁, h0, map_zero, map_zero]))
  have hvx : valuation K x < 1 := (mapValueGroupWithZero_strictMono (A := K) (B := K̃)).lt_iff_lt.mp
    (by rw [map_one, mapValueGroupWithZero_valuation, show x = (c₂ - c₁) / (c₁ - 0) from rfl,
          map_div₀, map_div₀, hvc c₁ c₂ hc₂, hvc 0 c₁ hc₁, div_eq_mul_inv]
        simpa only [mul_inv_cancel₀ (hc1p.trans hc₁).ne'] using
          mul_lt_mul_of_pos_right hc₁ (inv_pos.mpr (hc1p.trans hc₁)))
  have hd0 : d ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hη; exact hmem (by rw [eq_zero_of_pow_eq_zero hη]; exact zero_mem _)
  obtain ⟨z₀, hz₀⟩ := valuation_surjective (K := K) (γ : ValueGroupWithZero K)
  set u₀ : K := z₀ ^ (p * p) / d; have hu₀0 : u₀ ≠ 0 :=
    div_ne_zero (pow_ne_zero _ fun h0 ↦ γ.ne_zero (by rw [← hz₀, h0, map_zero])) hd0
  obtain ⟨b, hb0, hvb1, hvbu⟩ :
      ∃ b, b ≠ 0 ∧ valuation K b < 1 ∧ valuation K b < valuation K u₀ := by
    rcases lt_or_ge (valuation K u₀) 1 with hu | hu
    · refine ⟨u₀ * x, mul_ne_zero hu₀0 hx0, ?_, ?_⟩
      · rw [map_mul]
        exact (mul_lt_mul_of_pos_right hu
          (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0))).trans (by rwa [one_mul])
      · rw [map_mul]; simpa [mul_one] using mul_lt_mul_of_pos_left hvx
          (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu₀0))
    · exact ⟨x, hx0, hvx, hvx.trans_le hu⟩
  refine ⟨b, hb0, fun c ↦ by_contra fun hge ↦ ?_⟩
  have hlt := mapValueGroupWithZero_strictMono (A := K) (B := K̃) (show valuation K
    (b ^ ((p - 1) * p) * d) < (γ : ValueGroupWithZero K) ^ (p * p) by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt)
        hp.out.pos)
      have hvdp : 0 < valuation K d := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hd0)
      have hbp : valuation K b ^ ((p - 1) * p) ≤ valuation K b := by
        rw [hm, pow_add, pow_one]
        exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hvb1.le)
      rw [map_mul, map_pow]
      have h1 := mul_lt_mul_of_pos_right (hbp.trans_lt hvbu) hvdp
      rwa [show u₀ = z₀ ^ (p * p) / d from rfl, map_div₀, map_pow, hz₀,
        div_mul_cancel₀ _ hvdp.ne'] at h1)
  rw [mapValueGroupWithZero_valuation, map_mul, map_pow, ← hη, pow_mul, ← mul_pow, map_pow,
    map_pow, pow_mul] at hlt
  exact not_lt_of_ge ((pow_le_pow_left₀ zero_le (pow_le_pow_left₀ zero_le (hγ c) p) p).trans
    (pow_le_pow_left₀ zero_le (not_lt.mp hge) p)) hlt

/-- **Kuhlmann, §14.3, Proposition 14.17**: an immediate purely inseparable degree-`p` extension
`K(η)/K` with `η ∉ K^c` yields a dependent Artin–Schreier defect extension `K(ϑ)/K`. -/
theorem exists_dependentArtinSchreierDefect_of_not_inCompletion {d : K} {η : K̃}
    (hη : η ^ p = algebraMap K K̃ d) (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮η⟯) (hnc : ¬ InCompletion K η) :
    ∃ a : K, ∃ ϑ : K̃, ϑ ^ p - ϑ = algebraMap K K̃ a ∧
      ϑ ∉ (⊥ : IntermediateField K K̃) ∧ IsImmediateIn K K⟮ϑ⟯ ∧
      IsDependentArtinSchreierDefect p ϑ := by
  obtain ⟨b, hb, h14_6⟩ := exists_cond14_6_of_not_inCompletion hη hmem himm hnc
  obtain ⟨ϑ, hϑ⟩ := exists_artinSchreier_root (p := p) (d / b ^ p)
  obtain ⟨h1, h2, h3, -⟩ := artinSchreier_root_of_purelyInseparable hη hmem himm hb h14_6 hϑ
  exact ⟨d / b ^ p, ϑ, hϑ, h1, h2, h3⟩

end Proposition14_17
section Proposition14_18
/-- If `{v(ζ - c) | c ∈ K}` has no least element and `[K(β) : K] < p`, then some `c ∈ K`
approximates `ζ` strictly better than `β`. (Kuhlmann, §14.3) -/
theorem exists_valuation_sub_lt_of_finrank_lt {ζ β : K̃}
    (hno : letI := absoluteValuativeRel K; ∀ c : K, ∃ c₁ : K,
      valuation K̃ (ζ - algebraMap K K̃ c₁) < valuation K̃ (ζ - algebraMap K K̃ c))
    (hdeg : Module.finrank K K⟮β⟯ < p) :
    letI := absoluteValuativeRel K;
    ∃ c : K, valuation K̃ (ζ - algebraMap K K̃ c) < valuation K̃ (ζ - β) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  by_contra hall; push Not at hall
  have hlt (c : K) : valuation K̃ (ζ - β) < valuation K̃ (ζ - algebraMap K K̃ c) :=
    let ⟨c₁, hc₁⟩ := hno c; lt_of_le_of_lt (hall c₁) hc₁
  have := adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) β).isIntegral
  have hax := valuation_sub_inv_finrank_mul_trace_le_diameter β (by
    rw [ringChar_residueField]; exact Nat.not_dvd_of_pos_of_lt Module.finrank_pos hdeg)
  set c₀ : K := (Module.finrank K K⟮β⟯ : K)⁻¹ * Algebra.trace K K⟮β⟯ ⟨β, mem_adjoin_simple_self K β⟩
  obtain ⟨c₁, hc₁⟩ := hno c₀
  exact not_lt_of_ge (((show β - algebraMap K K̃ c₀ = (ζ - algebraMap K K̃ c₀) - (ζ - β) by ring) ▸
      Valuation.map_sub_eq_of_lt_left (valuation K̃) (hlt c₀)) ▸ hax.trans (diameter_le_iff.mpr
        fun σ ↦ (show β - σ β = (σ (ζ - β) - (ζ - β)) + (ζ - σ ζ) by rw [map_sub]; ring) ▸
          (Valuation.map_add_le_max' (valuation K̃) _ _).trans (max_le ((Valuation.map_sub_le
            (valuation K̃) (valuation_algEquiv_apply (⊤ : IntermediateField K K̃)
              ((topEquiv.trans σ).trans topEquiv.symm) ⟨ζ - β, trivial⟩).le le_rfl).trans
            (le_max_left _ _)) ((valuation_sub_le_diameter ζ σ).trans (le_max_right _ _)))))
    (max_lt (hlt c₀) ((diameter_le_valuation_sub_of_isHenselian ζ c₁).trans_lt hc₁))

/-- If `ζ ~_K η`, `f ∈ K[X]` has `1 ≤ deg f < p`, and the approximation value sets of `ζ` and
`f(ζ)` over `K` have no least element, then `f(ζ) ~_K f(η)`. (Kuhlmann, §14.3) -/
theorem approxEquiv_aeval_of_natDegree_lt {ζ η : K̃} {f : K[X]}
    (hnoζ : letI := absoluteValuativeRel K; ∀ c : K, ∃ c₁ : K,
      valuation K̃ (ζ - algebraMap K K̃ c₁) < valuation K̃ (ζ - algebraMap K K̃ c))
    (hnof : letI := absoluteValuativeRel K; ∀ c : K, ∃ c₁ : K,
      valuation K̃ (aeval ζ f - algebraMap K K̃ c₁) < valuation K̃ (aeval ζ f - algebraMap K K̃ c))
    (heq : letI := absoluteValuativeRel K; ApproxEquiv ζ η)
    (hpos : 1 ≤ f.natDegree) (hdeg : f.natDegree < p) :
    letI := absoluteValuativeRel K; ApproxEquiv (aeval ζ f) (aeval η f) := by
  let := absoluteValuativeRel K; let aK := algebraMap K K̃
  have hval_eq (b : K) : valuation K̃ (aeval ζ f - aK b) = valuation K̃ (aeval η f - aK b) := by
    set g : K[X] := f - C b; set s : Multiset K̃ := (g.map aK).roots
    have hg_deg : g.natDegree = f.natDegree :=
      natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C]; omega)
    have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg_deg; omega
    have hev (x : K̃) : aeval x f - aK b = aK g.leadingCoeff * (s.map (x - ·)).prod := by
      rw [show aeval x f - aK b = aeval x g by simp [g, aK, map_sub, aeval_C], aeval_def,
        eval₂_eq_eval_map]
      conv_lhs =>
        rw [(IsAlgClosed.splits (g.map aK)).eq_prod_roots,
          leadingCoeff_map_of_injective aK.injective]
      simp [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, s]
    rw [hev ζ, hev η, map_mul, map_mul, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]; congr 2; refine Multiset.map_congr rfl fun α hα ↦ ?_
    obtain ⟨c, hc⟩ := exists_valuation_sub_lt_of_finrank_lt hnoζ (by
      rw [adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (R := K) α).isIntegral]
      have hroot : aeval α g = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots (Polynomial.map_ne_zero hg0)).mp hα
      exact lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd K α hroot) hg0) (hg_deg.symm ▸ hdeg))
    change valuation K̃ (ζ - α) = valuation K̃ (η - α); rw [show η - α = (ζ - α) - (ζ - η) by ring]
    exact (Valuation.map_sub_eq_of_lt_left (valuation K̃) ((heq.2 c).trans hc)).symm
  have hlt (b : K) : valuation K̃ (aeval ζ f - aeval η f) < valuation K̃ (aeval ζ f - aK b) :=
    let ⟨b₁, hb₁⟩ := hnof b
    (show (aeval ζ f - aK b₁) - (aeval η f - aK b₁) = aeval ζ f - aeval η f by ring) ▸
      lt_of_le_of_lt (Valuation.map_sub_le (valuation K̃) le_rfl (hval_eq b₁).ge) hb₁
  exact ⟨fun b ↦ (hlt b).le, hlt⟩

/-- **Kuhlmann, §14.3, Proposition 14.18** (part 1): in an independent Artin–Schreier defect
extension `K(ϑ)/K`, no `ζ ∈ K(ϑ) \ K` satisfies `ζ ~_K η` for a purely inseparable `K(η)/K`. -/
theorem not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect {a : K} {ϑ ζ η : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮ϑ⟯) (hind : IsIndependentArtinSchreierDefect p ϑ)
    (hζ_in : ζ ∈ K⟮ϑ⟯) (hζ_not : ζ ∉ (⊥ : IntermediateField K K̃))
    (hpi : IsPurelyInseparable K K⟮η⟯) :
    ¬ (letI := absoluteValuativeRel K; ApproxEquiv ζ η) := by
  let := absoluteValuativeRel K; have : ExpChar K p := .prime hp.out; intro happrox
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hdeg_ϑ : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have := adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) ϑ).isIntegral
  have hle : K⟮ζ⟯ ≤ K⟮ϑ⟯ := adjoin_simple_le_iff.mpr hζ_in
  have hdeg_ζ : Module.finrank K K⟮ζ⟯ = p := by
    let : Algebra K⟮ζ⟯ K⟮ϑ⟯ := RingHom.toAlgebra (inclusion hle).toRingHom
    have : IsScalarTower K K⟮ζ⟯ K⟮ϑ⟯ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact (hp.out.eq_one_or_self_of_dvd _ ⟨Module.finrank K⟮ζ⟯ K⟮ϑ⟯,
      hdeg_ϑ.symm.trans (Module.finrank_mul_finrank K K⟮ζ⟯ K⟮ϑ⟯).symm⟩).resolve_left fun h1 ↦
      hζ_not ((finrank_eq_one_iff.mp h1) ▸ mem_adjoin_simple_self K ζ)
  have heq_f : K⟮ζ⟯ = K⟮ϑ⟯ := eq_of_le_of_finrank_eq hle (hdeg_ζ.trans hdeg_ϑ.symm)
  let pb := adjoin.powerBasis (Algebra.IsAlgebraic.isAlgebraic (R := K) ζ).isIntegral
  let ϑ' : K⟮ζ⟯ := ⟨ϑ, heq_f.symm ▸ mem_adjoin_simple_self K ϑ⟩
  let f : K[X] := ∑ i : Fin pb.dim, C (pb.basis.repr ϑ' i) * X ^ (i : ℕ)
  have hfϑ : aeval ζ f = ϑ := by
    simpa [f, map_sum, map_mul, map_pow, PowerBasis.coe_basis, Algebra.smul_def, aeval_X, aeval_C,
      pb, adjoin.powerBasis_gen] using congrArg Subtype.val (pb.basis.sum_repr ϑ')
  have hno_ϑ := no_least_valuation_sub_of_isImmediate hmem himm
  have happrox_ϑ : ApproxEquiv ϑ (aeval η f) := hfϑ ▸ approxEquiv_aeval_of_natDegree_lt
    (no_least_valuation_sub_of_isImmediate hζ_not (heq_f.symm ▸ himm)) (hfϑ.symm ▸ hno_ϑ) happrox
    (by_contra fun hlt ↦ hmem (mem_bot.mpr ⟨f.coeff 0, by
      have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
      simpa [aeval_C] using (congrArg (aeval ζ) hf0).symm.trans hfϑ⟩))
    (by have : pb.dim = p := by rw [← pb.finrank, hdeg_ζ]
        have : f.natDegree ≤ p - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
          (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt (this ▸ i.isLt))
        have := hp.out.pos; omega)
  let yL : K⟮η⟯ := ∑ i : Fin pb.dim,
    algebraMap K K⟮η⟯ (pb.basis.repr ϑ' i) * (⟨η, mem_adjoin_simple_self K η⟩ : K⟮η⟯) ^ (i : ℕ)
  obtain ⟨n, c, hc⟩ := (isPurelyInseparable_iff_pow_mem K p).mp hpi yL
  have hidem := (isIndependentArtinSchreierDefect_iff_isIdempotentDistance hϑ hmem himm).mp hind
  have hind_pow : ∀ k, (∀ γ ∈ distance ϑ, γ ^ p ^ k ∈ distance ϑ) ∧ (∃ ck : K, ϑ ^ p ^ k =
      ϑ + algebraMap K K̃ ck) ∧ (∀ x y : K̃, (x - y) ^ p ^ k = x ^ p ^ k - y ^ p ^ k) := fun k ↦ by
    induction k with
    | zero => exact ⟨fun _ h ↦ by simpa using h, ⟨0, by simp⟩, fun _ _ ↦ by simp⟩
    | succ k ih =>
      obtain ⟨h1, ⟨ck, h2⟩, h3⟩ := ih
      exact ⟨fun γ hγ ↦ by rw [pow_succ, pow_mul]; exact hidem _ (h1 γ hγ),
        ⟨a + ck ^ p, by
          rw [pow_succ, pow_mul, h2, add_pow_char, map_add, map_pow]; linear_combination hϑ⟩,
        fun x y ↦ by rw [pow_succ, pow_mul, h3, sub_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]⟩
  obtain ⟨hid_n, ⟨cn, hcn⟩, hsub_n⟩ := hind_pow n; obtain ⟨b, hb⟩ := hno_ϑ (c - cn)
  have hyL : (aeval η f) ^ p ^ n = algebraMap K K̃ c := by
    have h1 : aeval η f = (yL : K̃) := by simp [yL, f, map_sum, map_mul, map_pow, aeval_C, aeval_X]
    rw [h1, ← SubmonoidClass.coe_pow, ← hc]; rfl
  have hveq : valuation K̃ (ϑ - aeval η f) ^ p ^ n =
      valuation K̃ (ϑ - algebraMap K K̃ (c - cn)) := by
    rw [← map_pow]; congr 1; rw [hsub_n, hcn, hyL, map_sub]; ring
  exact not_lt_of_ge (hveq ▸ hid_n _ happrox_ϑ.1 b) hb

/-- **Kuhlmann, §14.3, Proposition 14.18**, (14.11): for any `ζ ∈ K(ϑ) \ K` in an independent
Artin–Schreier defect extension `K(ϑ)/K`, `dist(ζ, K) = dist(ζ, K^{1/p^∞})`. -/
theorem distance_eq_distance_perfectHull_of_isIndependentArtinSchreierDefect {a : K} {ϑ ζ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateIn K K⟮ϑ⟯) (hind : IsIndependentArtinSchreierDefect p ϑ)
    (hζ_in : ζ ∈ K⟮ϑ⟯) (hζ_not : ζ ∉ (⊥ : IntermediateField K K̃)) :
    letI := absoluteValuativeRel K; ∀ γ : ValueGroupWithZero K̃, γ ∈ distance ζ ↔
      ∀ η ∈ perfectHull (⊥ : IntermediateField K K̃), γ ≤ valuation K̃ (ζ - η) := by
  let := absoluteValuativeRel K; have : ExpChar K p := .prime hp.out
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  refine fun γ ↦ ⟨fun hγ η hη ↦ by_contra fun hlt ↦
    not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect hϑ hmem himm hind hζ_in
      hζ_not ((isPurelyInseparable_iff_pow_mem K p).mpr fun x ↦ by
        obtain ⟨n, hn⟩ := mem_perfectHull_iff.mp ((adjoin_simple_le_iff.mpr hη) x.2)
        rw [ringExpChar.eq K p] at hn
        obtain ⟨c, hc⟩ := mem_bot.mp hn; exact ⟨n, c, Subtype.ext hc⟩)
      ⟨fun c ↦ ((not_le.mp hlt).trans_le (hγ c)).le, fun c ↦ (not_le.mp hlt).trans_le (hγ c)⟩,
    fun h c ↦ h (algebraMap K K̃ c)
      (le_perfectHull (⊥ : IntermediateField K K̃) (mem_bot.mpr ⟨c, rfl⟩))⟩

end Proposition14_18
end ValuativeRel
