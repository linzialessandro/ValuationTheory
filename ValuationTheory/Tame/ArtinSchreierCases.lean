/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreier

/-!
# Artin–Schreier extensions of henselian fields, cases 1–2 (Kuhlmann, Lemma 13.18)

For a henselian valued field `(K, v)` of characteristic `p > 0` and an Artin–Schreier extension
`K(ϑ) | K` with `ϑ ^ p - ϑ = a`, we formalize cases 1 and 2 of Kuhlmann's Lemma 13.18 in
Mathlib's multiplicative valuation convention. Case 3 is in
`ValuationTheory/Tame/ArtinSchreierImmediate.lean`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.4 (Lemma 13.18).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_18

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- The set `{ v(a - c^p + c) | c ∈ K }` (Kuhlmann, §13.4, `v(a - ℘(K))`; additive maximal
elements correspond to multiplicative least elements). -/
def artinSchreierValueSet (p : ℕ) {F : Type*} [Field F] [ValuativeRel F] (a : F) :
    Set (ValueGroupWithZero F) :=
  Set.range fun c : F ↦ valuation F (a - (c ^ p - c))

private theorem valuation_eq_of_pow_eq {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x y : G} (h : x ^ p = y ^ p) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact ((pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).ne h).elim
  · exact heq
  · exact ((pow_lt_pow_left₀ hgt zero_le hp.out.ne_zero).ne' h).elim

omit [IsHenselian K] hp [CharP K p] in

/-- Helper for Kuhlmann Lemma 13.18. -/
theorem div_pow_mem_int {b d : K} (hb1 : 1 < valuation K b)
    (hd : valuation K (d ^ p) = valuation K b) : b / d ^ p ∈ 𝒪[K] :=
  mem_integer_iff_valuation_le_one.mpr
    (by rw [map_div₀, hd, div_self (lt_trans zero_lt_one hb1).ne'])

private theorem eq_one_and_eq_of_mul_le {e f : ℕ} (hfi : e * f ≤ p) (hf : p ≤ f) (he : 0 < e) :
    e = 1 ∧ f = p := by
  have he1 : e = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left e hf).trans (by rwa [one_mul])) hp.out.pos) he
  exact ⟨he1, le_antisymm (by simpa [he1] using hfi) hf⟩

private theorem residue_artinSchreier_ramification_inertia {L : Type*} [Field L] [Algebra K L]
    [ValuativeRel L] [ValuativeExtension K L] [FiniteDimensional K L]
    (hdeg : Module.finrank K L = p) {a_res : 𝓀[K]} {r : 𝓀[L]}
    (hr : r ^ p - r = algebraMap 𝓀[K] 𝓀[L] a_res)
    (hr_mem : r ∉ (⊥ : IntermediateField 𝓀[K] 𝓀[L])) :
    ValuativeExtension.ramificationIdx K L = 1 ∧ Module.finrank 𝓀[K] 𝓀[L] = p ∧
      IntermediateField.adjoin 𝓀[K] ({r} : Set 𝓀[L]) = ⊤ ∧ Algebra.IsSeparable 𝓀[K] 𝓀[L] := by
  have : CharP 𝓀[K] p := charP_residueField
  have hrf : Module.finrank 𝓀[K] 𝓀[K]⟮r⟯ = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier hr hr_mem).1
  have : IsGalois 𝓀[K] 𝓀[K]⟮r⟯ := isGalois_adjoin_artinSchreier hr
  have : FiniteDimensional 𝓀[K] 𝓀[L] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := L))
  obtain ⟨he, hf⟩ := eq_one_and_eq_of_mul_le (p := p)
    (hdeg ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := L))
    (by rw [← hrf]; exact Submodule.finrank_le 𝓀[K]⟮r⟯.toSubalgebra.toSubmodule)
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := L)))
  have htop : 𝓀[K]⟮r⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [hrf, ← hf]; exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm)
  exact ⟨he, hf, htop, AlgEquiv.Algebra.isSeparable
    ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)⟩

/-- **Kuhlmann, §13.4** (paragraph before Lemma 13.16): if `v(a) = 1` (additive `0`), then
`K(ϑ) / K` is tame and unramified, and `𝓀[K(ϑ)] / 𝓀[K]` is Artin–Schreier of degree `p`. -/
theorem isTame_and_isUnramified_of_valuation_eq_one {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (ha : valuation K a = 1) :
    IsTame K K⟮ϑ⟯ ∧ IsUnramified K K⟮ϑ⟯ ∧
      letI := absoluteValuativeRel K
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ∃ r : 𝓀[K⟮ϑ⟯],
        r ^ p - r = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]
          (IsLocalRing.residue 𝒪[K] ⟨a, mem_integer_iff_valuation_le_one.mpr ha.le⟩) ∧
        IntermediateField.adjoin 𝓀[K] ({r} : Set 𝓀[K⟮ϑ⟯]) = ⊤ ∧
        Module.finrank 𝓀[K] 𝓀[K⟮ϑ⟯] = p := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have : CharP 𝓀[K] p := charP_residueField
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  have hvϑ : valuation K⟮ϑ⟯ ϑ' = 1 := valuation_eq_one_of_artinSchreier_eq_one (by
    rw [show ϑ' ^ p - ϑ' = algebraMap K K⟮ϑ⟯ a from Subtype.ext hϑ,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), ha, map_one])
  let ϑO : 𝒪[K⟮ϑ⟯] := ⟨ϑ', mem_integer_iff_valuation_le_one.mpr hvϑ.le⟩
  let aO : 𝒪[K] := ⟨a, mem_integer_iff_valuation_le_one.mpr ha.le⟩
  let r : 𝓀[K⟮ϑ⟯] := IsLocalRing.residue 𝒪[K⟮ϑ⟯] ϑO
  have hr : r ^ p - r = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] aO) := by
    change IsLocalRing.residue 𝒪[K⟮ϑ⟯] ϑO ^ p - IsLocalRing.residue 𝒪[K⟮ϑ⟯] ϑO =
      IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯]) (IsLocalRing.residue 𝒪[K] aO)
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← map_sub]
    exact congrArg (IsLocalRing.residue 𝒪[K⟮ϑ⟯]) (Subtype.ext (Subtype.ext hϑ))
  have hr_mem : r ∉ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯]) := by
    intro h
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h
    obtain ⟨b, hb⟩ := exists_artinSchreier_root_of_residue_root aO
      ⟨y, (algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]).injective (by rw [map_sub, map_pow, hy, hr])⟩
    have hbK : b.1 ^ p - b.1 = a := congrArg Subtype.val hb
    obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := ϑ) (y := algebraMap K K̃ b.1)
      (by rw [hϑ, ← map_pow, ← map_sub, hbK])
    have hi_m :
        ZMod.castHom (dvd_refl p) K̃ i = algebraMap K K̃ (ZMod.castHom (dvd_refl p) K i) := by
      rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
    exact hmem (IntermediateField.mem_bot.mpr
      ⟨b.1 + ZMod.castHom (dvd_refl p) K i, by rw [map_add, ← hi_m, ← hi]⟩)
  obtain ⟨he, hf, htop, hsep⟩ := residue_artinSchreier_ramification_inertia hdeg hr hr_mem
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hdef : IsDefectlessIn K K⟮ϑ⟯ :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K⟮ϑ⟯).mpr
      (by rw [he, one_mul, hdeg]; exact hf)
  have hT : SatisfiesTameExtensionConditions K K⟮ϑ⟯ :=
    ⟨by simp [RamificationIdxCoprime, he],
      by simpa [ResidueFieldSeparable] using hsep, hdef⟩
  exact ⟨IsTame.of_le isTame_absoluteRamificationField
      (le_absoluteRamificationField_of_satisfiesTameExtensionConditions K⟮ϑ⟯ hT),
    by simpa [IsUnramified] using (ValuativeExtension.ramificationIdx_eq_one_iff).mp he,
    r, hr, htop, hf⟩

/-- **Kuhlmann, §13.4, Lemma 13.18 (bound)**: `1 ≤ v(a - c^p + c)` for all `c ∈ K`
(additive: `v(a - ℘(K)) ≤ 0`). -/
theorem one_le_of_mem_artinSchreierValueSet {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    {γ : ValueGroupWithZero K} (hγ : γ ∈ artinSchreierValueSet p a) : 1 ≤ γ := by
  obtain ⟨c, rfl⟩ := hγ; by_contra hlt; push Not at hlt
  obtain ⟨d, hd⟩ := mem_artinSchreierRange_of_valuation_lt_one hlt
  have hcd : (c + d) ^ p - (c + d) = a := by rw [add_pow_char]; linear_combination hd
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  obtain ⟨i, hi⟩ := artinSchreier_eq_add_zmod (x := ϑ) (y := algebraMap K K̃ (c + d))
    (by rw [hϑ, ← map_pow, ← map_sub, hcd])
  have hi_m : ZMod.castHom (dvd_refl p) K̃ i = algebraMap K K̃ (ZMod.castHom (dvd_refl p) K i) := by
    rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast, map_natCast]
  exact hmem (IntermediateField.mem_bot.mpr
    ⟨c + d + ZMod.castHom (dvd_refl p) K i, by rw [map_add, ← hi_m, ← hi]⟩)

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 1)**: if `v(a - ℘(K))` has multiplicative least element
`1` (additive maximal element `0`), then `K(ϑ) / K` is tame and unramified, and `𝓀[K(ϑ)] / 𝓀[K]`
is Artin–Schreier of degree `p`. -/
theorem artinSchreier_case1 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (h1 : IsLeast (artinSchreierValueSet p a) 1) :
    IsTame K K⟮ϑ⟯ ∧ IsUnramified K K⟮ϑ⟯ ∧
      letI := absoluteValuativeRel K
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ∃ (b : K) (hb : valuation K b = 1) (r : 𝓀[K⟮ϑ⟯]),
        r ^ p - r = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]
          (IsLocalRing.residue 𝒪[K] ⟨b, mem_integer_iff_valuation_le_one.mpr hb.le⟩) ∧
        IntermediateField.adjoin 𝓀[K] ({r} : Set 𝓀[K⟮ϑ⟯]) = ⊤ ∧
        Module.finrank 𝓀[K] 𝓀[K⟮ϑ⟯] = p := by
  obtain ⟨c, hc⟩ := h1.1
  let b : K := a - (c ^ p - c); let ϑ' : K̃ := ϑ - algebraMap K K̃ c
  have : CharP K̃ p := charP_of_injective_algebraMap (algebraMap K K̃).injective p
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap K K̃ b := by
    simp only [ϑ', b, sub_pow_char, map_sub, map_pow]; linear_combination hϑ
  have hneg : (-c) ^ p = -(c ^ p) := eq_neg_of_add_eq_zero_left
    (by rw [← add_pow_char, neg_add_cancel, zero_pow hp.out.ne_zero])
  have heq : K⟮ϑ⟯ = K⟮ϑ'⟯ :=
    adjoin_eq_of_artinSchreier_sub_mem hϑ hϑ' ⟨-c, by simp only [b, hneg]; ring⟩
  have hmem' : ϑ' ∉ (⊥ : IntermediateField K K̃) := fun h ↦ by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    exact hmem (IntermediateField.mem_bot.mpr ⟨x + c, by rw [map_add]; linear_combination hx⟩)
  suffices ∀ (L : IntermediateField K K̃), L = K⟮ϑ'⟯ →
      IsTame K L ∧ IsUnramified K L ∧
        letI := absoluteValuativeRel K
        haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
        letI := ValuativeRel.comap (algebraMap L K̃)
        haveI : ValuativeExtension K L :=
          ValuativeExtension.valuativeExtension_of_intermediateField L
        ∃ (b : K) (hb : valuation K b = 1) (r : 𝓀[L]),
          r ^ p - r = algebraMap 𝓀[K] 𝓀[L]
            (IsLocalRing.residue 𝒪[K] ⟨b, mem_integer_iff_valuation_le_one.mpr hb.le⟩) ∧
          IntermediateField.adjoin 𝓀[K] ({r} : Set 𝓀[L]) = ⊤ ∧
          Module.finrank 𝓀[K] 𝓀[L] = p from this K⟮ϑ⟯ heq
  rintro L rfl
  obtain ⟨hT, hU, r, hr, htop, hf⟩ := isTame_and_isUnramified_of_valuation_eq_one hϑ' hmem' hc
  exact ⟨hT, hU, b, hc, r, hr, htop, hf⟩

private theorem isLeast_of_case2_1_or_2_2 {a c : K} (hb1 : 1 < valuation K (a - (c ^ p - c)))
    (hcase : (¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - (c ^ p - c))) ∨
      ∃ (d : K) (hd : valuation K (d ^ p) = valuation K (a - (c ^ p - c))),
        ¬ ∃ y : 𝓀[K], y ^ p =
          IsLocalRing.residue 𝒪[K] ⟨(a - (c ^ p - c)) / d ^ p, div_pow_mem_int hb1 hd⟩) :
    IsLeast (artinSchreierValueSet p a) (valuation K (a - (c ^ p - c))) := by
  refine ⟨⟨c, rfl⟩, ?_⟩; rintro _ ⟨c₁, rfl⟩; by_contra hlt; push Not at hlt
  set b := a - (c ^ p - c); set x := c₁ - c
  have hsub : a - (c₁ ^ p - c₁) = b - (x ^ p - x) := by
    rw [show c₁ = x + c by ring, add_pow_char]; simp only [b]; ring
  rw [hsub] at hlt
  have hvx_eq : valuation K (x ^ p - x) = valuation K b := by
    rcases lt_trichotomy (valuation K (x ^ p - x)) (valuation K b) with h1 | h2 | h3
    · rw [Valuation.map_sub_eq_of_lt_left (valuation K) h1] at hlt; exact (lt_irrefl _ hlt).elim
    · exact h2
    · rw [Valuation.map_sub_eq_of_lt_right (valuation K) h3] at hlt
      exact (not_lt_of_ge h3.le hlt).elim
  obtain ⟨hx1, hxp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (hvx_eq.symm ▸ hb1)
  have hxp' : valuation K (x ^ p) = valuation K b := by rw [map_pow, hxp, hvx_eq]
  rcases hcase with h21 | ⟨d, hd, h22⟩
  · exact h21 ⟨x, hxp'⟩
  · have hvx_lt : valuation K x < valuation K b :=
      (lt_self_pow₀ hx1 hp.out.one_lt).trans_eq (hxp.trans hvx_eq)
    have hbxp : valuation K (b - x ^ p) < valuation K b := by
      rw [show b - x ^ p = (b - (x ^ p - x)) + (-x) by ring]
      refine lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K) _ _) ?_
      simpa [Valuation.map_neg] using max_lt hlt hvx_lt
    have hx0 : x ≠ 0 := fun h ↦ (lt_trans zero_lt_one hb1).ne'
      (by rw [← hxp', h, zero_pow hp.out.ne_zero, map_zero])
    have hvxd : valuation K (x / d) = 1 := valuation_eq_of_pow_eq (p := p) (by
      rw [← map_pow, one_pow, div_pow, map_div₀, hxp', hd, div_self (lt_trans zero_lt_one hb1).ne'])
    have hdiv1 : valuation K (b / x ^ p - 1) < 1 := by
      rw [div_sub_one (pow_ne_zero p hx0), map_div₀, hxp', div_eq_mul_inv]
      have hpos : 0 < valuation K b := lt_trans zero_lt_one hb1
      exact (mul_lt_mul_of_pos_right hbxp (inv_pos.mpr hpos)).trans_eq (mul_inv_cancel₀ hpos.ne')
    have hres1 : IsLocalRing.residue 𝒪[K] ⟨b / x ^ p, div_pow_mem_int hb1 hxp'⟩ = 1 := by
      rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[K]), ← map_sub,
        IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
      exact hdiv1
    refine h22 ⟨IsLocalRing.residue 𝒪[K] ⟨x / d, mem_integer_iff_valuation_le_one.mpr hvxd.le⟩, ?_⟩
    rw [← map_pow, ← one_mul (IsLocalRing.residue 𝒪[K] _), ← hres1, ← map_mul]
    congr 1; apply Subtype.ext
    change (b / x ^ p) * (x / d) ^ p = b / d ^ p
    rw [div_pow, div_mul_div_comm, mul_comm b, mul_div_mul_left _ _ (pow_ne_zero p hx0)]

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 2.1)**: if `v(a - c^p + c) ∉ p vK`, then it is
multiplicatively least (additively maximal) in `v(a - ℘(K))`, `e = p = [K(ϑ) : K]`, and
`K(ϑ) / K` is defectless and purely wild. -/
theorem artinSchreier_case2_1 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    {c : K} (h21 : ¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - (c ^ p - c))) :
    IsLeast (artinSchreierValueSet p a) (valuation K (a - (c ^ p - c))) ∧
      1 < valuation K (a - (c ^ p - c)) ∧
      IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ ∧
      letI := absoluteValuativeRel K
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p := by
  set b := a - (c ^ p - c)
  have hb1 : 1 < valuation K b :=
    lt_of_le_of_ne (one_le_of_mem_artinSchreierValueSet hϑ hmem ⟨c, rfl⟩)
      fun h1 ↦ h21 ⟨1, by rw [one_pow, map_one, h1]⟩
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have : CharP K⟮ϑ⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮ϑ⟯).injective p
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - algebraMap K K⟮ϑ⟯ c
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap K K⟮ϑ⟯ b := by
    have h1 : (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) ^ p -
        ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ = algebraMap K K⟮ϑ⟯ a := Subtype.ext hϑ
    simp only [ϑ', b, sub_pow_char, map_sub, map_pow]; linear_combination h1
  obtain ⟨hvϑ1, hvϑp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := ϑ') (by
    rw [hϑ', ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯),
      ← map_one (ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯)]
    exact ValuativeExtension.mapValueGroupWithZero_strictMono hb1)
  let u : (ValueGroupWithZero K⟮ϑ⟯)ˣ :=
    Units.mk0 (valuation K⟮ϑ⟯ ϑ') (lt_trans zero_lt_one hvϑ1).ne'
  let q : ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯ := QuotientGroup.mk u
  have hq_ne : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
    obtain ⟨d, hd⟩ := valuation_surjective (K := K) v.1
    refine h21 ⟨d, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective ?_⟩
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow, map_pow,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
      show ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
      show u.1 = valuation K⟮ϑ⟯ ϑ' from rfl, hvϑp, hϑ',
      ValuativeExtension.mapValueGroupWithZero_valuation]
  have hqp : q ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation K b) (lt_trans zero_lt_one hb1).ne', Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ (valuation K b) = (valuation K⟮ϑ⟯ ϑ') ^ p
    rw [hvϑp, hϑ', ValuativeExtension.mapValueGroupWithZero_valuation]
  have hord : orderOf q = p :=
    (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp)).resolve_left
      fun h1 ↦ hq_ne (orderOf_eq_one_iff.mp h1)
  have hdvd : p ∣ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := by
    have : Finite (ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := K⟮ϑ⟯)
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card, ← hord]
    exact orderOf_dvd_natCard q
  have hfi := hdeg ▸
    ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  obtain ⟨hf, he⟩ := eq_one_and_eq_of_mul_le (p := p) (by rwa [mul_comm])
    (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))) hdvd)
    (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hdef : IsDefectlessIn K K⟮ϑ⟯ :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K⟮ϑ⟯).mpr
      (by rw [he, hf, mul_one, hdeg])
  have hnt : ¬ IsTame K K⟮ϑ⟯ := fun hT ↦ by
    have hcop := (hT K⟮ϑ⟯ le_rfl inferInstance).1
    simp only [RamificationIdxCoprime, he, ringExpChar_residueField (K := K) (p := p)] at hcop
    exact hp.out.ne_one (by simpa using hcop)
  exact ⟨isLeast_of_case2_1_or_2_2 hb1 (Or.inl h21), hb1, hdef,
    isPurelyWild_of_not_isTame_artinSchreier hϑ hmem hnt, he⟩

private theorem finrank_and_not_separable_of_pow_prime {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] {r : E} {α : F} (hr : r ^ p = algebraMap F E α)
    (hnp : ¬ ∃ y : F, y ^ p = α) : Module.finrank F F⟮r⟯ = p ∧ ¬ Algebra.IsSeparable F E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have haeval : aeval r (X ^ p - C α) = 0 := by simp [hr]
  have hint : IsIntegral F r := ⟨X ^ p - C α, (monic_X_pow p).sub_of_left (by
    rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hp.out.pos)), haeval⟩
  have hmap_eq : (X ^ p - C α).map (algebraMap F E) = (X - C r) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hr, map_pow]
  obtain ⟨k, hk_le, hassoc⟩ := (dvd_prime_pow (Polynomial.irreducible_X_sub_C r).prime p).mp
    (hmap_eq ▸ Polynomial.map_dvd (algebraMap F E) (minpoly.dvd F r haeval))
  have heq : (minpoly F r).map (algebraMap F E) = (X - C r) ^ k :=
    (Polynomial.eq_of_monic_of_associated ((monic_X_sub_C r).pow k) ((minpoly.monic hint).map _)
      hassoc.symm).symm
  have hk_eq : k = (minpoly F r).natDegree := by
    have := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
    exact this.symm
  have hk_p : k = p := by
    by_contra hne
    have hcop : Nat.Coprime k p := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (hk_eq ▸ minpoly.natDegree_pos hint)
        (lt_of_le_of_ne hk_le hne))).symm
    have h0 := congrArg (fun q : E[X] ↦ q.coeff 0) heq
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero ((X - C r) ^ k), eval_pow,
      eval_sub, eval_X, eval_C, zero_sub, neg_pow] at h0
    let c : F := (-1) ^ k * (minpoly F r).coeff 0
    have hc : algebraMap F E c = r ^ k := by
      simp only [c, map_mul, map_pow, map_neg, map_one, h0, ← mul_pow, neg_one_mul, neg_neg]
    have hr0 : r ≠ 0 := fun h0 ↦ hnp ⟨0, (algebraMap F E).injective (by
      rw [map_pow, map_zero, ← hr, h0])⟩
    have hbez := Nat.gcd_eq_gcd_ab k p; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hr_m : r = algebraMap F E (c ^ Nat.gcdA k p * α ^ Nat.gcdB k p) := by
      rw [map_mul, map_zpow₀, map_zpow₀, hc, ← hr, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
        ← zpow_mul, ← zpow_add₀ hr0, ← hbez, zpow_one]
    exact hnp ⟨c ^ Nat.gcdA k p * α ^ Nat.gcdB k p,
      (algebraMap F E).injective (by rw [map_pow, ← hr_m, hr])⟩
  have hmin : minpoly F r = X ^ p - C α :=
    Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
      (by rw [heq, hk_p, hmap_eq])
  refine ⟨by rw [IntermediateField.adjoin.finrank hint, ← hk_eq, hk_p], fun hsep ↦ ?_⟩
  have hs := hsep.isSeparable F r; rw [IsSeparable, hmin, Polynomial.Separable] at hs
  have hder : derivative (X ^ p - C α) = 0 := by simp [derivative_sub, derivative_X_pow]
  rw [hder] at hs
  have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit (isCoprime_zero_right.mp hs)
  rw [natDegree_X_pow_sub_C] at hdeg0; exact hp.out.ne_zero hdeg0

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 2.2)**: if `v(d^p) = v(a - c^p + c) > 1` (additive `< 0`)
and the residue of `(a - c^p + c) / d^p` is not a `p`-th power in `𝓀[K]`, then `v(a - c^p + c)`
is multiplicatively least (additively maximal), `f = p = [K(ϑ) : K]`, and `K(ϑ) / K` is defectless
and purely wild. -/
theorem artinSchreier_case2_2 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    {c d : K} (hb1 : 1 < valuation K (a - (c ^ p - c)))
    (hd : valuation K (d ^ p) = valuation K (a - (c ^ p - c)))
    (h22 : ¬ ∃ y : 𝓀[K], y ^ p =
      IsLocalRing.residue 𝒪[K] ⟨(a - (c ^ p - c)) / d ^ p, div_pow_mem_int hb1 hd⟩) :
    IsLeast (artinSchreierValueSet p a) (valuation K (a - (c ^ p - c))) ∧
      IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ ∧
      letI := absoluteValuativeRel K
      haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p := by
  set b := a - (c ^ p - c)
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have : CharP K⟮ϑ⟯ p := charP_of_injective_algebraMap (algebraMap K K⟮ϑ⟯).injective p
  have : CharP 𝓀[K] p := charP_residueField
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - algebraMap K K⟮ϑ⟯ c
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap K K⟮ϑ⟯ b := by
    have h1 : (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) ^ p -
        ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ = algebraMap K K⟮ϑ⟯ a := Subtype.ext hϑ
    simp only [ϑ', b, sub_pow_char, map_sub, map_pow]; linear_combination h1
  obtain ⟨hvϑ1, hvϑp⟩ := one_lt_valuation_and_pow_eq_of_one_lt_artinSchreier (x := ϑ') (by
    rw [hϑ', ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯),
      ← map_one (ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯)]
    exact ValuativeExtension.mapValueGroupWithZero_strictMono hb1)
  have hvd : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ d) = valuation K⟮ϑ⟯ ϑ' :=
    valuation_eq_of_pow_eq (p := p) (by
      rw [← map_pow, ← map_pow, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K)
        (B := K⟮ϑ⟯), hd, ValuativeExtension.mapValueGroupWithZero_valuation, ← hϑ', hvϑp])
  let uL : K⟮ϑ⟯ := ϑ' / algebraMap K K⟮ϑ⟯ d
  have hvuL : valuation K⟮ϑ⟯ uL = 1 := by
    rw [map_div₀, hvd, div_self (lt_trans zero_lt_one hvϑ1).ne']
  let uO : 𝒪[K⟮ϑ⟯] := ⟨uL, mem_integer_iff_valuation_le_one.mpr hvuL.le⟩
  let bdO : 𝒪[K] := ⟨b / d ^ p, div_pow_mem_int hb1 hd⟩
  have hdiff_lt : valuation K⟮ϑ⟯ (uL ^ p - algebraMap K K⟮ϑ⟯ (b / d ^ p)) < 1 := by
    have heq : uL ^ p - algebraMap K K⟮ϑ⟯ (b / d ^ p) = ϑ' / algebraMap K K⟮ϑ⟯ (d ^ p) := by
      simp only [uL, map_div₀, map_pow, div_pow]
      rw [← sub_div, show ϑ' ^ p - algebraMap K K⟮ϑ⟯ b = ϑ' by linear_combination hϑ']
    rw [heq, map_div₀, map_pow, map_pow, hvd, div_eq_mul_inv]
    have hpos : 0 < valuation K⟮ϑ⟯ ϑ' ^ p := lt_trans zero_lt_one (one_lt_pow₀ hvϑ1 hp.out.ne_zero)
    exact (mul_lt_mul_of_pos_right (lt_self_pow₀ hvϑ1 hp.out.one_lt) (inv_pos.mpr hpos)).trans_eq
      (mul_inv_cancel₀ hpos.ne')
  have hres_eq : (IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO) ^ p =
      algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] bdO) := by
    rw [← sub_eq_zero]
    change IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO ^ p -
      IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯]) (IsLocalRing.residue 𝒪[K] bdO) = 0
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
    exact hdiff_lt
  obtain ⟨hrf, hnotsep⟩ := finrank_and_not_separable_of_pow_prime hres_eq h22
  have : FiniteDimensional 𝓀[K] 𝓀[K⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
  obtain ⟨he, hf⟩ := eq_one_and_eq_of_mul_le (p := p)
    (hdeg ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯))
    (by rw [← hrf]
        exact Submodule.finrank_le 𝓀[K]⟮IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO⟯.toSubalgebra.toSubmodule)
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯)))
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hdef : IsDefectlessIn K K⟮ϑ⟯ :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K K⟮ϑ⟯).mpr
      (by rw [he, one_mul, hdeg]; exact hf)
  have hnt : ¬ IsTame K K⟮ϑ⟯ := fun hT ↦
    hnotsep (by simpa [ResidueFieldSeparable] using (hT K⟮ϑ⟯ le_rfl inferInstance).2.1)
  exact ⟨isLeast_of_case2_1_or_2_2 hb1 (Or.inr ⟨d, hd, h22⟩), hdef,
    isPurelyWild_of_not_isTame_artinSchreier hϑ hmem hnt, hf⟩

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 2 equivalence)**: `v(a - ℘(K))` has a multiplicative
least element `> 1` (additive maximal `< 0`) iff Case 2.1 or Case 2.2 holds.

Case 2.2 is stated with `v(a - c^p + c) > 1` (additive `< 0`), the standing assumption
`vb < 0` of the proof. Without it, `v(a - c^p + c) = 1` with a residue that is not a `p`-th
power would satisfy the 2.2 condition while `v(a - ℘(K))` has least element `1` (case 1). -/
theorem artinSchreier_case2_iff {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃)) :
    (∃ γ, IsLeast (artinSchreierValueSet p a) γ ∧ 1 < γ) ↔
      ∃ c : K,
        (¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - (c ^ p - c))) ∨
        (∃ hb1 : 1 < valuation K (a - (c ^ p - c)),
          ∃ (d : K) (hd : valuation K (d ^ p) = valuation K (a - (c ^ p - c))),
            ¬ ∃ y : 𝓀[K], y ^ p =
              IsLocalRing.residue 𝒪[K] ⟨(a - (c ^ p - c)) / d ^ p,
                div_pow_mem_int hb1 hd⟩) := by
  constructor
  · rintro ⟨_, hleast, h1⟩; obtain ⟨c, rfl⟩ := hleast.1; dsimp only at h1 hleast
    refine ⟨c, ?_⟩; by_contra hnot; push Not at hnot
    obtain ⟨⟨d, hd⟩, h22⟩ := hnot; obtain ⟨y, hy⟩ := h22 h1 d hd
    obtain ⟨d₁, rfl⟩ := IsLocalRing.residue_surjective y
    set b := a - (c ^ p - c)
    have hdiff : valuation K (b / d ^ p - d₁.1 ^ p) < 1 := by
      have h0 : IsLocalRing.residue 𝒪[K] (⟨b / d ^ p, div_pow_mem_int h1 hd⟩ - d₁ ^ p) = 0 := by
        rw [map_sub, map_pow, ← hy, sub_self]
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one] at h0
    have hvd1 : valuation K d₁.1 = 1 := valuation_eq_of_pow_eq (p := p) (by
      rw [one_pow, ← map_pow]
      have hbd : valuation K (b / d ^ p) = 1 := by
        rw [map_div₀, hd, div_self (lt_trans zero_lt_one h1).ne']
      rcases lt_or_ge (valuation K (d₁.1 ^ p)) 1 with hlt | hge
      · have hle := Valuation.map_add_le_max' (valuation K) (b / d ^ p - d₁.1 ^ p) (d₁.1 ^ p)
        rw [sub_add_cancel] at hle
        exact (not_lt_of_ge (hbd ▸ hle) (max_lt hdiff hlt)).elim
      · exact le_antisymm
          (by rw [map_pow]; exact pow_le_one₀ zero_le (mem_integer_iff_valuation_le_one.mp d₁.2))
          hge)
    have hvd_gt : 1 < valuation K d := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (hd ▸ (by rw [map_pow]; exact pow_le_one₀ zero_le hle)) h1
    have hd0 : d ≠ 0 := fun h0 ↦ (lt_trans zero_lt_one h1).ne'
      (by rw [← hd, h0, zero_pow hp.out.ne_zero, map_zero])
    have h1_lt : valuation K (b - (d * d₁.1) ^ p) < valuation K b := by
      rw [mul_pow, show b - d ^ p * d₁.1 ^ p = d ^ p * (b / d ^ p - d₁.1 ^ p) by
        rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero p hd0)], map_mul, hd]
      exact (mul_lt_mul_of_pos_left hdiff (lt_trans zero_lt_one h1)).trans_eq (mul_one _)
    have h2_lt : valuation K (d * d₁.1) < valuation K b := by
      rw [map_mul, hvd1, mul_one, ← hd, map_pow]; exact lt_self_pow₀ hvd_gt hp.out.one_lt
    let c₁ : K := c + d * d₁.1
    have hc1_lt : valuation K (a - (c₁ ^ p - c₁)) < valuation K b := by
      rw [show a - (c₁ ^ p - c₁) = (b - (d * d₁.1) ^ p) + d * d₁.1 by
        simp only [c₁, b, add_pow_char]; ring]
      exact lt_of_le_of_lt (Valuation.map_add_le_max' (valuation K) _ _) (max_lt h1_lt h2_lt)
    exact not_lt_of_ge (hleast.2 ⟨c₁, rfl⟩) hc1_lt
  · rintro ⟨c, h21 | ⟨hb1, d, hd, h22⟩⟩
    · obtain ⟨hleast, hb1, _⟩ := artinSchreier_case2_1 hϑ hmem h21; exact ⟨_, hleast, hb1⟩
    · obtain ⟨hleast, _⟩ := artinSchreier_case2_2 hϑ hmem hb1 hd h22; exact ⟨_, hleast, hb1⟩

/-- **Kuhlmann, §13.4, Lemma 13.18 (case 2)**: if `v(a - ℘(K))` has a multiplicative least
element `> 1` (additive maximal `< 0`), then `K(ϑ) / K` is defectless and purely wild. -/
theorem artinSchreier_case2 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap K K̃ a) (hmem : ϑ ∉ (⊥ : IntermediateField K K̃))
    (h2 : ∃ γ, IsLeast (artinSchreierValueSet p a) γ ∧ 1 < γ) :
    IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ := by
  rcases (artinSchreier_case2_iff hϑ hmem).mp h2 with ⟨c, h21 | ⟨hb1, d, hd, h22⟩⟩
  · exact ⟨(artinSchreier_case2_1 hϑ hmem h21).2.2.1, (artinSchreier_case2_1 hϑ hmem h21).2.2.2.1⟩
  · exact ⟨(artinSchreier_case2_2 hϑ hmem hb1 hd h22).2.1,
      (artinSchreier_case2_2 hϑ hmem hb1 hd h22).2.2.1⟩


end Lemma13_18

end ValuativeRel
