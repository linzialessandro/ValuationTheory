/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Kummer

/-!
# Kummer extensions of valued fields: valuation cases (Kuhlmann, §13.5)

We formalize Kuhlmann §13.5, Lemma 13.20, for an arbitrary valued field of residue
characteristic `p`, in Mathlib's multiplicative valuation convention (additive `v(b) ∉ p vK`,
`v(b) ∈ p vK`, `v(x) = 0` correspond to `¬ ∃ d : K, v(d ^ p) = v(b)`,
`∃ d : K, v(d ^ p) = v(b)`, `v(x) = 1`): `ValuativeRel.kummer_case1`,
`ValuativeRel.kummer_case2`, `ValuativeRel.kummer_case2_1`, `ValuativeRel.kummer_case2_2`,
and, for henselian `K`, `ValuativeRel.isPurelyWild_of_kummer_case1` and
`ValuativeRel.isPurelyWild_of_kummer_case2_1`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.5 (Lemma 13.20).
-/

@[expose] public section

open Polynomial IntermediateField
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Lemma13_20

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Kuhlmann, §13.5, Lemma 13.20 (case 2)**: if `v(b) ∈ p vK` (multiplicative:
`∃ c : K, v(c ^ p) = v(b)`) and `b ≠ 0`, then there exists `d ∈ Kˣ` (`d ≠ 0`) such that
`v(d ^ p * b) = 1` (additive `0`) and `K(ϑ) = K(d ϑ)`. -/
theorem kummer_case2 {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    {b : K} (hb : b ≠ 0) (ϑ : L) (hv : ∃ c : K, valuation K (c ^ p) = valuation K b) :
    ∃ d : K, d ≠ 0 ∧ valuation K (d ^ p * b) = 1 ∧ K⟮ϑ⟯ = K⟮algebraMap K L d * ϑ⟯ := by
  obtain ⟨c, hc⟩ := hv
  have hb0 : valuation K b ≠ 0 := (Valuation.ne_zero_iff _).mpr hb
  have hc0 : c ≠ 0 := fun h ↦ hb0 (by rw [← hc, h, zero_pow hp.out.ne_zero, map_zero])
  refine ⟨c⁻¹, inv_ne_zero hc0, ?_, (adjoin_mul_eq_adjoin (inv_ne_zero hc0) ϑ).symm⟩
  rw [map_mul, inv_pow, map_inv₀, hc, inv_mul_cancel₀ hb0]

/-- **Kuhlmann, §13.5, Lemma 13.20 (case 2.2)**: if `v(d ^ p * b) = 1` (additive `0`) with
`d ≠ 0` and the residue of `d ^ p * b` is a `p`-th power in `𝓀[K]`, then there exists a unit
`d₁ ∈ 𝒪[K]ˣ` (`IsUnit d₁`) such that the residue of `d₁ ^ p * (d ^ p * b)` is `1` and
`K(ϑ) = K(d₁ d ϑ)`. -/
theorem kummer_case2_2 {K L : Type*} [Field K] [Field L] [Algebra K L] [ValuativeRel K]
    {b d : K} (hd : d ≠ 0) (ϑ : L) (hv : valuation K (d ^ p * b) = 1)
    (hres : ∃ y : 𝓀[K], y ^ p =
      IsLocalRing.residue 𝒪[K] ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩) :
    ∃ d₁ : 𝒪[K], IsUnit d₁ ∧
      IsLocalRing.residue 𝒪[K]
        (d₁ ^ p * ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩) = 1 ∧
      K⟮ϑ⟯ = K⟮algebraMap K L (d₁.1 * d) * ϑ⟯ := by
  obtain ⟨y, hy⟩ := hres
  have hres_ne :
      IsLocalRing.residue 𝒪[K] ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩ ≠ 0 := by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
    exact hv.not_lt
  have hy0 : y ≠ 0 := fun h ↦ hres_ne (by rw [← hy, h, zero_pow hp.out.ne_zero])
  obtain ⟨d₁, hd₁⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) y⁻¹
  have hd₁_unit : IsUnit d₁ := by
    by_contra hnu
    have h0 : IsLocalRing.residue 𝒪[K] d₁ = 0 :=
      (IsLocalRing.residue_eq_zero_iff d₁).mpr ((IsLocalRing.mem_maximalIdeal d₁).mpr hnu)
    exact inv_ne_zero hy0 (hd₁.symm.trans h0)
  have hd₁0 : d₁.1 ≠ 0 := fun h ↦ by
    have : d₁ = 0 := Subtype.ext h
    exact not_isUnit_zero (this ▸ hd₁_unit)
  refine ⟨d₁, hd₁_unit, ?_, (adjoin_mul_eq_adjoin (mul_ne_zero hd₁0 hd) ϑ).symm⟩
  rw [map_mul, map_pow, hd₁, ← hy, inv_pow, inv_mul_cancel₀ (pow_ne_zero p hy0)]

private theorem isDefectlessIn_of_ramificationIdx_mul_inertiaDeg_eq {K L : Type*}
    [Field K] [Field L] [Algebra K L] [ValuativeRel K] [wL : ValuativeRel L]
    [hKL : ValuativeExtension K L] [FiniteDimensional K L]
    (h : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L =
      Module.finrank K L) : IsDefectlessIn K L := by
  rw [isDefectlessIn_iff_finrank_le_finsum]
  let : Fintype (extensions K L) := Fintype.ofFinite (extensions K L)
  rw [finsum_eq_sum_of_fintype]
  let w₀ : extensions K L := ⟨wL, hKL⟩
  calc Module.finrank K L
      = extensionRamificationIdx w₀ * extensionInertiaDeg w₀ := h.symm
    _ ≤ ∑ w : extensions K L, extensionRamificationIdx w * extensionInertiaDeg w :=
          Finset.single_le_sum (f := fun w ↦ extensionRamificationIdx w * extensionInertiaDeg w)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ w₀)

private theorem finrank_adjoin_le_of_pow_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    {b : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L b) :
    FiniteDimensional K K⟮ϑ⟯ ∧ Module.finrank K K⟮ϑ⟯ ≤ p := by
  have haeval : aeval ϑ (X ^ p - C b) = 0 := by simp [hϑ]
  have hint : IsIntegral K ϑ :=
    ⟨X ^ p - C b, Polynomial.monic_X_pow_sub_C b hp.out.ne_zero, haeval⟩
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  have h := Polynomial.natDegree_le_of_dvd (minpoly.dvd K ϑ haeval)
    (Polynomial.monic_X_pow_sub_C b hp.out.ne_zero).ne_zero
  rwa [natDegree_X_pow_sub_C] at h

private theorem ringExpChar_eq_of_charP {F : Type*} [Field F] [CharP F p] :
    ringExpChar F = p := by
  rw [ringExpChar, ringChar.eq F p, max_eq_left hp.out.one_le]

/-- **Kuhlmann, §13.5, Lemma 13.20 (case 1)**: for an arbitrary valued field `(K, v)` and
`ϑ ∈ L` with `ϑ ^ p = b ∈ K` and `v(b) ∉ p vK` (multiplicative: `¬ ∃ d : K, v(d ^ p) = v(b)`),
we have `(vK(ϑ) : vK) = p = [K(ϑ) : K]`, `[𝓀[K(ϑ)] : 𝓀[K]] = 1`, and `(K(ϑ)|K, v)` is
defectless. -/
theorem kummer_case1 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    {b : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L b)
    (h1 : ¬ ∃ d : K, valuation K (d ^ p) = valuation K b) :
    Module.finrank K K⟮ϑ⟯ = p ∧ IsDefectlessIn K K⟮ϑ⟯ ∧
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ L)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p ∧
        ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = 1 := by
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ L)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  obtain ⟨hfin, hdeg_le⟩ := finrank_adjoin_le_of_pow_eq (p := p) hϑ
  have hb0 : b ≠ 0 := fun h ↦ h1 ⟨0, by rw [zero_pow hp.out.ne_zero, h]⟩
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  have hϑ' : ϑ' ^ p = algebraMap K K⟮ϑ⟯ b := Subtype.ext hϑ
  have hϑ'0 : ϑ' ≠ 0 := fun h ↦ hb0 ((algebraMap K K⟮ϑ⟯).injective (by
    rw [← hϑ', h, zero_pow hp.out.ne_zero, map_zero]))
  let u : (ValueGroupWithZero K⟮ϑ⟯)ˣ :=
    Units.mk0 (valuation K⟮ϑ⟯ ϑ') ((Valuation.ne_zero_iff _).mpr hϑ'0)
  let q : ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯ := QuotientGroup.mk u
  have hq_ne : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
    obtain ⟨d, hd⟩ := valuation_surjective (K := K) v.1
    refine h1 ⟨d, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective ?_⟩
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow, map_pow,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
      show ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
      show u.1 = valuation K⟮ϑ⟯ ϑ' from rfl, ← map_pow, hϑ',
      ValuativeExtension.mapValueGroupWithZero_valuation]
  have hqp : q ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    refine ⟨Units.mk0 (valuation K b) ((Valuation.ne_zero_iff _).mpr hb0), Units.ext ?_⟩
    change ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ (valuation K b) = (valuation K⟮ϑ⟯ ϑ') ^ p
    rw [← map_pow, hϑ', ValuativeExtension.mapValueGroupWithZero_valuation]
  have hord : orderOf q = p :=
    (hp.out.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hqp)).resolve_left
      fun h1 ↦ hq_ne (orderOf_eq_one_iff.mp h1)
  have hdvd : p ∣ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := by
    have : Finite (ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := K⟮ϑ⟯)
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card, ← hord]
    exact orderOf_dvd_natCard q
  have he_ge : p ≤ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))) hdvd
  have hf_pos : 0 < ValuativeExtension.inertiaDeg K K⟮ϑ⟯ :=
    ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯)
  have hfi : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ ≤ Module.finrank K K⟮ϑ⟯ :=
    ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right _ he_ge).trans (hfi.trans hdeg_le) |>.trans
      (by rw [mul_one])) hp.out.pos) hf_pos
  have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p :=
    le_antisymm (by simpa [hf] using hfi.trans hdeg_le) he_ge
  have hdeg : Module.finrank K K⟮ϑ⟯ = p :=
    le_antisymm hdeg_le (by simpa [he, hf] using hfi)
  exact ⟨hdeg, isDefectlessIn_of_ramificationIdx_mul_inertiaDeg_eq (by rw [he, hf, mul_one, hdeg]),
    he, hf⟩

/-- **Kuhlmann, §13.5, Lemma 13.20 (purely wild, case 1)**: if `(K, v)` is henselian of residue
characteristic `p > 0` and `v(b) ∉ p vK`, then `K(ϑ) / K` is purely wild. -/
theorem isPurelyWild_of_kummer_case1 {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    [CharP 𝓀[K] p] {b : K} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p = algebraMap K (AlgebraicClosure K) b)
    (h1 : ¬ ∃ d : K, valuation K (d ^ p) = valuation K b) : IsPurelyWild K K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ (AlgebraicClosure K))
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  obtain ⟨-, -, he, hf⟩ := kummer_case1 (p := p) hϑ h1
  have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 1 := by
    rw [pow_one, ← Subgroup.index_eq_card]; exact he
  have hpi : IsPurelyInseparable 𝓀[K] 𝓀[K⟮ϑ⟯] := by
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] p]
    have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]) := by
      have hf' : Module.finrank 𝓀[K] 𝓀[K⟮ϑ⟯] = 1 := hf
      have : FiniteDimensional 𝓀[K] 𝓀[K⟮ϑ⟯] := Module.finite_of_finrank_pos (by omega)
      have hrange : LinearMap.range (Algebra.linearMap 𝓀[K] 𝓀[K⟮ϑ⟯]) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          rw [LinearMap.finrank_range_of_inj (algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]).injective,
            Module.finrank_self, hf'])
      intro x
      exact LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top)
    intro x
    obtain ⟨c, hc⟩ := hsurj x
    exact ⟨0, c, by simpa using hc⟩
  exact ⟨by rw [ringExpChar_eq_of_charP (p := p)]; exact IsPGroup.of_card hcard, hpi⟩

private theorem valuation_eq_one_of_pow_eq_one {G : Type*} [LinearOrderedCommGroupWithZero G]
    {x : G} (h : x ^ p = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hlt | heq | hgt
  · exact ((pow_lt_pow_left₀ hlt zero_le hp.out.ne_zero).trans_eq (one_pow p)).ne h |>.elim
  · exact heq
  · exact ((one_lt_pow₀ hgt hp.out.ne_zero).ne' h).elim

/-- **Kuhlmann, §13.5, Lemma 13.20 (case 2.1)**: for an arbitrary valued field `(K, v)` of
residue characteristic `p > 0`, if `ϑ ^ p = b ∈ K`, `v(d ^ p * b) = 1` (additive `0`), and
the residue of `d ^ p * b` is not a `p`-th power in `𝓀[K]`, then
`[𝓀[K(ϑ)] : 𝓀[K]] = p = [K(ϑ) : K]`, `(vK(ϑ) : vK) = 1`, `𝓀[K(ϑ)] / 𝓀[K]` is purely
inseparable, and `(K(ϑ)|K, v)` is defectless. -/
theorem kummer_case2_1 {K L : Type*} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [CharP 𝓀[K] p]
    {b d : K} {ϑ : L} (hϑ : ϑ ^ p = algebraMap K L b) (hv : valuation K (d ^ p * b) = 1)
    (h21 : ¬ ∃ y : 𝓀[K], y ^ p =
      IsLocalRing.residue 𝒪[K] ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩) :
    Module.finrank K K⟮ϑ⟯ = p ∧ IsDefectlessIn K K⟮ϑ⟯ ∧
      letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ L)
      haveI : ValuativeExtension K K⟮ϑ⟯ :=
        ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p ∧
        ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = 1 ∧
        IsPurelyInseparable 𝓀[K] 𝓀[K⟮ϑ⟯] := by
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ L)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  obtain ⟨hfin, hdeg_le⟩ := finrank_adjoin_le_of_pow_eq (p := p) hϑ
  let uL : K⟮ϑ⟯ := algebraMap K K⟮ϑ⟯ d * ⟨ϑ, mem_adjoin_simple_self K ϑ⟩
  have huL_pow : uL ^ p = algebraMap K K⟮ϑ⟯ (d ^ p * b) := by
    apply Subtype.ext
    change (algebraMap K L d * ϑ) ^ p = algebraMap K L (d ^ p * b)
    rw [mul_pow, hϑ, map_mul, map_pow]
  have hvuL : valuation K⟮ϑ⟯ uL = 1 := valuation_eq_one_of_pow_eq_one (p := p) (by
    rw [← map_pow, huL_pow, ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K)
      (B := K⟮ϑ⟯), hv, map_one])
  let uO : 𝒪[K⟮ϑ⟯] := ⟨uL, mem_integer_iff_valuation_le_one.mpr hvuL.le⟩
  let dbO : 𝒪[K] := ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩
  let r : 𝓀[K⟮ϑ⟯] := IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO
  have hr : r ^ p = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] dbO) := by
    change IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO ^ p =
      IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯]) (IsLocalRing.residue 𝒪[K] dbO)
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow]
    exact congrArg (IsLocalRing.residue 𝒪[K⟮ϑ⟯]) (Subtype.ext huL_pow)
  have hrf : Module.finrank 𝓀[K] 𝓀[K]⟮r⟯ = p :=
    (finrank_adjoin_eq_prime_of_kummer (p := p) hr h21).1
  have : FiniteDimensional 𝓀[K] 𝓀[K⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
  have hf_ge : p ≤ ValuativeExtension.inertiaDeg K K⟮ϑ⟯ := by
    rw [← hrf]; exact Submodule.finrank_le 𝓀[K]⟮r⟯.toSubalgebra.toSubmodule
  have he_pos : 0 < ValuativeExtension.ramificationIdx K K⟮ϑ⟯ :=
    Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))
  have hfi : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ ≤ Module.finrank K K⟮ϑ⟯ :=
    ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ hf_ge).trans (hfi.trans hdeg_le) |>.trans
      (by rw [one_mul])) hp.out.pos) he_pos
  have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p :=
    le_antisymm (by simpa [he] using hfi.trans hdeg_le) hf_ge
  have hdeg : Module.finrank K K⟮ϑ⟯ = p :=
    le_antisymm hdeg_le (by simpa [he, hf] using hfi)
  have hpi : IsPurelyInseparable 𝓀[K] 𝓀[K⟮ϑ⟯] := by
    have : CharP 𝓀[K⟮ϑ⟯] p := charP_of_injective_algebraMap (algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]).injective p
    let M : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯] :=
      { carrier := { x : 𝓀[K⟮ϑ⟯] | x ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯]) }
        mul_mem' := fun hx hy ↦ by
          change (_ * _) ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯])
          rw [mul_pow]; exact mul_mem hx hy
        add_mem' := fun hx hy ↦ by
          change (_ + _) ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯])
          rw [add_pow_char]; exact add_mem hx hy
        inv_mem' := fun _ hx ↦ by
          change _⁻¹ ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯])
          rw [inv_pow]; exact inv_mem hx
        algebraMap_mem' := fun c ↦ by
          change algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] c ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯])
          rw [← map_pow]; exact ⟨c ^ p, rfl⟩ }
    have hle : 𝓀[K]⟮r⟯ ≤ M := adjoin_simple_le_iff.mpr (by
      change r ^ p ∈ (⊥ : IntermediateField 𝓀[K] 𝓀[K⟮ϑ⟯]); rw [hr]; exact ⟨_, rfl⟩)
    have htop : 𝓀[K]⟮r⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
      rw [hrf, ← hf]
      exact (LinearEquiv.finrank_eq
        (IntermediateField.topEquiv (F := 𝓀[K]) (E := 𝓀[K⟮ϑ⟯])).toLinearEquiv).symm)
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] p]
    intro x
    obtain ⟨c, hc⟩ := hle (htop ▸ trivial : x ∈ 𝓀[K]⟮r⟯)
    exact ⟨1, c, by simpa [pow_one] using hc⟩
  exact ⟨hdeg, isDefectlessIn_of_ramificationIdx_mul_inertiaDeg_eq (by rw [he, one_mul, hf, hdeg]),
    hf, he, hpi⟩

/-- **Kuhlmann, §13.5, Lemma 13.20 (purely wild, case 2.1)**: if `(K, v)` is henselian of
residue characteristic `p > 0`, `v(d ^ p * b) = 1` (additive `0`), and the residue of `d ^ p * b`
is not a `p`-th power in `𝓀[K]`, then `K(ϑ) / K` is purely wild. -/
theorem isPurelyWild_of_kummer_case2_1 {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    [CharP 𝓀[K] p] {b d : K} {ϑ : AlgebraicClosure K}
    (hϑ : ϑ ^ p = algebraMap K (AlgebraicClosure K) b) (hv : valuation K (d ^ p * b) = 1)
    (h21 : ¬ ∃ y : 𝓀[K], y ^ p =
      IsLocalRing.residue 𝒪[K] ⟨d ^ p * b, mem_integer_iff_valuation_le_one.mpr hv.le⟩) :
    IsPurelyWild K K⟮ϑ⟯ := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ (AlgebraicClosure K))
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  obtain ⟨-, -, -, he, hpi⟩ := kummer_case2_1 (p := p) hϑ hv h21
  have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 0 := by
    rw [pow_zero, ← Subgroup.index_eq_card]; exact he
  exact ⟨by rw [ringExpChar_eq_of_charP (p := p)]; exact IsPGroup.of_card hcard, hpi⟩

end Lemma13_20

end ValuativeRel
