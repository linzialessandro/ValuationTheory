/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.KummerMixedCase1
public import ValuationTheory.Tame.KummerMixedValuation

/-!
# Mixed characteristic Kummer extensions, case 2 (Kuhlmann, §13.5, Lemma 13.22)

We prove case 2 of Kuhlmann §13.5, Lemma 13.22: when `kummerMixedValueSet p a` has a least element
strictly above the bound, `(K(ϑ) | K, v)` is defectless and purely wild, characterized by
cases 2.1 (`e = p`, `f = 1`) and 2.2 (`e = 1`, `f = p`).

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

private theorem isPurelyInseparable_of_finrank_eq_one' {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] (hf : Module.finrank F E = 1) : IsPurelyInseparable F E := by
  rw [isPurelyInseparable_iff_pow_mem F p]
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have hrange : LinearMap.range (Algebra.linearMap F E) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, Module.finrank_self, hf])
  intro x; obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hrange ▸ Submodule.mem_top : x ∈ _)
  exact ⟨0, y, by simpa using hy⟩

private theorem isPurelyInseparable_of_adjoin_pow' {F E : Type*} [Field F] [Field E]
    [Algebra F E] [CharP F p] {r : E} {α : F} (hr : r ^ p = algebraMap F E α)
    (hrf : Module.finrank F F⟮r⟯ = p) (hf : Module.finrank F E = p) :
    IsPurelyInseparable F E := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hf ▸ hp.out.pos)
  let M : IntermediateField F E :=
    { carrier := { x : E | x ^ p ∈ (⊥ : IntermediateField F E) }
      mul_mem' := fun hx hy ↦ by
        change (_ * _) ^ p ∈ (⊥ : IntermediateField F E); rw [mul_pow]; exact mul_mem hx hy
      add_mem' := fun hx hy ↦ by
        change (_ + _) ^ p ∈ (⊥ : IntermediateField F E); rw [add_pow_char]; exact add_mem hx hy
      inv_mem' := fun _ hx ↦ by
        change _⁻¹ ^ p ∈ (⊥ : IntermediateField F E); rw [inv_pow]; exact inv_mem hx
      algebraMap_mem' := fun y ↦ by
        change algebraMap F E y ^ p ∈ (⊥ : IntermediateField F E)
        rw [← map_pow]; exact ⟨y ^ p, rfl⟩ }
  have hle : F⟮r⟯ ≤ M := adjoin_simple_le_iff.mpr (by
    change r ^ p ∈ (⊥ : IntermediateField F E); rw [hr]; exact ⟨_, rfl⟩)
  have htop : F⟮r⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by
    rw [hrf, ← hf]
    exact (LinearEquiv.finrank_eq
      (IntermediateField.topEquiv (F := F) (E := E)).toLinearEquiv).symm)
  rw [isPurelyInseparable_iff_pow_mem F p]
  intro x; obtain ⟨y, hy⟩ := hle (htop ▸ trivial : x ∈ F⟮r⟯)
  exact ⟨1, y, by simpa [pow_one] using hy⟩

section Case2And3

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] [CharZero K] [CharP 𝓀[K] p]

local notation "K̃" => AlgebraicClosure K

/-- **Kuhlmann, §13.5, Lemma 13.22 (case 2.1)**: if `v(p) ^ p < v(a - c ^ p - p * c) ^ (p - 1)`
and `v(a - c ^ p - p * c) ∉ p vK`, then `v(a - c ^ p - p * c)` is the multiplicative least
element of `kummerMixedValueSet p a`, `(K(ϑ)|K, v)` is defectless and purely wild, and
`e = p = [K(ϑ) : K]`, `f = 1`.
Stated with `a - c ^ p - p * c`, matching the definition `℘̃(X) = X^p + pX` and the proof. -/
theorem kummerMixed_case2_1 {a c : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K))
    (hlt : valuation K (p : K) ^ p < valuation K (a - c ^ p - (p : K) * c) ^ (p - 1))
    (h21 : ¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - c ^ p - (p : K) * c)) :
    IsLeast (kummerMixedValueSet p a) (valuation K (a - c ^ p - (p : K) * c)) ∧
      IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ ∧
      (letI := absoluteValuativeRel K
       haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
       letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
       haveI : ValuativeExtension K K⟮ϑ⟯ :=
         ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
       ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p ∧
         ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = 1 ∧
         Module.finrank K K⟮ϑ⟯ = p) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_kummer (p := p) hϑ hnp).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let b : K := a - c ^ p - (p : K) * c
  have hb0 : b ≠ 0 := ne_zero_of_prime_pow_lt hlt
  have hpos : 0 < valuation K b := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb0)
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c
  have hϑK : (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) ^ p = algebraMap K K⟮ϑ⟯ (1 + a) :=
    Subtype.ext hϑ
  have hvϑp : valuation K⟮ϑ⟯ ϑ' ^ p =
      ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ (valuation K b) :=
    valuation_mixed_sub_one_sub_pow_eq (p := p) hϑK ha hlt
  have hϑ'0 : valuation K⟮ϑ⟯ ϑ' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.out.ne_zero] at hvϑp
    exact hpos.ne' ((ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective (hvϑp.symm.trans (map_zero _).symm))
  let u : (ValueGroupWithZero K⟮ϑ⟯)ˣ := Units.mk0 (valuation K⟮ϑ⟯ ϑ') hϑ'0
  let q : ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯ := QuotientGroup.mk u
  have hq_ne : q ≠ 1 := fun hq1 ↦ by
    obtain ⟨v, hv⟩ := (QuotientGroup.eq_one_iff u).mp hq1
    obtain ⟨d, hd⟩ := valuation_surjective (K := K) v.1
    refine h21 ⟨d, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective ?_⟩
    rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow, map_pow,
      ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
      show ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ v.1 = u.1 from congrArg Units.val hv,
      show u.1 = valuation K⟮ϑ⟯ ϑ' from rfl, hvϑp]
  have hqp : q ^ p = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨Units.mk0 (valuation K b) hpos.ne', Units.ext hvϑp.symm⟩
  have hord : orderOf q = p := (hp.out.eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one hqp)).resolve_left fun hq1 ↦ hq_ne (orderOf_eq_one_iff.mp hq1)
  have hdvd : p ∣ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := by
    have : Finite (ValuativeExtension.valueGroupQuotient K K⟮ϑ⟯) :=
      ValuativeExtension.finite_valueGroup_quotient (K := K) (L := K⟮ϑ⟯)
    rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card, ← hord]
    exact orderOf_dvd_natCard q
  have hfi : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ ≤ p :=
    hdeg ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  have he_ge : p ≤ ValuativeExtension.ramificationIdx K K⟮ϑ⟯ := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯))) hdvd
  have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ he_ge).trans hfi |>.trans (by rw [mul_one])) hp.out.pos)
    (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
  have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = p :=
    le_antisymm (by simpa [hf] using hfi) he_ge
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hringExp : ringExpChar 𝓀[K] = p := by
    rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left hp.out.one_le]
  have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 1 := by
    rw [pow_one, ← Subgroup.index_eq_card]; exact he
  have hleast : IsLeast (kummerMixedValueSet p a) (valuation K b) := by
    refine ⟨⟨c, rfl⟩, ?_⟩
    rintro _ ⟨c₁, rfl⟩
    by_contra hlt₁; push Not at hlt₁
    have hbd := kummerMixed_le_bound hϑ hnp ha c₁
    rcases eq_or_lt_of_le hbd with heq₁ | hgt₁
    · have h1 : ∃ γ, IsLeast (kummerMixedValueSet p a) γ ∧ γ ^ (p - 1) = valuation K (p : K) ^ p :=
        ⟨valuation K (a - c₁ ^ p - (p : K) * c₁), ⟨⟨c₁, rfl⟩, by
          rintro _ ⟨c₂, rfl⟩
          by_contra hlt₂; push Not at hlt₂
          have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
          exact not_lt_of_ge (kummerMixed_le_bound hϑ hnp ha c₂)
            (heq₁ ▸ pow_lt_pow_left₀ hlt₂ zero_le hp1)⟩, heq₁.symm⟩
      have he1 := (kummerMixed_case1 hϑ hnp ha h1).2.2.1.1
      exact hp.out.ne_one (he.symm.trans he1)
    · have hv1 : valuation K⟮ϑ⟯ (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) ^ p =
          ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯
            (valuation K (a - c₁ ^ p - (p : K) * c₁)) :=
        valuation_mixed_sub_one_sub_pow_eq (p := p) hϑK ha hgt₁
      have hlt' : valuation K⟮ϑ⟯ (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) <
          valuation K⟮ϑ⟯ ϑ' := by
        by_contra hge; push Not at hge
        have hpow := pow_le_pow_left₀ zero_le hge p
        rw [hv1, hvϑp] at hpow
        exact not_lt_of_ge hpow (ValuativeExtension.mapValueGroupWithZero_strictMono hlt₁)
      have hsub_eq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (c₁ - c)) = valuation K⟮ϑ⟯ ϑ' := by
        rw [map_sub, show algebraMap K K⟮ϑ⟯ c₁ - algebraMap K K⟮ϑ⟯ c =
          ϑ' - (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) by
            simp only [ϑ']; ring]
        exact Valuation.map_sub_eq_of_lt_left (valuation K⟮ϑ⟯) hlt'
      refine h21 ⟨c₁ - c, (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
        (B := K⟮ϑ⟯)).injective ?_⟩
      rw [ValuativeExtension.mapValueGroupWithZero_valuation, map_pow, map_pow, hsub_eq, hvϑp]
  exact ⟨hleast, (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K
      K⟮ϑ⟯).mpr (by rw [he, hf, mul_one, hdeg]),
    ⟨by rw [hringExp]; exact IsPGroup.of_card hcard,
      isPurelyInseparable_of_finrank_eq_one' (p := p) hf⟩, he, hf, hdeg⟩

/-- **Kuhlmann, §13.5, Lemma 13.22 (case 2.2)**: if `v(p) ^ p < v(a - c ^ p - p * c) ^ (p - 1)`,
`v(d ^ p) = v(a - c ^ p - p * c)`, and the residue of `(a - c ^ p - p * c) / d ^ p` is not a
`p`-th power in `𝓀[K]`, then `v(a - c ^ p - p * c)` is the multiplicative least element of
`kummerMixedValueSet p a`, `(K(ϑ)|K, v)` is defectless and purely wild, and
`f = p = [K(ϑ) : K]`, `e = 1`.
Stated with `a - c ^ p - p * c` and the standing assumption `v(p) ^ p < v(b) ^ (p - 1)` from the
proof (needed e.g. for `p = 2`, `K = ℚ_2(t)`, `a = 4t`). -/
theorem kummerMixed_case2_2 {a c d : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ e : K, e ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K))
    (hlt : valuation K (p : K) ^ p < valuation K (a - c ^ p - (p : K) * c) ^ (p - 1))
    (hd : valuation K (d ^ p) = valuation K (a - c ^ p - (p : K) * c))
    (h22 : ¬ ∃ y : 𝓀[K], y ^ p =
      IsLocalRing.residue 𝒪[K] ⟨(a - c ^ p - (p : K) * c) / d ^ p,
        div_pow_mem_int_of_ne_zero (ne_zero_of_prime_pow_lt hlt) hd⟩) :
    IsLeast (kummerMixedValueSet p a) (valuation K (a - c ^ p - (p : K) * c)) ∧
      IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ ∧
      (letI := absoluteValuativeRel K
       haveI : ValuativeExtension K K̃ := absoluteValuativeExtension K
       letI := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
       haveI : ValuativeExtension K K⟮ϑ⟯ :=
         ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
       ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = 1 ∧
         ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p ∧
         Module.finrank K K⟮ϑ⟯ = p) := by
  let := absoluteValuativeRel K; have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap K⟮ϑ⟯ K̃)
  have hKL : ValuativeExtension K K⟮ϑ⟯ :=
    ValuativeExtension.valuativeExtension_of_intermediateField K⟮ϑ⟯
  have hdeg : Module.finrank K K⟮ϑ⟯ = p := (finrank_adjoin_eq_prime_of_kummer (p := p) hϑ hnp).1
  have : FiniteDimensional K K⟮ϑ⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic ϑ).isIntegral
  let b : K := a - c ^ p - (p : K) * c
  have hb0 : b ≠ 0 := ne_zero_of_prime_pow_lt hlt
  have hpos : 0 < valuation K b := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb0)
  let ϑ' : K⟮ϑ⟯ := ⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c
  have hϑK : (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ : K⟮ϑ⟯) ^ p = algebraMap K K⟮ϑ⟯ (1 + a) :=
    Subtype.ext hϑ
  have hvϑp : valuation K⟮ϑ⟯ ϑ' ^ p =
      ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯ (valuation K b) :=
    valuation_mixed_sub_one_sub_pow_eq (p := p) hϑK ha hlt
  have hϑ'0 : valuation K⟮ϑ⟯ ϑ' ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.out.ne_zero] at hvϑp
    exact hpos.ne' ((ValuativeExtension.mapValueGroupWithZero_strictMono (A := K)
      (B := K⟮ϑ⟯)).injective (hvϑp.symm.trans (map_zero _).symm))
  have hvd : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ d) = valuation K⟮ϑ⟯ ϑ' :=
    valuation_eq_of_pow_eq (p := p) (by
      rw [← map_pow, ← map_pow,
        ← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd, hvϑp])
  let uL : K⟮ϑ⟯ := ϑ' / algebraMap K K⟮ϑ⟯ d
  have hvuL : valuation K⟮ϑ⟯ uL = 1 := by rw [map_div₀, hvd, div_self hϑ'0]
  let uO : 𝒪[K⟮ϑ⟯] := ⟨uL, mem_integer_iff_valuation_le_one.mpr hvuL.le⟩
  let bdO : 𝒪[K] := ⟨b / d ^ p, div_pow_mem_int_of_ne_zero hb0 hd⟩
  have hdiff_lt : valuation K⟮ϑ⟯ (uL ^ p - algebraMap K K⟮ϑ⟯ (b / d ^ p)) < 1 := by
    have heq : uL ^ p - algebraMap K K⟮ϑ⟯ (b / d ^ p) =
        (ϑ' ^ p - algebraMap K K⟮ϑ⟯ b) / algebraMap K K⟮ϑ⟯ (d ^ p) := by
      rw [show uL = ϑ' / algebraMap K K⟮ϑ⟯ d from rfl, div_pow, map_div₀, map_pow, ← sub_div]
    have hdp_eq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (d ^ p)) =
        valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ b) := by
      rw [← ValuativeExtension.mapValueGroupWithZero_valuation (A := K) (B := K⟮ϑ⟯), hd,
        ValuativeExtension.mapValueGroupWithZero_valuation]
    have hposL : 0 < valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ b) :=
      zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero (algebraMap K K⟮ϑ⟯)).mpr
        hb0))
    rw [heq, map_div₀, hdp_eq, div_eq_mul_inv]
    exact (mul_lt_mul_of_pos_right
      (valuation_mixed_sub_one_sub_pow_sub_lt (p := p) hϑK ha hlt)
      (inv_pos.mpr hposL)).trans_eq (mul_inv_cancel₀ hposL.ne')
  let r : 𝓀[K⟮ϑ⟯] := IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO
  have hr : r ^ p = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] bdO) := by
    rw [← sub_eq_zero]
    change IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO ^ p -
      IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯]) (IsLocalRing.residue 𝒪[K] bdO) = 0
    rw [IsLocalRing.ResidueField.map_residue, ← map_pow, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
    exact hdiff_lt
  obtain ⟨hrf, hmin_r, -⟩ := finrank_adjoin_eq_prime_of_kummer (p := p) hr h22
  have : FiniteDimensional 𝓀[K] 𝓀[K⟮ϑ⟯] :=
    Module.finite_of_finrank_pos (ValuativeExtension.inertiaDeg_pos (K := K) (L := K⟮ϑ⟯))
  have hf_ge : p ≤ ValuativeExtension.inertiaDeg K K⟮ϑ⟯ := by
    rw [← hrf]; exact Submodule.finrank_le 𝓀[K]⟮r⟯.toSubalgebra.toSubmodule
  have hfi : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ *
      ValuativeExtension.inertiaDeg K K⟮ϑ⟯ ≤ p :=
    hdeg ▸ ValuativeExtension.ramificationIdx_mul_inertiaDeg_le_finrank (K := K) (L := K⟮ϑ⟯)
  have he : ValuativeExtension.ramificationIdx K K⟮ϑ⟯ = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left _ hf_ge).trans hfi |>.trans (by rw [one_mul])) hp.out.pos)
    (Nat.pos_of_ne_zero (ValuativeExtension.ramificationIdx_ne_zero (K := K) (L := K⟮ϑ⟯)))
  have hf : ValuativeExtension.inertiaDeg K K⟮ϑ⟯ = p :=
    le_antisymm (by simpa [he] using hfi) hf_ge
  have hsub : Subsingleton (extensions K K⟮ϑ⟯) := IsHenselian.subsingleton_extensions
  have hringExp : ringExpChar 𝓀[K] = p := by
    rw [ringExpChar, ringChar.eq 𝓀[K] p, max_eq_left hp.out.one_le]
  have hcard : Nat.card ((ValueGroupWithZero K⟮ϑ⟯)ˣ ⧸
      ValuativeExtension.valueGroupSubgroup K K⟮ϑ⟯) = p ^ 0 := by
    rw [pow_zero, ← Subgroup.index_eq_card]; exact he
  have hleast : IsLeast (kummerMixedValueSet p a) (valuation K b) := by
    refine ⟨⟨c, rfl⟩, ?_⟩
    rintro _ ⟨c₁, rfl⟩
    by_contra hlt₁; push Not at hlt₁
    have hbd := kummerMixed_le_bound hϑ hnp ha c₁
    rcases eq_or_lt_of_le hbd with heq₁ | hgt₁
    · have h1 : ∃ γ, IsLeast (kummerMixedValueSet p a) γ ∧ γ ^ (p - 1) = valuation K (p : K) ^ p :=
        ⟨valuation K (a - c₁ ^ p - (p : K) * c₁), ⟨⟨c₁, rfl⟩, by
          rintro _ ⟨c₂, rfl⟩
          by_contra hlt₂; push Not at hlt₂
          have hp1 : p - 1 ≠ 0 := by have := hp.out.two_le; omega
          exact not_lt_of_ge (kummerMixed_le_bound hϑ hnp ha c₂)
            (heq₁ ▸ pow_lt_pow_left₀ hlt₂ zero_le hp1)⟩, heq₁.symm⟩
      have hsep : Algebra.IsSeparable 𝓀[K] 𝓀[K⟮ϑ⟯] :=
        ((kummerMixed_case1 hϑ hnp ha h1).1 K⟮ϑ⟯ le_rfl ‹_›).2.1
      have hsep_r : (minpoly 𝓀[K] r).Separable := hsep.isSeparable 𝓀[K] r
      rw [hmin_r] at hsep_r
      have hderiv0 : (X ^ p - Polynomial.C (IsLocalRing.residue 𝒪[K] bdO)).derivative = 0 := by
        simp [derivative_X_pow, CharP.cast_eq_zero]
      have hunit : IsUnit (1 : 𝓀[K][X]) := isUnit_one
      have hcop := hsep_r
      rw [Polynomial.Separable, hderiv0, isCoprime_zero_right] at hcop
      have hdeg0 : (X ^ p - Polynomial.C (IsLocalRing.residue 𝒪[K] bdO)).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hcop
      rw [natDegree_X_pow_sub_C] at hdeg0
      exact hp.out.ne_zero hdeg0
    · have hv1 : valuation K⟮ϑ⟯ (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) ^ p =
          ValuativeExtension.mapValueGroupWithZero K K⟮ϑ⟯
            (valuation K (a - c₁ ^ p - (p : K) * c₁)) :=
        valuation_mixed_sub_one_sub_pow_eq (p := p) hϑK ha hgt₁
      have hlt' : valuation K⟮ϑ⟯ (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) <
          valuation K⟮ϑ⟯ ϑ' := by
        by_contra hge; push Not at hge
        have hpow := pow_le_pow_left₀ zero_le hge p
        rw [hv1, hvϑp] at hpow
        exact not_lt_of_ge hpow (ValuativeExtension.mapValueGroupWithZero_strictMono hlt₁)
      have hsub_eq : valuation K⟮ϑ⟯ (algebraMap K K⟮ϑ⟯ (c₁ - c)) = valuation K⟮ϑ⟯ ϑ' := by
        rw [map_sub, show algebraMap K K⟮ϑ⟯ c₁ - algebraMap K K⟮ϑ⟯ c =
          ϑ' - (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) by
            simp only [ϑ']; ring]
        exact Valuation.map_sub_eq_of_lt_left (valuation K⟮ϑ⟯) hlt'
      have hxd_le : valuation K ((c₁ - c) / d) ≤ 1 := by
        have hv_eq : valuation K (c₁ - c) = valuation K d :=
          (ValuativeExtension.mapValueGroupWithZero_strictMono (A := K) (B := K⟮ϑ⟯)).injective (by
            rw [ValuativeExtension.mapValueGroupWithZero_valuation,
              ValuativeExtension.mapValueGroupWithZero_valuation, hsub_eq, hvd])
        rw [map_div₀, hv_eq]
        exact div_le_one_of_le₀ le_rfl zero_le
      let xO : 𝒪[K] := ⟨(c₁ - c) / d, mem_integer_iff_valuation_le_one.mpr hxd_le⟩
      have hru : r = algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯] (IsLocalRing.residue 𝒪[K] xO) := by
        rw [← sub_eq_zero]
        change IsLocalRing.residue 𝒪[K⟮ϑ⟯] uO -
          IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[K⟮ϑ⟯])
            (IsLocalRing.residue 𝒪[K] xO) = 0
        rw [IsLocalRing.ResidueField.map_residue, ← map_sub,
          IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one]
        change valuation K⟮ϑ⟯ (uL - algebraMap K K⟮ϑ⟯ ((c₁ - c) / d)) < 1
        rw [show uL - algebraMap K K⟮ϑ⟯ ((c₁ - c) / d) =
            (⟨ϑ, mem_adjoin_simple_self K ϑ⟩ - 1 - algebraMap K K⟮ϑ⟯ c₁) /
              algebraMap K K⟮ϑ⟯ d by
          simp only [uL, ϑ', map_div₀, map_sub]; ring]
        rw [map_div₀, hvd, div_lt_one₀ (zero_lt_iff.mpr hϑ'0)]
        exact hlt'
      exact h22 ⟨IsLocalRing.residue 𝒪[K] xO, (algebraMap 𝓀[K] 𝓀[K⟮ϑ⟯]).injective
        (by rw [map_pow, ← hru, hr])⟩
  exact ⟨hleast, (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K
      K⟮ϑ⟯).mpr (by rw [he, one_mul, hf, hdeg]),
    ⟨by rw [hringExp]; exact IsPGroup.of_card hcard,
      isPurelyInseparable_of_adjoin_pow' (p := p) hr hrf hf⟩, he, hf, hdeg⟩

/-- **Kuhlmann, §13.5, Lemma 13.22 (case 2 characterization)**: `v(a - ℘̃(K))` has a multiplicative
least element strictly above the bound `v(p) ^ p < γ ^ (p - 1)` if and only if there exists `c : K`
satisfying the strict bound together with either case 2.1 or case 2.2. -/
theorem kummerMixed_case2_iff {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K)) :
    (∃ γ, IsLeast (kummerMixedValueSet p a) γ ∧ valuation K (p : K) ^ p < γ ^ (p - 1)) ↔
      ∃ c : K, ∃ hlt : valuation K (p : K) ^ p <
          valuation K (a - c ^ p - (p : K) * c) ^ (p - 1),
        (¬ ∃ d : K, valuation K (d ^ p) = valuation K (a - c ^ p - (p : K) * c)) ∨
        (∃ (d : K) (hd : valuation K (d ^ p) = valuation K (a - c ^ p - (p : K) * c)),
          ¬ ∃ y : 𝓀[K], y ^ p =
            IsLocalRing.residue 𝒪[K] ⟨(a - c ^ p - (p : K) * c) / d ^ p,
              div_pow_mem_int_of_ne_zero (ne_zero_of_prime_pow_lt hlt) hd⟩) := by
  constructor
  · rintro ⟨_, hleast, hlt⟩; obtain ⟨c, rfl⟩ := hleast.1
    refine ⟨c, hlt, ?_⟩; by_contra hnot; push Not at hnot
    obtain ⟨⟨d, hd⟩, h22⟩ := hnot; obtain ⟨y, hy⟩ := h22 d hd
    obtain ⟨d₁, rfl⟩ := IsLocalRing.residue_surjective y
    set b : K := a - c ^ p - (p : K) * c
    have hb0 : b ≠ 0 := ne_zero_of_prime_pow_lt hlt
    have hbpos : 0 < valuation K b := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb0)
    have hvp1 : valuation K (p : K) < 1 := valuation_natCast_prime_lt_one
    have hdiff : valuation K (b / d ^ p - d₁.1 ^ p) < 1 := by
      have h0 : IsLocalRing.residue 𝒪[K]
          (⟨b / d ^ p, div_pow_mem_int_of_ne_zero hb0 hd⟩ - d₁ ^ p) = 0 := by
        rw [map_sub, map_pow, ← hy, sub_self]
      rwa [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff_valuation_lt_one] at h0
    have hvd1 : valuation K d₁.1 = 1 := valuation_eq_of_pow_eq (p := p) (by
      rw [one_pow, ← map_pow]
      have hbd : valuation K (b / d ^ p) = 1 := by rw [map_div₀, hd, div_self hbpos.ne']
      rcases lt_or_ge (valuation K (d₁.1 ^ p)) 1 with hlt1 | hge1
      · have hle := Valuation.map_add_le_max' (valuation K) (b / d ^ p - d₁.1 ^ p) (d₁.1 ^ p)
        rw [sub_add_cancel] at hle
        exact (not_lt_of_ge (hbd ▸ hle) (max_lt hdiff hlt1)).elim
      · exact le_antisymm
          (by rw [map_pow]; exact pow_le_one₀ zero_le (mem_integer_iff_valuation_le_one.mp d₁.2))
          hge1)
    have hd0 : d ≠ 0 := fun h0 ↦ hbpos.ne'
      (by rw [← hd, h0, zero_pow hp.out.ne_zero, map_zero])
    let x : K := d * d₁.1
    have hvxp : valuation K (x ^ p) = valuation K b := by
      rw [mul_pow, map_mul, map_pow, map_pow, hvd1, one_pow, mul_one, ← map_pow, hd]
    have h1_lt : valuation K (b - x ^ p) < valuation K b := by
      rw [show b - x ^ p = d ^ p * (b / d ^ p - d₁.1 ^ p) by
        simp only [x, mul_pow]; rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero p hd0)], map_mul, hd]
      exact (mul_lt_mul_of_pos_left hdiff hbpos).trans_eq (mul_one _)
    have h2_lt : valuation K ((p : K) * x) < valuation K b := by
      have hxp : valuation K x ^ p = valuation K b := by rwa [← map_pow]
      have hpx_lt : valuation K (p : K) < valuation K x ^ (p - 1) := by
        by_contra hge; push Not at hge
        have hpow := pow_le_pow_left₀ zero_le hge p
        rw [← pow_mul, mul_comm (p - 1) p, pow_mul, hxp] at hpow
        exact not_lt_of_ge hpow hlt
      rw [map_mul, ← hxp, show valuation K x ^ p = valuation K x ^ (p - 1) * valuation K x by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]]
      have hxpos : 0 < valuation K x := by
        by_contra h0
        have h' : valuation K x = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [h', zero_pow hp.out.ne_zero] at hxp
        exact hbpos.ne' hxp.symm
      exact mul_lt_mul_of_pos_right hpx_lt hxpos
    have h3_lt : valuation K ((c + x) ^ p - c ^ p - x ^ p) < valuation K b := by
      rcases lt_or_ge (valuation K (c ^ p)) (valuation K (p : K)) with hc_lt | hc_ge
      · rcases lt_or_ge (valuation K (x ^ p)) (valuation K (p : K)) with hx_lt | hx_ge
        · have hpow := valuation_add_pow_sub_pow_sub_pow_mixed_lt (p := p) (x := c) (y := x)
            (by rwa [← map_pow]) (by rwa [← map_pow])
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left₀ zero_le hge (p - 1)) (hpow.trans hlt)
        · have hcx : valuation K c < valuation K x := by
            by_contra hge; push Not at hge
            exact not_lt_of_ge (hx_ge.trans (by
              rw [map_pow, map_pow]; exact pow_le_pow_left₀ zero_le hge p)) hc_lt
          rw [add_pow_sub_pow_sub_pow (p := p)]
          refine Valuation.map_sum_lt (valuation K) hbpos.ne' fun i hi ↦ ?_
          rw [Finset.mem_Ioo] at hi; rw [map_mul, map_mul, map_pow, map_pow]
          have hch := valuation_choose_mul_le (p := p) (F := K) hi.1 hi.2
          have hci : valuation K c ^ i ≤ valuation K x ^ i :=
            pow_le_pow_left₀ zero_le hcx.le i
          calc valuation K (p.choose i : K) * valuation K c ^ i * valuation K x ^ (p - i)
              ≤ valuation K (p : K) * valuation K x ^ i * valuation K x ^ (p - i) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hch hci zero_le zero_le) zero_le
            _ = valuation K (p : K) * valuation K b := by
                rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.2.le, ← map_pow, hvxp]
            _ < 1 * valuation K b := mul_lt_mul_of_pos_right hvp1 hbpos
            _ = valuation K b := one_mul _
      · have hpc : valuation K ((p : K) * c) < valuation K (c ^ p) :=
          valuation_mul_lt_pow_of_prime_le hc_ge
        have hb_eq : valuation K b = valuation K (c ^ p) := by
          rw [show b = -(c ^ p) + (a - (p : K) * c) by simp only [b]; ring]
          rw [Valuation.map_add_eq_of_lt_left (valuation K) (by
            rw [Valuation.map_neg]
            exact Valuation.map_sub_lt (valuation K) (ha.trans_le hc_ge) hpc), Valuation.map_neg]
        have hvcx : valuation K x = valuation K c := valuation_eq_of_pow_eq (p := p) (by
          rw [← map_pow, ← map_pow, hvxp, hb_eq])
        rw [add_pow_sub_pow_sub_pow (p := p)]
        refine Valuation.map_sum_lt (valuation K) hbpos.ne' fun i hi ↦ ?_
        rw [Finset.mem_Ioo] at hi; rw [map_mul, map_mul, map_pow, map_pow, hvcx]
        have hch := valuation_choose_mul_le (p := p) (F := K) hi.1 hi.2
        calc valuation K (p.choose i : K) * valuation K c ^ i * valuation K c ^ (p - i)
            ≤ valuation K (p : K) * valuation K c ^ i * valuation K c ^ (p - i) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch zero_le) zero_le
          _ = valuation K (p : K) * valuation K b := by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hi.2.le, ← map_pow, ← hb_eq]
          _ < 1 * valuation K b := mul_lt_mul_of_pos_right hvp1 hbpos
          _ = valuation K b := one_mul _
    let c₁ : K := c + x
    have hc1_lt : valuation K (a - c₁ ^ p - (p : K) * c₁) < valuation K b := by
      rw [show a - c₁ ^ p - (p : K) * c₁ =
        (b - x ^ p) - ((c + x) ^ p - c ^ p - x ^ p) - (p : K) * x by simp only [c₁, b]; ring]
      exact Valuation.map_sub_lt (valuation K)
        (Valuation.map_sub_lt (valuation K) h1_lt h3_lt) h2_lt
    exact not_lt_of_ge (hleast.2 ⟨c₁, rfl⟩) hc1_lt
  · rintro ⟨c, hlt, h21 | ⟨d, hd, h22⟩⟩
    · exact ⟨_, (kummerMixed_case2_1 hϑ hnp ha hlt h21).1, hlt⟩
    · exact ⟨_, (kummerMixed_case2_2 hϑ hnp ha hlt hd h22).1, hlt⟩

/-- **Kuhlmann, §13.5, Lemma 13.22 (case 2)**: if `v(a - ℘̃(K))` has a multiplicative least
element `γ` with `v(p) ^ p < γ ^ (p - 1)` (additive maximal `< (p / (p - 1)) v(p)`), then
`(K(ϑ)|K, v)` is defectless and purely wild. -/
theorem kummerMixed_case2 {a : K} {ϑ : K̃}
    (hϑ : ϑ ^ p = algebraMap K K̃ (1 + a)) (hnp : ¬ ∃ d : K, d ^ p = 1 + a)
    (ha : valuation K a < valuation K (p : K))
    (h2 : ∃ γ, IsLeast (kummerMixedValueSet p a) γ ∧ valuation K (p : K) ^ p < γ ^ (p - 1)) :
    IsDefectlessIn K K⟮ϑ⟯ ∧ IsPurelyWild K K⟮ϑ⟯ := by
  rcases (kummerMixed_case2_iff hϑ hnp ha).mp h2 with ⟨c, hlt, h21 | ⟨d, hd, h22⟩⟩
  · have h := kummerMixed_case2_1 hϑ hnp ha hlt h21; exact ⟨h.2.1, h.2.2.1⟩
  · have h := kummerMixed_case2_2 hϑ hnp ha hlt hd h22; exact ⟨h.2.1, h.2.2.1⟩


end Case2And3

end Lemma13_22

end ValuativeRel
