/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.TameFields
public import ValuationTheory.Tame.TameCharacterization
public import ValuationTheory.Tame.MaximalHenselian

/-!
# General facts for Kuhlmann §14.9, Example 14.35

Establishes the general valuation-theoretic facts used in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.35** (p. 379):

* `ValuativeRel.isPurelyWildField_of_divisible_of_isAlgClosed` : a henselian valued field
  with divisible value group and algebraically closed residue field is equal to its absolute
  ramification field (`IsPurelyWildField`).
* `ValuativeRel.isAlgClosed_of_isAlgebraicallyMaximal_of_divisible_of_isAlgClosed` : an
  algebraically maximal henselian valued field with divisible value group and algebraically
  closed residue field is algebraically closed.
* `ValuativeRel.isAlgClosed_of_isImmediate_of_isMaximalField` : every maximal immediate
  extension of a valued field with divisible value group and algebraically closed residue
  field is algebraically closed.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.9 (Lemma 13.33, Lemma 13.37)
  and §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section Example14_35General

private theorem example14_35_pow_strictMono_of_ne_zero {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] {k : ℕ} (hk : k ≠ 0) :
    StrictMono (fun x : Γ ↦ x ^ k) :=
  fun _ _ hxy ↦ pow_lt_pow_left₀ hxy zero_le hk

/-- A henselian valued field with divisible value group and algebraically closed residue
field is equal to its absolute ramification field, i.e., purely wild
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_of_divisible_of_isAlgClosed
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    (hdiv : ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ)
    (hres : IsAlgClosed 𝓀[K]) :
    IsPurelyWildField K := by
  rw [isPurelyWildField_iff_absoluteRamificationField_eq_bot, eq_bot_iff]
  intro x hx
  let E : IntermediateField K (AlgebraicClosure K) := K⟮x⟯
  have hEle : E ≤ absoluteRamificationField K := adjoin_simple_le_iff.mpr hx
  have hfin : FiniteDimensional K E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap E (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField E
  have hdef : IsDefectlessIn K E :=
    (isTame_absoluteRamificationField (K := K) E hEle hfin).2.2
  have : Subsingleton (extensions K E) :=
    IsHenselian.subsingleton_extensions (K := K) (L := E)
  have hmul : ramificationIdx K E * inertiaDeg K E = Module.finrank K E :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K E).mp hdef
  have he : ramificationIdx K E = 1 := by
    have : Finite (valueGroupQuotient K E) := finite_valueGroup_quotient (K := K) (L := E)
    have hcard_eq : Nat.card (valueGroupQuotient K E) = ramificationIdx K E := by
      rw [ramificationIdx, Subgroup.index_eq_card]
    have he_ne : ramificationIdx K E ≠ 0 := ramificationIdx_ne_zero (K := K) (L := E)
    have he_pos : 0 < ramificationIdx K E := Nat.pos_of_ne_zero he_ne
    refine ramificationIdx_eq_one_iff.mpr fun α ↦ ?_
    by_cases hα : α = 0
    · exact ⟨0, by rw [hα, map_zero]⟩
    · let u : (ValueGroupWithZero E)ˣ := Units.mk0 α hα
      have hqpow :
          (QuotientGroup.mk u : valueGroupQuotient K E) ^ ramificationIdx K E = 1 := by
        rw [← hcard_eq]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard _)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqpow
      obtain ⟨γ, hγ⟩ := hqpow
      obtain ⟨δ, hδ⟩ := hdiv (ramificationIdx K E) he_pos γ
      refine ⟨δ.1, (example14_35_pow_strictMono_of_ne_zero he_ne).injective ?_⟩
      rw [← map_pow]
      have h1 : (Units.map (mapValueGroupWithZero K E).toMonoidHom
          (δ ^ ramificationIdx K E)).1 = (u ^ ramificationIdx K E).1 := by
        rw [hδ, hγ]
      simpa [u] using h1
  have : Module.Finite 𝓀[K] 𝓀[E] := finite_residueField_extension (K := K) (L := E)
  have : Algebra.IsAlgebraic 𝓀[K] 𝓀[E] := Algebra.IsAlgebraic.of_finite 𝓀[K] 𝓀[E]
  have : IsAlgClosed 𝓀[K] := hres
  have hf : inertiaDeg K E = 1 :=
    inertiaDeg_eq_one_iff.mpr
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝓀[K]) (K := 𝓀[E])).2
  have hfin1 : Module.finrank K E = 1 := by rw [← hmul, he, hf, mul_one]
  have hrange : LinearMap.range (Algebra.linearMap K E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (by rw [LinearMap.finrank_range_of_inj (algebraMap K E).injective,
        Module.finrank_self, hfin1])
  obtain ⟨k, hk⟩ : (⟨x, mem_adjoin_simple_self K x⟩ : E) ∈
      LinearMap.range (Algebra.linearMap K E) := by
    rw [hrange]
    trivial
  exact mem_bot.mpr ⟨k, congrArg Subtype.val hk⟩

/-- An algebraically maximal henselian valued field with divisible value group and
algebraically closed residue field is algebraically closed
(Kuhlmann, Lemma 13.37 and §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_of_isAlgebraicallyMaximal_of_divisible_of_isAlgClosed
    {M : Type u} [Field M] [ValuativeRel M] [IsHenselian M]
    (hmax : IsAlgebraicallyMaximal M)
    (hdiv : ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero M)ˣ,
      ∃ δ : (ValueGroupWithZero M)ˣ, δ ^ n = γ)
    (hres : IsAlgClosed 𝓀[M]) :
    IsAlgClosed M := by
  have : IsAlgClosed 𝓀[M] := hres
  have hperf : PerfectField 𝓀[M] := by
    have hp_exp : ExpChar 𝓀[M] (ringExpChar 𝓀[M]) := inferInstance
    generalize ringExpChar 𝓀[M] = p at hp_exp
    cases hp_exp with
    | zero => exact inferInstance
    | prime hp =>
      have : Fact p.Prime := ⟨hp⟩
      have : ExpChar 𝓀[M] p := .prime hp
      have : PerfectRing 𝓀[M] p := PerfectRing.ofSurjective 𝓀[M] p fun a ↦ by
        obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
        exact ⟨b, by simpa [frobenius_def] using hb⟩
      exact PerfectRing.toPerfectField 𝓀[M] p
  have hpos : 0 < ringExpChar 𝓀[M] := by
    rcases ringExpChar_eq_one_or_prime 𝓀[M] with h1 | hp
    · omega
    · exact hp.pos
  have htame : IsTameField M :=
    isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField
      hmax (hdiv _ hpos) hperf
  have htop : absoluteRamificationField M = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp htame
  have hpw : IsPurelyWildField M :=
    isPurelyWildField_of_divisible_of_isAlgClosed hdiv hres
  have hbot : absoluteRamificationField M = ⊥ :=
    isPurelyWildField_iff_absoluteRamificationField_eq_bot.mp hpw
  have hbot_top : (⊥ : IntermediateField M (AlgebraicClosure M)) = ⊤ :=
    hbot.symm.trans htop
  let e : M ≃+* AlgebraicClosure M :=
    RingEquiv.ofBijective (algebraMap M (AlgebraicClosure M))
      ⟨RingHom.injective _, fun y ↦ mem_bot.mp (hbot_top ▸ mem_top)⟩
  exact IsAlgClosed.of_ringEquiv (AlgebraicClosure M) M e.symm

/-- Every maximal immediate extension of a valued field with divisible value group and
algebraically closed residue field is algebraically closed
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_of_isImmediate_of_isMaximalField
    {K M : Type u} [Field K] [Field M] [Algebra K M]
    [ValuativeRel K] [ValuativeRel M] [ValuativeExtension K M]
    (hdiv : ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero K)ˣ,
      ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ)
    (hres : IsAlgClosed 𝓀[K])
    (himm : IsImmediate K M) (hmax : IsMaximalField M) :
    IsAlgClosed M := by
  have : IsHenselian M := hmax.isHenselian
  have hmaxAlg : IsAlgebraicallyMaximal M := hmax.isAlgebraicallyMaximal
  have hdivM : ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero M)ˣ,
      ∃ δ : (ValueGroupWithZero M)ˣ, δ ^ n = γ := by
    intro n hn γ
    obtain ⟨a, ha⟩ := himm.1 γ.1
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact γ.ne_zero ha.symm
    obtain ⟨δ, hδ⟩ := hdiv n hn (Units.mk0 a ha0)
    refine ⟨Units.map (mapValueGroupWithZero K M).toMonoidHom δ, ?_⟩
    rw [← map_pow, hδ]
    exact Units.ext ha
  have : IsAlgClosed 𝓀[K] := hres
  have hresM : IsAlgClosed 𝓀[M] :=
    IsAlgClosed.of_ringEquiv 𝓀[K] 𝓀[M]
      (RingEquiv.ofBijective (algebraMap 𝓀[K] 𝓀[M]) ⟨RingHom.injective _, himm.2⟩)
  exact isAlgClosed_of_isAlgebraicallyMaximal_of_divisible_of_isAlgClosed hmaxAlg hdivM hresM

end Example14_35General

end ValuativeRel
