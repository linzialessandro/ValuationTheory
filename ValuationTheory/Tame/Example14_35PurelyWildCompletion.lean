/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35General
public import ValuationTheory.Tame.CompletionHenselian
public import ValuationTheory.Tame.CompletionBasic

/-!
# Completion of a purely wild henselian field (Kuhlmann, §14.9, Example 14.35)

Proves the general statement used in the closing paragraph of Kuhlmann's Example 14.35 (p. 379):
if `(K, v)` is a henselian valued field equal to its absolute ramification field
(`IsPurelyWildField K`), then its completion `Completion K` is again equal to its
absolute ramification field (`IsPurelyWildField (Completion K)`).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero

universe u

namespace ValuativeRel

private theorem example14_35_isSepClosed_of_ringEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    [IsSepClosed k₁] (e : k₁ ≃+* k₂) : IsSepClosed k₂ :=
  ⟨fun p hp ↦ by
    have hs := (IsSepClosed.splits_of_separable (p.map e.symm.toRingHom) hp.map).map e.toRingHom
    have hid : e.toRingHom.comp e.symm.toRingHom = RingHom.id k₂ := by ext x; simp
    rwa [Polynomial.map_map, hid, Polynomial.map_id] at hs⟩

private theorem example14_35_isSepClosed_of_isPurelyWildField {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K] (hK : IsPurelyWildField K) : IsSepClosed 𝓀[K] := by
  have hbot : absoluteRamificationField K = ⊥ :=
    isPurelyWildField_iff_absoluteRamificationField_eq_bot.mp hK
  have hIbot : absoluteInertiaField K = ⊥ :=
    eq_bot_iff.mpr ((absoluteInertiaField_le_absoluteRamificationField K).trans hbot.le)
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := absoluteInertiaFieldValuativeRel K
  have : ValuativeExtension K (absoluteInertiaField K) :=
    valuativeExtension_of_intermediateField _
  have hsurj : Function.Surjective (algebraMap 𝓀[K] 𝓀[absoluteInertiaField K]) := fun y ↦ by
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    have hxbot : (x.1 : AlgebraicClosure K) ∈
        (⊥ : IntermediateField K (AlgebraicClosure K)) := by
      rw [← hIbot]; exact x.1.2
    obtain ⟨c, hc⟩ := mem_bot.mp hxbot
    have hcx : algebraMap K (absoluteInertiaField K) c = x.1 := Subtype.ext hc
    have hc_mem : c ∈ 𝒪[K] := (mem_integer_iff_valuation_le_one).mpr <|
      (mapValueGroupWithZero_strictMono (A := K) (B := absoluteInertiaField K)).le_iff_le.mp <| by
        rw [mapValueGroupWithZero_valuation, hcx, map_one]
        exact mem_integer_iff_valuation_le_one.mp x.2
    refine ⟨IsLocalRing.residue 𝒪[K] ⟨c, hc_mem⟩, ?_⟩
    change IsLocalRing.ResidueField.map (algebraMap 𝒪[K] 𝒪[absoluteInertiaField K]) _ = _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext hcx
  have := isSepClosed_residueField_absoluteInertiaField K
  exact example14_35_isSepClosed_of_ringEquiv
    (RingEquiv.ofBijective _
      ⟨(algebraMap 𝓀[K] 𝓀[absoluteInertiaField K]).injective, hsurj⟩).symm

private theorem example14_35_isPPrimeDivisible_of_isPurelyWildField {K : Type u} [Field K]
    [ValuativeRel K] [IsHenselian K] (hK : IsPurelyWildField K) :
    ∀ (n : ℕ), 0 < n → Nat.Coprime n (ringExpChar 𝓀[K]) →
      ∀ γ : (ValueGroupWithZero K)ˣ, ∃ δ : (ValueGroupWithZero K)ˣ, δ ^ n = γ := by
  have hbot : absoluteRamificationField K = ⊥ :=
    isPurelyWildField_iff_absoluteRamificationField_eq_bot.mp hK
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := absoluteRamificationFieldValuativeRel K
  have : ValuativeExtension K (absoluteRamificationField K) :=
    valuativeExtension_of_intermediateField _
  intro n hn hcop γ
  let ι := Units.map (mapValueGroupWithZero K (absoluteRamificationField K)).toMonoidHom
  have hι_inj : Function.Injective ι := Units.map_injective
    (mapValueGroupWithZero_strictMono (A := K) (B := absoluteRamificationField K)).injective
  obtain ⟨δr, hδr⟩ := isPPrimeDivisible_valueGroup_absoluteRamificationField K (ι γ) hn hcop
  obtain ⟨x, hx⟩ := valuation_surjective (K := absoluteRamificationField K) δr.1
  have hxbot : (x : AlgebraicClosure K) ∈ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    rw [← hbot]; exact x.2
  obtain ⟨c, hc⟩ := mem_bot.mp hxbot
  have hcx : algebraMap K (absoluteRamificationField K) c = x := Subtype.ext hc
  let δ : (ValueGroupWithZero K)ˣ := Units.mk0 (valuation K c) fun h0 ↦ δr.ne_zero
    (by rw [← hx, ← hcx, ← mapValueGroupWithZero_valuation (A := K), h0, map_zero])
  have hιδ : ι δ = δr := Units.ext <| by
    change mapValueGroupWithZero K (absoluteRamificationField K) (valuation K c) = δr.1
    rw [mapValueGroupWithZero_valuation, hcx, hx]
  exact ⟨δ, hι_inj (by rw [map_pow, hιδ, hδr])⟩

private theorem example14_35_isPurelyWildField_of_isSepClosed_of_isPPrimeDivisible
    {F : Type u} [Field F] [ValuativeRel F] [IsHenselian F] [IsSepClosed 𝓀[F]]
    (hdiv : ∀ (n : ℕ), 0 < n → Nat.Coprime n (ringExpChar 𝓀[F]) →
      ∀ γ : (ValueGroupWithZero F)ˣ, ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ n = γ) :
    IsPurelyWildField F := by
  rw [isPurelyWildField_iff_absoluteRamificationField_eq_bot, eq_bot_iff]
  intro x hx
  let E : IntermediateField F (AlgebraicClosure F) := F⟮x⟯
  have hfin : FiniteDimensional F E :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  let := absoluteValuativeRel F
  have := absoluteValuativeExtension F
  let := ValuativeRel.comap (algebraMap E (AlgebraicClosure F))
  have := valuativeExtension_of_intermediateField E
  obtain ⟨hcop, hsepE, hdef⟩ :=
    isTame_absoluteRamificationField (K := F) E (adjoin_simple_le_iff.mpr hx) hfin
  have : Subsingleton (extensions F E) := IsHenselian.subsingleton_extensions (K := F) (L := E)
  have hmul : ramificationIdx F E * inertiaDeg F E = Module.finrank F E :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton F E).mp hdef
  have he : ramificationIdx F E = 1 := by
    have : Finite (valueGroupQuotient F E) := finite_valueGroup_quotient (K := F) (L := E)
    have hcard_eq : Nat.card (valueGroupQuotient F E) = ramificationIdx F E := by
      rw [ramificationIdx, Subgroup.index_eq_card]
    have he_ne : ramificationIdx F E ≠ 0 := ramificationIdx_ne_zero (K := F) (L := E)
    refine ramificationIdx_eq_one_iff.mpr fun α ↦ ?_
    by_cases hα : α = 0
    · exact ⟨0, by rw [hα, map_zero]⟩
    · let u : (ValueGroupWithZero E)ˣ := Units.mk0 α hα
      have hqpow :
          (QuotientGroup.mk u : valueGroupQuotient F E) ^ ramificationIdx F E = 1 := by
        rw [← hcard_eq]
        exact orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard _)
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqpow
      obtain ⟨γ, hγ⟩ := hqpow
      obtain ⟨δ, hδ⟩ := hdiv (ramificationIdx F E) (Nat.pos_of_ne_zero he_ne) hcop γ
      have hmono : StrictMono (fun t : ValueGroupWithZero E ↦ t ^ ramificationIdx F E) :=
        fun _ _ hlt ↦ pow_lt_pow_left₀ hlt zero_le he_ne
      refine ⟨δ.1, hmono.injective ?_⟩
      rw [← map_pow]
      have h1 : (Units.map (mapValueGroupWithZero F E).toMonoidHom
          (δ ^ ramificationIdx F E)).1 = (u ^ ramificationIdx F E).1 := by rw [hδ, hγ]
      simpa [u] using h1
  have : Module.Finite 𝓀[F] 𝓀[E] := finite_residueField_extension (K := F) (L := E)
  have : Algebra.IsAlgebraic 𝓀[F] 𝓀[E] := Algebra.IsAlgebraic.of_finite 𝓀[F] 𝓀[E]
  have : Algebra.IsSeparable 𝓀[F] 𝓀[E] := hsepE
  have hsurj : Function.Surjective (algebraMap 𝓀[F] 𝓀[E]) := fun y ↦ by
    have hint : IsIntegral 𝓀[F] y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
    have hmonic : (minpoly 𝓀[F] y).Monic := minpoly.monic hint
    have hirr : Irreducible (minpoly 𝓀[F] y) := minpoly.irreducible hint
    have hspl : (minpoly 𝓀[F] y).Splits :=
      IsSepClosed.splits_of_separable _ (Algebra.IsSeparable.isSeparable 𝓀[F] y)
    have hne : (minpoly 𝓀[F] y).roots ≠ 0 := fun h0 ↦ by
      have h1 : minpoly 𝓀[F] y = 1 := by simpa [h0] using hspl.eq_prod_roots_of_monic hmonic
      exact hirr.not_isUnit (by rw [h1]; exact isUnit_one)
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ((mem_roots hmonic.ne_zero).mp ha)
    rcases hirr.isUnit_or_isUnit hq with hX | hqU
    · exact absurd (natDegree_eq_zero_of_isUnit hX) (by simp)
    · have h0 : aeval y (X - C a) * aeval y q = 0 := by
        rw [← map_mul, ← hq]; exact minpoly.aeval 𝓀[F] y
      exact ⟨a, (sub_eq_zero.mp (by
        simpa using (mul_eq_zero.mp h0).resolve_right (hqU.map (aeval y)).ne_zero)).symm⟩
  have hf : inertiaDeg F E = 1 := inertiaDeg_eq_one_iff.mpr hsurj
  exact IntermediateField.finrank_adjoin_simple_eq_one_iff.mp (by rw [← hmul, he, hf, mul_one])

/-- **General fact (Kuhlmann, §14.9, Example 14.35, p. 379)**: the completion of a henselian
valued field equal to its absolute ramification field (`IsPurelyWildField`) again equals
its absolute ramification field. -/
theorem isPurelyWildField_completion {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
    (hK : IsPurelyWildField K) :
    IsPurelyWildField (Completion K) := by
  have : IsSepClosed 𝓀[K] := example14_35_isSepClosed_of_isPurelyWildField hK
  have : IsSepClosed 𝓀[Completion K] :=
    example14_35_isSepClosed_of_ringEquiv (residueFieldCompletionEquiv K)
  have hdivK := example14_35_isPPrimeDivisible_of_isPurelyWildField hK
  refine example14_35_isPurelyWildField_of_isSepClosed_of_isPPrimeDivisible fun n hn hcop γ ↦ ?_
  rw [ringExpChar_residueField_completion K] at hcop
  obtain ⟨a, ha⟩ := mapValueGroupWithZero_completion_surjective K γ.1
  obtain ⟨δ, hδ⟩ := hdivK n hn hcop
    (Units.mk0 a fun h0 ↦ γ.ne_zero (by rw [← ha, h0, map_zero]))
  exact ⟨Units.map (mapValueGroupWithZero K (Completion K)).toMonoidHom δ,
    by rw [← map_pow, hδ]; exact Units.ext ha⟩

end ValuativeRel
