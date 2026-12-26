/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Theorem13_52

/-!
# Tame characterization of Kaplansky fields and Exercise 13.1 (Kuhlmann, §13.11)

This file completes the formalization of Kuhlmann, *Valuation Theory*, §13.11:

* **Theorem 13.53** (`ValuativeRel.theorem13_53`): a henselian Kaplansky field is algebraically
  maximal if and only if it is a tame field.
* **Exercise 13.1** (`ValuativeRel.not_dvd_finrank_of_isTame`,
  `ValuativeRel.isPurelyWild_of_finrank_eq_pow`, `ValuativeRel.exercise13_1`): for a henselian
  Kaplansky field `(K, v)` with residue characteristic `p`, no finite tame extension has degree
  divisible by `p`, and every finite extension of degree a power of `p` is purely wild.

## Main results

* `ValuativeRel.theorem13_53`: **Kuhlmann, Theorem 13.53**.
* `ValuativeRel.isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField`: every algebraically
  maximal henselian Kaplansky field is tame.
* `ValuativeRel.isPClosed_iff_isTameField_and_isKaplanskyField`: in characteristic `p > 0`, a
  henselian valued field is `p`-closed iff it is a tame Kaplansky field.
* `ValuativeRel.not_dvd_finrank_of_isTame`: **Kuhlmann, Exercise 13.1 (first part)**.
* `ValuativeRel.isPurelyWild_of_finrank_eq_pow`,
  `ValuativeRel.isPurelyWild_of_finrank_eq_ringExpChar_pow`:
  **Kuhlmann, Exercise 13.1 (second part)**.
* `ValuativeRel.exercise13_1`: **Kuhlmann, Exercise 13.1**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11, Theorem 13.53 and Exercise 13.1.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

local notation "K̃" => AlgebraicClosure K

/-! ### Kuhlmann, Theorem 13.53 -/

/-- **Kuhlmann, Theorem 13.53 (§13.11)**: a henselian Kaplansky field is algebraically maximal if
and only if it is a tame field. -/
theorem theorem13_53 (hkap : IsKaplanskyField K) : IsAlgebraicallyMaximal K ↔ IsTameField K := by
  have h14 := (isTameField_tfae (K := K)).out 1 4
  exact ⟨fun hmax ↦ h14.mpr ⟨hmax, hkap.exists_pow_eq, hkap.perfectField_residueField⟩,
    IsTameField.isAlgebraicallyMaximal⟩

/-- Every algebraically maximal henselian Kaplansky field is a tame field
(Kuhlmann, §13.11, Theorem 13.53). -/
theorem isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField
    (hmax : IsAlgebraicallyMaximal K) (hkap : IsKaplanskyField K) : IsTameField K :=
  (theorem13_53 hkap).mp hmax

/-- A henselian valued field of characteristic `p > 0` is `p`-closed if and only if it is a tame
Kaplansky field (combining Kuhlmann, Theorems 13.52 and 13.53). -/
theorem isPClosed_iff_isTameField_and_isKaplanskyField (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsPClosed p K ↔ IsTameField K ∧ IsKaplanskyField K := by
  rw [theorem13_52 p]
  exact ⟨fun ⟨hmax, hkap⟩ ↦ ⟨(theorem13_53 hkap).mp hmax, hkap⟩,
    fun ⟨htame, hkap⟩ ↦ ⟨htame.isAlgebraicallyMaximal, hkap⟩⟩

/-! ### Kuhlmann, Exercise 13.1 -/

/-- **Kuhlmann, Exercise 13.1 (§13.11, first part)**: if `(K, v)` is a henselian Kaplansky field
with prime residue characteristic `p` and `(L|K, v)` is a finite tame extension, then `p` does not
divide `[L : K]`. -/
theorem not_dvd_finrank_of_isTame (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (hkap : IsKaplanskyField K) (L : IntermediateField K K̃) [hfin : FiniteDimensional K L]
    (htame : IsTame K L) : ¬ p ∣ Module.finrank K L := by
  have : ExpChar 𝓀[K] p := .prime hp.out
  have hexp : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
  obtain ⟨hcop, hsep, hdef⟩ := htame L le_rfl hfin
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  have hef : ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L =
      Module.finrank K L :=
    (isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L).mp hdef
  have he_ndvd : ¬ p ∣ ValuativeExtension.ramificationIdx K L := by
    have hcop' : Nat.Coprime (ValuativeExtension.ramificationIdx K L) p := by
      change Nat.Coprime (ValuativeExtension.ramificationIdx K L) (ringExpChar 𝓀[K]) at hcop
      rwa [hexp] at hcop
    exact hp.out.coprime_iff_not_dvd.mp hcop'.symm
  have : FiniteDimensional 𝓀[K] 𝓀[L] :=
    ValuativeExtension.finite_residueField_extension (K := K) (L := L)
  have : Algebra.IsSeparable 𝓀[K] 𝓀[L] := hsep
  have hf_ndvd : ¬ p ∣ ValuativeExtension.inertiaDeg K L := by
    simpa [ValuativeExtension.inertiaDeg] using hkap.not_dvd_finrank (p := p) 𝓀[L]
  rw [← hef]
  intro hdvd
  exact (hp.out.dvd_mul.mp hdvd).elim he_ndvd hf_ndvd

/-- **Kuhlmann, Exercise 13.1 (§13.11, second part)**: if `(K, v)` is a henselian Kaplansky field
with prime residue characteristic `p`, then every finite extension `(L|K, v)` of degree a power of
`p` is purely wild. -/
theorem isPurelyWild_of_finrank_eq_pow (p : ℕ) [hp : Fact p.Prime] [CharP 𝓀[K] p]
    (hkap : IsKaplanskyField K) (L : IntermediateField K K̃) [FiniteDimensional K L]
    {n : ℕ} (hdeg : Module.finrank K L = p ^ n) : IsPurelyWild K L := by
  have : ExpChar 𝓀[K] p := .prime hp.out
  have hexp : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
  let := absoluteValuativeRel K
  have : ValuativeExtension K K̃ := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L K̃)
  have : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  obtain ⟨a, ha⟩ := ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := L)
  rw [hexp, hdeg] at ha
  refine ⟨?_, ?_⟩
  · rw [hexp]
    refine IsPGroup.of_card_dvd_pow (n := n) ?_
    have hcard :
        Nat.card ((ValueGroupWithZero L)ˣ ⧸ ValuativeExtension.valueGroupSubgroup K L) =
          ValuativeExtension.ramificationIdx K L := by
      rw [ValuativeExtension.ramificationIdx, Subgroup.index_eq_card]
    rw [hcard]
    exact ⟨p ^ a * ValuativeExtension.inertiaDeg K L, by rw [ha]; ring⟩
  · have hf_dvd : ValuativeExtension.inertiaDeg K L ∣ p ^ n :=
      ⟨p ^ a * ValuativeExtension.ramificationIdx K L, by rw [ha]; ring⟩
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp.out).mp hf_dvd
    have : FiniteDimensional 𝓀[K] 𝓀[L] :=
      ValuativeExtension.finite_residueField_extension (K := K) (L := L)
    have : Algebra.IsAlgebraic 𝓀[K] 𝓀[L] := Algebra.IsAlgebraic.of_finite 𝓀[K] 𝓀[L]
    have : PerfectField 𝓀[K] := hkap.perfectField_residueField
    have : Algebra.IsSeparable 𝓀[K] 𝓀[L] := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have hf_ndvd : ¬ p ∣ ValuativeExtension.inertiaDeg K L := by
      simpa [ValuativeExtension.inertiaDeg] using hkap.not_dvd_finrank (p := p) 𝓀[L]
    have hf1 : ValuativeExtension.inertiaDeg K L = 1 := by
      cases m with
      | zero => simpa [pow_zero] using hm
      | succ m' => exact (hf_ndvd ⟨p ^ m', by rw [hm, pow_succ']⟩).elim
    rw [ValuativeExtension.inertiaDeg_eq_one_iff] at hf1
    rw [isPurelyInseparable_iff_pow_mem 𝓀[K] p]
    intro x
    obtain ⟨r, rfl⟩ := hf1 x
    exact ⟨0, r, by simp⟩

/-- **Kuhlmann, Exercise 13.1 (§13.11, second part, arbitrary residue characteristic)**: over a
henselian Kaplansky field `(K, v)` with residue characteristic exponent `p = ringExpChar 𝓀[K]`,
every finite extension `(L|K, v)` of degree a power of `p` is purely wild. -/
theorem isPurelyWild_of_finrank_eq_ringExpChar_pow (hkap : IsKaplanskyField K)
    (L : IntermediateField K K̃) [FiniteDimensional K L] {n : ℕ}
    (hdeg : Module.finrank K L = ringExpChar 𝓀[K] ^ n) : IsPurelyWild K L := by
  have hp_exp : ExpChar 𝓀[K] (ringExpChar 𝓀[K]) := inferInstance
  generalize hpdef : ringExpChar 𝓀[K] = p at hp_exp hdeg
  cases hp_exp with
  | zero =>
    have hbot : L = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by simpa using hdeg)
    exact hbot ▸ isPurelyWild_bot
  | prime hp =>
    have : Fact p.Prime := ⟨hp⟩
    exact isPurelyWild_of_finrank_eq_pow p hkap L hdeg

/-- **Kuhlmann, Exercise 13.1 (§13.11)**: over a henselian Kaplansky field `(K, v)` with prime
residue characteristic `p`, no finite tame extension has degree divisible by `p`, and every finite
extension of degree a power of `p` is purely wild. -/
theorem exercise13_1 (p : ℕ) [Fact p.Prime] [CharP 𝓀[K] p] (hkap : IsKaplanskyField K) :
    (∀ (L : IntermediateField K K̃) [FiniteDimensional K L],
      IsTame K L → ¬ p ∣ Module.finrank K L) ∧
    (∀ (L : IntermediateField K K̃) [FiniteDimensional K L] (n : ℕ),
      Module.finrank K L = p ^ n → IsPurelyWild K L) :=
  ⟨fun L _ htame ↦ not_dvd_finrank_of_isTame p hkap L htame,
   fun L _ _ hdeg ↦ isPurelyWild_of_finrank_eq_pow p hkap L hdeg⟩

end ValuativeRel
