/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Defect.OstrowskiLemmaGeneral
public import ValuationTheory.Tame.KaplanskyAlgebraic
public import ValuationTheory.Tame.TameCharacterization

/-!
# Characterization of `p`-closed henselian valued fields (Kuhlmann, §13.11, Theorem 13.52)

A henselian valued field `(K, v)` of prime characteristic `p > 0` is `p`-closed if and only if it
is an algebraically maximal Kaplansky field.

## Main results

* `ValuativeRel.isKaplanskyField_of_isPClosed`: every `p`-closed valued field of characteristic
  `p > 0` is a Kaplansky field.
* `ValuativeRel.isDefectless_of_isPClosed`, `ValuativeRel.isAlgebraicallyMaximal_of_isPClosed`:
  every `p`-closed henselian valued field of characteristic `p > 0` is defectless, hence
  algebraically maximal.
* `ValuativeRel.isPClosed_of_isAlgebraicallyMaximal_of_isKaplanskyField`: every algebraically
  maximal henselian Kaplansky field of characteristic `p > 0` is `p`-closed.
* `ValuativeRel.theorem13_52`: **Kuhlmann, Theorem 13.52**.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §13.11, Theorem 13.52.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

private theorem charP_residueField_of_charP {F : Type*} [Field F] [ValuativeRel F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] : CharP 𝓀[F] p :=
  (CharP.charP_iff_prime_eq_zero hp.out).mpr <| by
    rw [← map_natCast (IsLocalRing.residue 𝒪[F]), show (p : 𝒪[F]) = 0 from Subtype.ext (by simp),
      map_zero]

variable {K : Type u} [Field K] [ValuativeRel K]

/-- Every `p`-closed valued field of characteristic `p > 0` is a Kaplansky field
(Kuhlmann, §13.11, Theorem 13.52, forward direction). -/
theorem isKaplanskyField_of_isPClosed (p : ℕ) [Fact p.Prime] [CharP K p] (hK : IsPClosed p K) :
    IsKaplanskyField K := by
  have : CharP 𝓀[K] p := charP_residueField_of_charP p
  refine isKaplanskyField_of_forall_not_dvd_finrank_of_charP (p := p) fun L _ _ _ ↦ ?_
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let φ : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let E : IntermediateField K (AlgebraicClosure K) := φ.fieldRange
  let e : L ≃ₐ[K] E := φ.equivFieldRange
  have : FiniteDimensional K E := e.toLinearEquiv.finiteDimensional
  rw [e.toLinearEquiv.finrank_eq]
  exact not_dvd_finrank_of_isPClosed p hK E

variable [IsHenselian K]

/-- Every `p`-closed henselian valued field of characteristic `p > 0` is defectless
(Kuhlmann, §13.11, Theorem 13.52, forward direction). -/
theorem isDefectless_of_isPClosed (p : ℕ) [hp : Fact p.Prime] [CharP K p] (hK : IsPClosed p K) :
    IsDefectless K := by
  have : CharP 𝓀[K] p := charP_residueField_of_charP p
  have : ExpChar 𝓀[K] p := .prime hp.out
  have hexp : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
  refine ⟨fun L _ ↦ ?_⟩
  let := absoluteValuativeRel K
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
  rw [isDefectlessIn_iff_ramificationIdx_mul_inertiaDeg_eq_finrank_of_subsingleton K L]
  obtain ⟨n, hn⟩ := ValuativeExtension.exists_finrank_eq_pow_mul_of_isHenselian (K := K) (L := L)
  rw [hexp] at hn
  cases n with
  | zero => simpa [pow_zero, one_mul] using hn.symm
  | succ m =>
    exact (not_dvd_finrank_of_isPClosed p hK L
      ⟨p ^ m * ValuativeExtension.ramificationIdx K L * ValuativeExtension.inertiaDeg K L,
        by rw [hn, pow_succ']; ring⟩).elim

/-- Every `p`-closed henselian valued field of characteristic `p > 0` is algebraically maximal
(Kuhlmann, §13.11, Theorem 13.52, forward direction). -/
theorem isAlgebraicallyMaximal_of_isPClosed (p : ℕ) [Fact p.Prime] [CharP K p]
    (hK : IsPClosed p K) : IsAlgebraicallyMaximal K := by
  have : IsDefectless K := isDefectless_of_isPClosed p hK
  exact isAlgebraicallyMaximal_of_isDefectless

/-- **Kuhlmann, Theorem 13.52 ("⇐")**: every algebraically maximal henselian Kaplansky field of
characteristic `p > 0` is `p`-closed. -/
theorem isPClosed_of_isAlgebraicallyMaximal_of_isKaplanskyField (p : ℕ) [hp : Fact p.Prime]
    [CharP K p] (hmax : IsAlgebraicallyMaximal K) (hkap : IsKaplanskyField K) :
    IsPClosed p K := by
  have : CharP 𝓀[K] p := charP_residueField_of_charP p
  have : ExpChar 𝓀[K] p := .prime hp.out
  have hexp : ringExpChar 𝓀[K] = p := ringExpChar.eq 𝓀[K] p
  have htame : IsTameField K :=
    isTameField_of_isAlgebraicallyMaximal_of_divisible_of_perfectField hmax
      hkap.exists_pow_eq hkap.perfectField_residueField
  refine (isPClosed_iff_forall_not_dvd_finrank p K).mpr fun L hfin ↦ ?_
  obtain ⟨hcop, hsep, hdef⟩ := htame L le_top hfin
  let := absoluteValuativeRel K
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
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

/-- **Kuhlmann, Theorem 13.52 (§13.11)**: a henselian valued field of characteristic `p > 0` is
`p`-closed if and only if it is an algebraically maximal Kaplansky field. -/
theorem theorem13_52 (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsPClosed p K ↔ IsAlgebraicallyMaximal K ∧ IsKaplanskyField K :=
  ⟨fun hK ↦ ⟨isAlgebraicallyMaximal_of_isPClosed p hK, isKaplanskyField_of_isPClosed p hK⟩,
   fun ⟨hmax, hkap⟩ ↦ isPClosed_of_isAlgebraicallyMaximal_of_isKaplanskyField p hmax hkap⟩

end ValuativeRel
