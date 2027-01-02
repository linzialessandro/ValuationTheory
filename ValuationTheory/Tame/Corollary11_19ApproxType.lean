/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ApproximationTypeAlgebraic
public import ValuationTheory.Defect.OstrowskiLemmaGeneral
public import ValuationTheory.Tame.AlgebraicallyMaximal

/-!
# Kuhlmann Corollary 11.19 (approximation types) and algebraically maximal fields

Formalizes the approximation-type clause of **Kuhlmann, Corollary 11.19**: over a henselian valued
field `(K, v)` with residue characteristic exponent `p = ringExpChar 𝓀[K]`,
every associated minimal polynomial of a nontrivial immediate algebraic approximation type `A`
over `K` has degree a positive power of `p`.

As consequences we deduce:
* Over a henselian valued field of residue characteristic zero (`[CharZero 𝓀[K]]`), every
  algebraic approximation type is trivial, and every nontrivial immediate approximation type is
  transcendental.
* A henselian valued field `(K, v)` is algebraically maximal (`ValuativeRel.IsAlgebraicallyMaximal`)
  if and only if every algebraic approximation type over `K` is trivial; in particular, every
  nontrivial immediate approximation type over an algebraically maximal field is transcendental
  (used in the proof of Kuhlmann, Theorem 11.32).

Following `ValuativeExtension.exists_finrank_eq_pow_of_isImmediate_of_isHenselian`, the
characteristic exponent is the residue characteristic exponent `ringExpChar 𝓀[K]`. Following
Kuhlmann §8.6, nontriviality `¬ A.IsTrivial` is stated explicitly.

## Main results

* `ValuativeRel.corollary11_19_assocMinPoly` : **Kuhlmann, Corollary 11.19** (approximation types):
  every associated minimal polynomial of a nontrivial algebraic approximation type over a henselian
  field has degree a power of `ringExpChar 𝓀[K]`.
* `ValuativeRel.corollary11_19_assocMinPoly_pos` : strengthened form with exponent `1 ≤ n`.
* `ValuativeRel.corollary11_19_exists` : existence of an associated minimal polynomial whose degree
  is a power of `ringExpChar 𝓀[K]`.
* `ValuativeRel.isTrivial_of_isAlgebraicType_of_charZero_residueField` and
  `ValuativeRel.isTranscendentalType_of_isImmediateType_of_charZero_residueField` : residue
  characteristic zero consequences of Corollary 11.19.
* `ValuativeRel.IsAlgebraicallyMaximal.isTrivial_of_isAlgebraicType`,
  `ValuativeRel.IsAlgebraicallyMaximal.isTranscendentalType_of_isImmediateType`, and
  `ValuativeRel.isAlgebraicallyMaximal_iff_forall_isTrivial_of_isAlgebraicType` : characterization
  of algebraically maximal henselian fields via algebraic approximation types (Kuhlmann,
  §11 / proof of Theorem 11.32).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], Chapter 11 (Corollary 11.19, §11.5 /
  algebraically maximal fields, proof of Theorem 11.32).
-/

@[expose] public section

open Polynomial ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]

section Corollary1119

/-- **Kuhlmann, Corollary 11.19** (approximation-type clause): if `K` is henselian and `A` is a
nontrivial algebraic approximation type over `K` with associated minimal polynomial `f`, then
`f.natDegree` is a power of the residue characteristic exponent `ringExpChar 𝓀[K]`. -/
theorem corollary11_19_assocMinPoly {A : ApproximationType K}
    (hA : A.IsAlgebraicType) (hnt : ¬ A.IsTrivial)
    {f : Polynomial K} (hf : A.IsAssocMinPoly f) :
    ∃ n : ℕ, f.natDegree = ringExpChar 𝓀[K] ^ n := by
  let Ω := AlgebraicClosure K
  let : ValuativeRel Ω := absoluteValuativeRel K
  have : ValuativeExtension K Ω := absoluteValuativeExtension K
  obtain ⟨r, hrf, hrA⟩ :=
    exists_root_approxType_eq_of_not_fixesVal (Ω := Ω) hA.1 hnt hf.2.1
  let Er : IntermediateField K Ω := IntermediateField.adjoin K ({r} : Set Ω)
  let : ValuativeRel Er := ValuativeRel.comap (algebraMap Er Ω)
  have : ValuativeExtension K Er := valuativeExtension_comap_intermediateField Er
  have himm_r : IsImmediate K Er :=
    isImmediate_adjoin_of_isAssocMinPoly hA.1 hnt hf hrf hrA
  have hr_int : IsIntegral K r := ⟨f, hf.1, hrf⟩
  have : FiniteDimensional K Er := IntermediateField.adjoin.finiteDimensional hr_int
  obtain ⟨n, hn⟩ :=
    exists_finrank_eq_pow_of_isImmediate_of_isHenselian (K := K) (L := Er) himm_r
  have hirr : Irreducible f := ApproximationType.irreducible_of_isAssocMinPoly hA.1 hf
  have hmin : minpoly K r = f := (minpoly.eq_of_irreducible_of_monic hirr hrf hf.1).symm
  have hdeg : Module.finrank K Er = f.natDegree := by
    rw [IntermediateField.adjoin.finrank hr_int, hmin]
  exact ⟨n, hdeg.symm.trans hn⟩

/-- **Kuhlmann, Corollary 11.19** (positive-exponent form): any associated minimal polynomial `f`
of a nontrivial algebraic approximation type over a henselian field `K` has degree
`ringExpChar 𝓀[K] ^ n` with `1 ≤ n` (since `1 < f.natDegree`). -/
theorem corollary11_19_assocMinPoly_pos {A : ApproximationType K}
    (hA : A.IsAlgebraicType) (hnt : ¬ A.IsTrivial)
    {f : Polynomial K} (hf : A.IsAssocMinPoly f) :
    ∃ n : ℕ, 1 ≤ n ∧ f.natDegree = ringExpChar 𝓀[K] ^ n := by
  obtain ⟨n, hn⟩ := corollary11_19_assocMinPoly hA hnt hf
  have hgt : 1 < f.natDegree :=
    ApproximationType.one_lt_natDegree_of_isAssocMinPoly hA.1 hnt hf
  have hn1 : 1 ≤ n := by
    rcases n with _ | n
    · rw [pow_zero] at hn
      omega
    · exact Nat.succ_le_succ (Nat.zero_le n)
  exact ⟨n, hn1, hn⟩

/-- **Kuhlmann, Corollary 11.19** (existential form): every nontrivial algebraic approximation type
over a henselian field `K` admits an associated minimal polynomial whose degree is a power of
`ringExpChar 𝓀[K]`. -/
theorem corollary11_19_exists {A : ApproximationType K}
    (hA : A.IsAlgebraicType) (hnt : ¬ A.IsTrivial) :
    ∃ f : Polynomial K, A.IsAssocMinPoly f ∧
      ∃ n : ℕ, f.natDegree = ringExpChar 𝓀[K] ^ n := by
  obtain ⟨f, hf⟩ := ApproximationType.exists_isAssocMinPoly hA
  exact ⟨f, hf, corollary11_19_assocMinPoly hA hnt hf⟩

end Corollary1119

section ResidueCharZero

/-- Over a henselian valued field of residue characteristic zero, every algebraic approximation type
is trivial (by **Kuhlmann, Corollary 11.19**). -/
theorem isTrivial_of_isAlgebraicType_of_charZero_residueField [CharZero 𝓀[K]]
    {A : ApproximationType K} (hA : A.IsAlgebraicType) : A.IsTrivial := by
  by_contra hnt
  obtain ⟨f, hf, n, hn⟩ := corollary11_19_exists hA hnt
  have hp : ringExpChar 𝓀[K] = 1 := ringExpChar.eq 𝓀[K] 1
  have hgt : 1 < f.natDegree :=
    ApproximationType.one_lt_natDegree_of_isAssocMinPoly hA.1 hnt hf
  rw [hp, one_pow] at hn
  omega

/-- Over a henselian valued field of residue characteristic zero, every nontrivial immediate
approximation type is transcendental (by **Kuhlmann, Corollary 11.19**). -/
theorem isTranscendentalType_of_isImmediateType_of_charZero_residueField [CharZero 𝓀[K]]
    {A : ApproximationType K} (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) :
    A.IsTranscendentalType := by
  refine ⟨himm, ?_⟩
  by_contra hnot
  exact hnt (isTrivial_of_isAlgebraicType_of_charZero_residueField ⟨himm, hnot⟩)

end ResidueCharZero

section AlgebraicallyMaximal

/-- Over an algebraically maximal henselian valued field, every algebraic approximation type is
trivial. -/
theorem IsAlgebraicallyMaximal.isTrivial_of_isAlgebraicType
    (hK : IsAlgebraicallyMaximal K) {A : ApproximationType K}
    (hA : A.IsAlgebraicType) : A.IsTrivial := by
  by_contra hnt
  obtain ⟨f, hf⟩ := ApproximationType.exists_isAssocMinPoly hA
  let Ω := AlgebraicClosure K
  let : ValuativeRel Ω := absoluteValuativeRel K
  have : ValuativeExtension K Ω := absoluteValuativeExtension K
  obtain ⟨r, hrf, hrA⟩ :=
    exists_root_approxType_eq_of_not_fixesVal (Ω := Ω) hA.1 hnt hf.2.1
  let Er : IntermediateField K Ω := IntermediateField.adjoin K ({r} : Set Ω)
  let : ValuativeRel Er := ValuativeRel.comap (algebraMap Er Ω)
  have : ValuativeExtension K Er := valuativeExtension_comap_intermediateField Er
  have himm_r : IsImmediate K Er :=
    isImmediate_adjoin_of_isAssocMinPoly hA.1 hnt hf hrf hrA
  have hbot : Er = ⊥ := hK Er himm_r
  have hr_mem : r ∈ (⊥ : IntermediateField K Ω) := by
    rw [← hbot]
    exact IntermediateField.mem_adjoin_simple_self K r
  obtain ⟨c, hc⟩ := hr_mem
  have htriv : (approxType K r).IsTrivial := (approxType_isTrivial_iff r).mpr ⟨c, hc⟩
  rw [hrA] at htriv
  exact hnt htriv

/-- **Kuhlmann, Theorem 11.32** (proof step): every nontrivial immediate approximation type over
an algebraically maximal henselian valued field is transcendental. -/
theorem IsAlgebraicallyMaximal.isTranscendentalType_of_isImmediateType
    (hK : IsAlgebraicallyMaximal K) {A : ApproximationType K}
    (himm : A.IsImmediateType) (hnt : ¬ A.IsTrivial) :
    A.IsTranscendentalType := by
  refine ⟨himm, ?_⟩
  by_contra hnot
  exact hnt (hK.isTrivial_of_isAlgebraicType ⟨himm, hnot⟩)

/-- A henselian valued field is algebraically maximal if and only if every algebraic approximation
type over `K` is trivial. -/
theorem isAlgebraicallyMaximal_iff_forall_isTrivial_of_isAlgebraicType :
    IsAlgebraicallyMaximal K ↔
      ∀ A : ApproximationType K, A.IsAlgebraicType → A.IsTrivial := by
  constructor
  · intro hK A hA
    exact hK.isTrivial_of_isAlgebraicType hA
  · intro h L hL
    let Ω := AlgebraicClosure K
    let : ValuativeRel Ω := absoluteValuativeRel K
    have : ValuativeExtension K Ω := absoluteValuativeExtension K
    let : ValuativeRel L := ValuativeRel.comap (algebraMap L Ω)
    have : ValuativeExtension K L :=
      ValuativeExtension.valuativeExtension_of_intermediateField L
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    let xL : L := ⟨x, hx⟩
    have himm : (approxType K xL).IsImmediateType :=
      isImmediate_iff_forall_isImmediateType.mp hL xL
    have htriv : (approxType K xL).IsTrivial := by
      by_contra hnt
      have htr : (approxType K xL).IsTranscendentalType := by
        refine ⟨himm, ?_⟩
        by_contra hnot
        exact hnt (h (approxType K xL) ⟨himm, hnot⟩)
      exact transcendental_of_approxType_eq htr hnt rfl
        (IntermediateField.isAlgebraic_iff.mpr
          (Algebra.IsAlgebraic.isAlgebraic (R := K) (xL : Ω)))
    obtain ⟨c, hc⟩ := (approxType_isTrivial_iff xL).mp htriv
    exact ⟨c, congrArg Subtype.val hc⟩

end AlgebraicallyMaximal

end ValuativeRel
