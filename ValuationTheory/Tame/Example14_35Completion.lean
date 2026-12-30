/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35L0
public import ValuationTheory.Tame.Example14_35PurelyWildCompletion
public import ValuationTheory.Tame.CompletionHenselian
public import ValuationTheory.Tame.CompletionExtension
public import Mathlib.FieldTheory.LinearDisjoint

/-!
# Example 14.35: completion `Lᶜ` and the closing paragraph (Kuhlmann, §14.9)

Formalizes the closing paragraph of Kuhlmann's Example 14.35 (p. 379):

* General fact: the completion of a henselian valued field that equals its absolute
  ramification field (`IsPurelyWildField`) again equals its absolute ramification field
  (`isPurelyWildField_completion`).
* `L⁰ / L` is linearly disjoint from `Lᶜ / L` in any common overfield.
* By Lemma 14.21 (`HasNoIndependentArtinSchreierDefect.of_isDenseIn`), `Lᶜ` admits no
  independent Artin–Schreier defect extension.
* `Lᶜ` is henselian, has divisible value group and (when `k` is algebraically closed)
  algebraically closed residue field, and is `IsPurelyWildField`.
* The compositum `L⁰ · Lᶜ = Lᶜ(ϑ)` has degree `p` over `Lᶜ` and embeds over `Lᶜ` into
  every maximal immediate extension `M` of `Lᶜ`; hence `Lᶜ` is not separable-algebraically
  closed in any maximal immediate extension.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section CompletionExample

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_35Field k p
local notation "Kbar" => AlgebraicClosure (example14_35Field k p)

/-- The Artin–Schreier right-hand side `(η / t) ^ p = 1 / t ^ (p + 1)` as an element of
`L = example14_35MaximalField k p`. (Kuhlmann, Example 14.35) -/
noncomputable def example14_35ThetaRhsInL (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] : example14_35MaximalField k p :=
  ⟨example14_35ThetaRhs (k := k) (p := p), by
    rw [example14_35ThetaRhs_eq]
    exact (example14_35MaximalField k p).algebraMap_mem _⟩

private theorem example14_35_irreducible_artinSchreierPoly :
    Irreducible (artinSchreierPoly p (example14_35ThetaRhsInL k p)) := by
  let L := example14_35MaximalField k p; let a : L := example14_35ThetaRhsInL k p
  let ϑ : Kbar := example14_35Theta (k := k) (p := p)
  have hint : IsIntegral L ϑ := (Algebra.IsAlgebraic.isAlgebraic (R := L) ϑ).isIntegral
  have hϑ : ϑ ^ p - ϑ = algebraMap L Kbar a := example14_35Theta_artinSchreier (k := k) (p := p)
  have hmin_deg : (minpoly L ϑ).natDegree = p := (IntermediateField.adjoin.finrank hint).symm.trans
    (finrank_example14_35MaximalField_theta (k := k) (p := p))
  have hmin_eq : minpoly L ϑ = artinSchreierPoly p a := by
    have hmonic := artinSchreierPoly_monic (p := p) a
    have hroot : aeval ϑ (artinSchreierPoly p a) = 0 := by
      simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C]; rw [hϑ, sub_self]
    obtain ⟨q, hq⟩ := minpoly.dvd L ϑ hroot
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp (show q.natDegree = 0 by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [artinSchreierPoly_natDegree, natDegree_mul (minpoly.ne_zero hint)
        (fun h0 ↦ hmonic.ne_zero (by rw [hq, h0, mul_zero])), hmin_deg] at hdeg; omega)
    have hc : c = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hmonic.leadingCoeff, leadingCoeff_mul, (minpoly.monic hint).leadingCoeff, one_mul,
        leadingCoeff_C] at hlc; exact hlc.symm
    simpa [hc] using hq.symm
  exact hmin_eq ▸ minpoly.irreducible hint

private theorem example14_35_linearDisjoint_of_minpoly_map
    {F G Ω : Type*} [Field F] [Field G] [Field Ω]
    [Algebra F G] [Algebra F Ω] [Algebra G Ω] [IsScalarTower F G Ω]
    {α : Ω} (hint : IsIntegral F α)
    (hmin : minpoly G α = (minpoly F α).map (algebraMap F G)) :
    (F⟮α⟯ : IntermediateField F Ω).LinearDisjoint
      (IsScalarTower.toAlgHom F G Ω).fieldRange := by
  have hintG : IsIntegral G α := hint.tower_top
  let pbF := IntermediateField.adjoin.powerBasis hint
  let pbG := IntermediateField.adjoin.powerBasis hintG
  have hdim : pbF.dim = pbG.dim := by
    rw [IntermediateField.adjoin.powerBasis_dim, IntermediateField.adjoin.powerBasis_dim,
      hmin, Polynomial.natDegree_map_eq_of_injective (algebraMap F G).injective]
  refine IntermediateField.LinearDisjoint.of_basis_left pbF.basis ?_
  have hcomp : LinearIndependent G ((F⟮α⟯ : IntermediateField F Ω).val ∘ pbF.basis) := by
    have hli := (pbG.basis.linearIndependent.map'
      (G⟮α⟯ : IntermediateField G Ω).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr (G⟮α⟯ : IntermediateField G Ω).val.injective)).comp
      (finCongr hdim) (finCongr hdim).injective
    convert hli using 1
    ext i
    simp only [Function.comp_apply, AlgHom.coe_toLinearMap, PowerBasis.basis_eq_pow,
      map_pow, finCongr_apply, Fin.val_cast]
    rfl
  rw [linearIndependent_iff']
  intro s c hc i hi
  choose b hb using fun j ↦ AlgHom.mem_fieldRange.mp (c j).2
  have hsum :
      ∑ j ∈ s, b j • ((F⟮α⟯ : IntermediateField F Ω).val ∘ pbF.basis) j = 0 := by
    rw [← hc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Algebra.smul_def]
    exact congrArg (· * _) (hb j)
  have hbi : b i = 0 := linearIndependent_iff'.mp hcomp s b hsum i hi
  exact Subtype.ext (by rw [← hb i, hbi, map_zero]; rfl)

/-- `L⁰ / L` is linearly disjoint from `Lᶜ / L` in any common overfield `Ω`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem linearDisjoint_example14_35L0_completion
    {Ω : Type*} [Field Ω]
    [Algebra (example14_35MaximalField k p) Ω]
    (hLc : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      Algebra (Completion (example14_35MaximalField k p)) Ω)
    (hTower : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      letI := hLc
      IsScalarTower (example14_35MaximalField k p)
        (Completion (example14_35MaximalField k p)) Ω)
    {ϑΩ : Ω}
    (hϑΩ : ϑΩ ^ p - ϑΩ =
      algebraMap (example14_35MaximalField k p) Ω (example14_35ThetaRhsInL k p)) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    letI := hLc
    haveI := hTower
    ((example14_35MaximalField k p)⟮ϑΩ⟯ :
        IntermediateField (example14_35MaximalField k p) Ω).LinearDisjoint
      (IsScalarTower.toAlgHom (example14_35MaximalField k p)
        (Completion (example14_35MaximalField k p)) Ω).fieldRange := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L; let := hLc; have := hTower
  let a : L := example14_35ThetaRhsInL k p
  have : IsHenselian L := isHenselian_example14_35MaximalField (k := k) (p := p)
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have hroot : aeval ϑΩ (artinSchreierPoly p a) = 0 := by
    simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C]; rw [hϑΩ, sub_self]
  have hminL : minpoly L ϑΩ = artinSchreierPoly p a :=
    (minpoly.eq_of_irreducible_of_monic (example14_35_irreducible_artinSchreierPoly (k := k)
      (p := p)) hroot (artinSchreierPoly_monic a)).symm
  have hsep : IsSeparable L ϑΩ := by rw [IsSeparable, hminL]; exact artinSchreierPoly_separable a
  exact example14_35_linearDisjoint_of_minpoly_map hsep.isIntegral (minpoly_completion_eq_map hsep)

/-- By Lemma 14.21, `Lᶜ` admits no independent Artin–Schreier defect extension
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem hasNoIndependent_completion_example14_35MaximalField :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    haveI : IsHenselian (example14_35MaximalField k p) :=
      isHenselian_example14_35MaximalField (k := k) (p := p)
    haveI : CharP (Completion (example14_35MaximalField k p)) p :=
      haveI := charP_example14_35Field k p
      haveI : CharP (example14_35MaximalField k p) p :=
        charP_of_injective_algebraMap (algebraMap K₀ _).injective p
      charP_of_injective_algebraMap
        (algebraMap (example14_35MaximalField k p)
          (Completion (example14_35MaximalField k p))).injective p
    HasNoIndependentArtinSchreierDefect
      (Completion (example14_35MaximalField k p)) p := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have := isHenselian_example14_35MaximalField (k := k) (p := p)
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : CharP (Completion L) p :=
    charP_of_injective_algebraMap (algebraMap L (Completion L)).injective p
  exact (hasNoIndependent_example14_35MaximalField (k := k) (p := p)).of_isDenseIn
    (isDenseIn_completion L)

/-- The value group of `Lᶜ` is divisible (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valueGroup_completion_example14_35MaximalField_divisible :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    ∀ (n : ℕ), 0 < n →
      ∀ γ : (ValueGroupWithZero (Completion (example14_35MaximalField k p)))ˣ,
        ∃ δ : (ValueGroupWithZero (Completion (example14_35MaximalField k p)))ˣ,
          δ ^ n = γ := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L; intro n hn γ
  obtain ⟨a, ha⟩ := mapValueGroupWithZero_completion_surjective L γ.1
  obtain ⟨δ, hδ⟩ := valueGroup_example14_35MaximalField_divisible (k := k) (p := p) n hn
    (Units.mk0 a fun h0 ↦ γ.ne_zero (by rw [← ha, h0, map_zero]))
  exact ⟨Units.map (mapValueGroupWithZero L (Completion L)).toMonoidHom δ,
    by rw [← map_pow, hδ]; exact Units.ext ha⟩

/-- When `k` is algebraically closed, the residue field of `Lᶜ` is algebraically closed
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_completion_example14_35MaximalField [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    IsAlgClosed 𝓀[Completion (example14_35MaximalField k p)] := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have := isAlgClosed_residueField_example14_35MaximalField (k := k) (p := p)
  exact IsAlgClosed.of_ringEquiv 𝓀[L] 𝓀[Completion L] (residueFieldCompletionEquiv L)

/-- When `k` is algebraically closed, `Lᶜ` is equal to its absolute ramification field
(`IsPurelyWildField`) (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_completion_example14_35MaximalField [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    haveI : IsHenselian (example14_35MaximalField k p) :=
      isHenselian_example14_35MaximalField (k := k) (p := p)
    IsPurelyWildField (Completion (example14_35MaximalField k p)) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let := fixedIntermediateValuativeRel (K := K₀)
    (example14_35MaximalField k p)
  have := isHenselian_example14_35MaximalField (k := k) (p := p)
  exact isPurelyWildField_completion (isPurelyWildField_example14_35MaximalField (k := k) (p := p))

/-- A root `ϑc` of `X ^ p - X - (η / t) ^ p` in `AlgebraicClosure (Completion L)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35ThetaComp (k : Type u) [Field k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    AlgebraicClosure (Completion (example14_35MaximalField k p)) :=
  letI := example14_35FieldValuativeRel k p
  haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
  letI := absoluteValuativeRel (example14_35Field k p)
  letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
    (example14_35MaximalField k p)
  let Lc := Completion (example14_35MaximalField k p)
  Classical.choose <| IsAlgClosed.exists_root
    (artinSchreierPoly p (algebraMap Lc (AlgebraicClosure Lc)
      (algebraMap (example14_35MaximalField k p) Lc (example14_35ThetaRhsInL k p))))
    (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero, artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero)

/-- The compositum `L⁰ · Lᶜ = Lᶜ(ϑc)` inside `AlgebraicClosure (Completion L)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35L0Comp (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    IntermediateField (Completion (example14_35MaximalField k p))
      (AlgebraicClosure (Completion (example14_35MaximalField k p))) :=
  letI := example14_35FieldValuativeRel k p
  haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
  letI := absoluteValuativeRel (example14_35Field k p)
  letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
    (example14_35MaximalField k p)
  (Completion (example14_35MaximalField k p))⟮example14_35ThetaComp k p⟯

private theorem example14_35_thetaComp_artinSchreier :
    letI := example14_35FieldValuativeRel k p; haveI := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
    letI := fixedIntermediateValuativeRel (K := K₀) L; let Lc := Completion L
    example14_35ThetaComp k p ^ p - example14_35ThetaComp k p =
      algebraMap Lc (AlgebraicClosure Lc) (algebraMap L Lc (example14_35ThetaRhsInL k p)) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L; let Lc := Completion L
  have hroot : IsRoot (artinSchreierPoly p (algebraMap Lc (AlgebraicClosure Lc)
      (algebraMap L Lc (example14_35ThetaRhsInL k p)))) (example14_35ThetaComp k p) :=
    Classical.choose_spec (IsAlgClosed.exists_root _ (by
      rw [degree_eq_natDegree (artinSchreierPoly_monic _).ne_zero, artinSchreierPoly_natDegree]
      exact_mod_cast hp.out.ne_zero))
  exact sub_eq_zero.mp (by simpa [IsRoot.def, artinSchreierPoly] using hroot)

/-- `[L⁰ · Lᶜ : Lᶜ] = p` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem finrank_example14_35L0Comp :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    Module.finrank (Completion (example14_35MaximalField k p))
      (example14_35L0Comp k p) = p := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L; let Lc := Completion L
  have : IsHenselian L := isHenselian_example14_35MaximalField (k := k) (p := p)
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  let a : L := example14_35ThetaRhsInL k p
  have hroot :
      aeval (example14_35ThetaComp k p) ((artinSchreierPoly p a).map (algebraMap L Lc)) = 0 := by
    rw [show (artinSchreierPoly p a).map (algebraMap L Lc) =
          artinSchreierPoly p (algebraMap L Lc a) by simp [artinSchreierPoly]]
    simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C]
    rw [example14_35_thetaComp_artinSchreier, sub_self]
  have hmin : minpoly Lc (example14_35ThetaComp k p) =
      (artinSchreierPoly p a).map (algebraMap L Lc) :=
    (minpoly.eq_of_irreducible_of_monic
      (irreducible_map_completion_of_separable
        (example14_35_irreducible_artinSchreierPoly (k := k) (p := p))
        (artinSchreierPoly_separable a))
      hroot
      ((artinSchreierPoly_monic a).map (algebraMap L Lc))).symm
  change Module.finrank Lc Lc⟮example14_35ThetaComp k p⟯ = p
  rw [IntermediateField.adjoin.finrank (Algebra.IsAlgebraic.isAlgebraic (R := Lc) _).isIntegral,
    hmin, natDegree_map_completion, artinSchreierPoly_natDegree]

/-- `ϑc ∉ Lᶜ` (equivalently, `L⁰ · Lᶜ ≠ Lᶜ`). (Kuhlmann, Example 14.35) -/
theorem not_mem_completion_example14_35ThetaComp :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    example14_35ThetaComp k p ∉
      (⊥ : IntermediateField (Completion (example14_35MaximalField k p))
        (AlgebraicClosure (Completion (example14_35MaximalField k p)))) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  intro hmem
  have h1 : Module.finrank (Completion L) (example14_35L0Comp k p) = 1 :=
    IntermediateField.finrank_adjoin_simple_eq_one_iff.mpr hmem
  exact hp.out.ne_one ((finrank_example14_35L0Comp (k := k) (p := p)).symm.trans h1)

/-- When `k` is algebraically closed, `L⁰ · Lᶜ` embeds over `Lᶜ` into every maximal
immediate extension `M` of `Lᶜ` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem exists_algHom_example14_35L0Comp_of_isMaximalField [IsAlgClosed k]
    {M : Type u} [Field M] [ValuativeRel M]
    (hAlg : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      Algebra (Completion (example14_35MaximalField k p)) M)
    (hVE : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      letI := hAlg
      ValuativeExtension (Completion (example14_35MaximalField k p)) M)
    (himm : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      letI := hAlg
      haveI := hVE
      IsImmediate (Completion (example14_35MaximalField k p)) M)
    (hmax : IsMaximalField M) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    letI := hAlg
    Nonempty ((example14_35L0Comp k p) →ₐ[Completion (example14_35MaximalField k p)] M) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let := fixedIntermediateValuativeRel (K := K₀)
    (example14_35MaximalField k p); let := hAlg; have := hVE
  have : IsAlgClosed M := isAlgClosed_of_isImmediate_of_isMaximalField
    (valueGroup_completion_example14_35MaximalField_divisible (k := k) (p := p))
    (isAlgClosed_residueField_completion_example14_35MaximalField (k := k) (p := p)) himm hmax
  exact ⟨IsAlgClosed.lift⟩

private theorem example14_35_not_separablyClosed_of_artinSchreier_hom
    {F E M : Type u} [Field F] [Field E] [Field M] [Algebra F E] [Algebra F M]
    {p : ℕ} [Fact p.Prime] [CharP F p] {a : F} {α : E}
    (hα : α ^ p - α = algebraMap F E a)
    (hnotmem : α ∉ (⊥ : IntermediateField F E))
    (f : F⟮α⟯ →ₐ[F] M) :
    ∃ x : M, IsSeparable F x ∧ x ∉ Set.range (algebraMap F M) := by
  let α' : F⟮α⟯ := ⟨α, mem_adjoin_simple_self F α⟩
  have hα' : α' ^ p - α' = algebraMap F F⟮α⟯ a := Subtype.ext hα
  have hroot : aeval (f α') (artinSchreierPoly p a) = 0 := by
    simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C]
    rw [← map_pow, ← map_sub, hα', f.commutes, sub_self]
  refine ⟨f α', (artinSchreierPoly_separable (p := p) a).of_dvd (minpoly.dvd F (f α') hroot),
    fun ⟨c, hc⟩ ↦ hnotmem <| mem_bot.mpr ⟨c, ?_⟩⟩
  exact congrArg Subtype.val <| f.injective
    (show f (algebraMap F F⟮α⟯ c) = f α' by rw [f.commutes, hc])

/-- When `k` is algebraically closed, `Lᶜ` is not separable-algebraically closed in any
of its maximal immediate extensions `M` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_separablyClosed_in_maximalImmediate_completion_example14_35 [IsAlgClosed k]
    {M : Type u} [Field M] [ValuativeRel M]
    (hAlg : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      Algebra (Completion (example14_35MaximalField k p)) M)
    (hVE : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      letI := hAlg
      ValuativeExtension (Completion (example14_35MaximalField k p)) M)
    (himm : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      letI := hAlg
      haveI := hVE
      IsImmediate (Completion (example14_35MaximalField k p)) M)
    (hmax : IsMaximalField M) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian (example14_35Field k p) := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel (example14_35Field k p)
    letI := fixedIntermediateValuativeRel (K := example14_35Field k p)
      (example14_35MaximalField k p)
    letI := hAlg
    ∃ x : M, IsSeparable (Completion (example14_35MaximalField k p)) x ∧
      x ∉ Set.range (algebraMap (Completion (example14_35MaximalField k p)) M) := by
  let := example14_35FieldValuativeRel k p; have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀; let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L; let := hAlg; have := hVE
  let Lc := Completion L; have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : CharP Lc p := charP_of_injective_algebraMap (algebraMap L Lc).injective p
  obtain ⟨f⟩ := exists_algHom_example14_35L0Comp_of_isMaximalField hAlg hVE himm hmax
  exact example14_35_not_separablyClosed_of_artinSchreier_hom
    (example14_35_thetaComp_artinSchreier (k := k) (p := p))
    (not_mem_completion_example14_35ThetaComp (k := k) (p := p)) f

end CompletionExample

end ValuativeRel
