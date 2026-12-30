/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreier
public import ValuationTheory.Tame.Diameter
public import ValuationTheory.Tame.IsImmediateTrans

/-!
# Artin–Schreier defect for a fixed valuation (Kuhlmann, §14.3)

Kuhlmann's classification of Artin–Schreier defect extensions in §14.3 does not
assume that the base field is henselian: one fixes an extension of the valuation
to an algebraic closure. The library predicates `IsDependentArtinSchreierDefect`,
`IsIndependentArtinSchreierDefect` and `HasNoIndependentArtinSchreierDefect`
require `[IsHenselian K]` because they use the unique extension
`absoluteValuativeRel`. This file records the same notions for a chosen
valuation on `AlgebraicClosure K`, without changing those definitions.

These predicates are the ones used for Example 14.34, so that the argument
does not assume henselianity of the base field. The printed citations
Corollary 15.27, Lemma 15.29 and
Corollary 15.23 are the §14.3–14.4 results Proposition 14.17, Lemma 14.28 and
Corollary 14.16.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.3
  (dependent and independent Artin–Schreier defect extensions, Proposition 14.18)
  and §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section FixedValuation

variable {K : Type u} [Field K] [ValuativeRel K]
  [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

/-- Restrict a chosen valuation on `K̃` to an intermediate field. (Kuhlmann, Example 14.34) -/
@[instance_reducible]
noncomputable def fixedIntermediateValuativeRel (L : IntermediateField K K̃) :
    ValuativeRel L :=
  ValuativeRel.comap (algebraMap L K̃)

/-- An intermediate field of `K̃ / K` is immediate over `K` for the chosen
valuation on `K̃` (Kuhlmann, §6.1 and §14.3). -/
def IsImmediateInFixed (L : IntermediateField K K̃) : Prop :=
  letI := fixedIntermediateValuativeRel (K := K) L
  have : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  IsImmediate K L

/-- `M(η) / M` is immediate for the chosen valuation on `K̃`
(Kuhlmann, §6.1 and §14.3). -/
def IsImmediateAdjoinFixed (M : IntermediateField K K̃) (η : K̃) : Prop :=
  letI := fixedIntermediateValuativeRel (K := K) M
  let N : IntermediateField M K̃ := M⟮η⟯
  letI := ValuativeRel.comap (algebraMap N K̃)
  have : ValuativeExtension M K̃ :=
    ValuativeExtension.of_comap M K̃
  have : ValuativeExtension M N :=
    valuativeExtension_of_intermediateField N
  IsImmediate M N

omit [ValuativeRel K] [ValuativeExtension K K̃] in
/-- Immediacy of a simple adjunction is invariant under equality of the
generated intermediate fields. (Kuhlmann, Example 14.34) -/
theorem isImmediateAdjoinFixed_of_adjoin_eq
    {M : IntermediateField K K̃} {η η' : K̃}
    (h : (M⟮η⟯ : IntermediateField M K̃) = M⟮η'⟯)
    (himm : IsImmediateAdjoinFixed (K := K) M η') :
    IsImmediateAdjoinFixed (K := K) M η := by
  let := fixedIntermediateValuativeRel (K := K) M
  let N : IntermediateField M K̃ := M⟮η⟯
  let N' : IntermediateField M K̃ := M⟮η'⟯
  let vN : ValuativeRel N := ValuativeRel.comap (algebraMap N K̃)
  let vN' : ValuativeRel N' := ValuativeRel.comap (algebraMap N' K̃)
  let := vN
  let := vN'
  have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
  have : ValuativeExtension M N :=
    valuativeExtension_of_intermediateField (K := M) (L := K̃) N
  have : ValuativeExtension M N' :=
    valuativeExtension_of_intermediateField (K := M) (L := K̃) N'
  let φ : N ≃ₐ[M] N' := IntermediateField.equivOfEq h
  have hcomap : ValuativeRel.comap φ.toRingHom = vN := by
    refine ValuativeRel.ext (funext₂ fun x y ↦ propext ?_)
    rw [ValuativeRel.comap_vle_iff]
    have hx : ((φ.toRingHom x : N') : K̃) = (x : K̃) :=
      congrArg Subtype.val (IntermediateField.equivOfEq_apply h x)
    have hy : ((φ.toRingHom y : N') : K̃) = (y : K̃) :=
      congrArg Subtype.val (IntermediateField.equivOfEq_apply h y)
    have hvN (a b : N) : a ≤ᵥ b ↔ (a : K̃) ≤ᵥ (b : K̃) :=
      ValuativeRel.comap_vle_iff (algebraMap N K̃)
    have hvN' (a b : N') : a ≤ᵥ b ↔ (a : K̃) ≤ᵥ (b : K̃) :=
      ValuativeRel.comap_vle_iff (algebraMap N' K̃)
    rw [hvN' (φ.toRingHom x) (φ.toRingHom y), hvN x y]
    rw [hx, hy]
  have hN' : IsImmediate M N' := himm
  obtain ⟨he, hf⟩ :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
      (K := M) (L := N')).mp hN'
  refine (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    (K := M) (L := N)).mpr ⟨?_, ?_⟩
  · exact (ramificationIdx_eq_of_algEquiv (K := M) φ hcomap).trans he
  · exact (inertiaDeg_eq_of_algEquiv (K := M) φ hcomap).trans hf

/-- Distance of `a` to an intermediate field `M`, as a lower set of multiplicative
lower bounds of `{ v(a - b) | b ∈ M }` (Kuhlmann, §13.3). -/
def distanceOver (M : IntermediateField K K̃) (a : K̃) :
    LowerSet (ValueGroupWithZero K̃) where
  carrier := {γ | ∀ b : M, γ ≤ valuation K̃ (a - b.1)}
  lower' _ _ hle h b := hle.trans (h b)

/-- Approximation equivalence `ϑ ~_M η` relative to an intermediate field `M`
(Kuhlmann, §14.3). -/
def ApproxEquivOver (M : IntermediateField K K̃) (ϑ η : K̃) : Prop :=
  valuation K̃ (ϑ - η) ∈ distanceOver M ϑ ∧
    ∀ c : M, valuation K̃ (ϑ - η) < valuation K̃ (ϑ - c.1)

/-- A dependent Artin–Schreier defect generator for a fixed valuation on `K̃`
(Kuhlmann, §14.3, (14.5)): some immediate purely inseparable degree-`p`
extension `K(η) / K` satisfies `ϑ ~_K η`. Henselianity is not assumed. -/
def IsDependentArtinSchreierDefectFixed (p : ℕ) (ϑ : K̃) : Prop :=
  ∃ η : K̃, η ∉ (⊥ : IntermediateField K K̃) ∧
    η ^ p ∈ Set.range (algebraMap K K̃) ∧
    IsImmediateInFixed (K := K) K⟮η⟯ ∧ ApproxEquiv ϑ η

/-- An independent Artin–Schreier defect generator for a fixed valuation: not
dependent (Kuhlmann, §14.3). -/
def IsIndependentArtinSchreierDefectFixed (p : ℕ) (ϑ : K̃) : Prop :=
  ¬ IsDependentArtinSchreierDefectFixed p ϑ

/-- A dependent Artin–Schreier defect generator over an intermediate field `M`
for the chosen valuation on `K̃` (Kuhlmann, §14.3, (14.5)). -/
def IsDependentArtinSchreierDefectFixedOver
    (p : ℕ) (M : IntermediateField K K̃) (ϑ : K̃) : Prop :=
  ∃ η : K̃, η ∉ M ∧ η ^ p ∈ M ∧
    IsImmediateAdjoinFixed (K := K) M η ∧ ApproxEquivOver M ϑ η

/-- An independent Artin–Schreier defect generator over `M`: not dependent
(Kuhlmann, §14.3). -/
def IsIndependentArtinSchreierDefectFixedOver
    (p : ℕ) (M : IntermediateField K K̃) (ϑ : K̃) : Prop :=
  ¬ IsDependentArtinSchreierDefectFixedOver (K := K) p M ϑ

/-- `(M, v)` admits no independent Artin–Schreier defect extension for the
chosen valuation on `K̃` (Kuhlmann, §14.5 and §14.9, Example 14.34). -/
def HasNoIndependentArtinSchreierDefectFixedOver
    (p : ℕ) (M : IntermediateField K K̃) : Prop :=
  ∀ (a : M) (ϑ : K̃),
    ϑ ^ p - ϑ = algebraMap M K̃ a →
    ϑ ∉ M →
    IsImmediateAdjoinFixed (K := K) M ϑ →
    ¬ IsIndependentArtinSchreierDefectFixedOver (K := K) p M ϑ

/-- The valued field `(K, v)`, with the chosen extension of `v` to `K̃`, admits
no independent Artin–Schreier defect extension (Kuhlmann, §14.5 and §14.9,
Example 14.34). -/
def HasNoIndependentArtinSchreierDefectFixed
    (K : Type u) [Field K] [ValuativeRel K]
    [ValuativeRel (AlgebraicClosure K)]
    [ValuativeExtension K (AlgebraicClosure K)]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  ∀ (a : K) (ϑ : AlgebraicClosure K),
    ϑ ^ p - ϑ = algebraMap K (AlgebraicClosure K) a →
    ϑ ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) →
    IsImmediateInFixed (K := K) K⟮ϑ⟯ →
    ¬ IsIndependentArtinSchreierDefectFixed p ϑ

omit [ValuativeRel K] [ValuativeExtension K K̃] [Fact p.Prime] [CharP K p] in

/-- Kuhlmann, Example 14.34. -/
theorem distanceOver_bot_eq_distance (a : K̃) :
    distanceOver (⊥ : IntermediateField K K̃) a = distance (K := K) a := by
  ext γ
  constructor
  · intro h b
    exact h ⟨algebraMap K K̃ b, IntermediateField.mem_bot.mpr ⟨b, rfl⟩⟩
  · intro h b
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp b.2
    simpa [hc] using h c

end FixedValuation

end ValuativeRel
