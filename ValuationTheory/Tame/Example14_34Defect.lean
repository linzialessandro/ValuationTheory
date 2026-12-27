/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.ArtinSchreier
public import ValuationTheory.Tame.Diameter
public import ValuationTheory.Tame.IsImmediateTrans
public import ValuationTheory.Ramification.InertiaField
public import ValuationTheory.Tame.RelativePthRoot
public import Mathlib.Order.Zorn

/-!
# Artin–Schreier defect for a fixed valuation (Kuhlmann, §14.3)

Kuhlmann's classification of Artin–Schreier defect extensions in §14.3 does not
assume that the base field is henselian: one fixes an extension of the valuation
to an algebraic closure. The library predicates `IsDependentArtinSchreierDefect`,
`IsIndependentArtinSchreierDefect` and `HasNoIndependentArtinSchreierDefect`
require `[IsHenselian K]` because they use the unique extension
`absoluteValuativeRel`. This file records the same notions for a chosen
valuation on `AlgebraicClosure K`, without changing those definitions.

These predicates are the ones used for Example 14.34, whose base field is not
henselian. The printed citations Corollary 15.27, Lemma 15.29 and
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

/-- Restrict a chosen valuation on `K̃` to an intermediate field. -/
@[instance_reducible]
noncomputable def fixedIntermediateValuativeRel (L : IntermediateField K K̃) :
    ValuativeRel L :=
  ValuativeRel.comap (algebraMap L K̃)

/-- An intermediate field of `K̃ / K` is immediate over `K` for the chosen
valuation on `K̃` (Kuhlmann, §6.1 and §14.3). -/
def IsImmediateInFixed (L : IntermediateField K K̃) : Prop :=
  letI := fixedIntermediateValuativeRel (K := K) L
  haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
  IsImmediate K L

/-- Distance of `a` to an intermediate field `M`, as a lower set of multiplicative
lower bounds of `{ v(a - b) | b ∈ M }` (Kuhlmann, §13.3). -/
def distanceOver (M : IntermediateField K K̃) (a : K̃) :
    LowerSet (ValueGroupWithZero K̃) where
  carrier := {γ | ∀ b : M, γ ≤ valuation K̃ (a - b.1)}
  lower' _ _ hle h b := hle.trans (h b)

omit [ValuativeRel K] [ValuativeExtension K K̃] [Fact p.Prime] [CharP K p] in
theorem mem_distanceOver_iff {M : IntermediateField K K̃} {a : K̃}
    {γ : ValueGroupWithZero K̃} :
    γ ∈ distanceOver M a ↔ ∀ b : M, γ ≤ valuation K̃ (a - b.1) :=
  Iff.rfl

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
theorem distanceOver_bot_eq_distance (a : K̃) :
    distanceOver (⊥ : IntermediateField K K̃) a = distance (K := K) a := by
  ext γ
  constructor
  · intro h b
    exact h ⟨algebraMap K K̃ b, IntermediateField.mem_bot.mpr ⟨b, rfl⟩⟩
  · intro h b
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp b.2
    simpa [hc] using h c

omit [ValuativeRel K] [ValuativeExtension K K̃] [Fact p.Prime] [CharP K p] in
theorem approxEquivOver_bot_iff {ϑ η : K̃} :
    ApproxEquivOver (⊥ : IntermediateField K K̃) ϑ η ↔ ApproxEquiv ϑ η := by
  constructor
  · intro h
    refine ⟨?_, fun c ↦ h.2 ⟨algebraMap K K̃ c,
      IntermediateField.mem_bot.mpr ⟨c, rfl⟩⟩⟩
    have hmem : valuation K̃ (ϑ - η) ∈ distanceOver (⊥ : IntermediateField K K̃) ϑ :=
      h.1
    rwa [distanceOver_bot_eq_distance] at hmem
  · intro h
    refine ⟨?_, fun c ↦ ?_⟩
    · have hmem : valuation K̃ (ϑ - η) ∈ distance (K := K) ϑ := h.1
      simpa [distanceOver_bot_eq_distance] using hmem
    · obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp c.2
      simpa [hb] using h.2 b

/-- If `K(η) / K` is immediate and `η ∉ K`, the values `v(η - c)` have no
multiplicative least element (Kuhlmann, §14.3). Henselianity is not used. -/
theorem no_least_valuation_sub_of_isImmediateFixed {η : K̃}
    (hmem : η ∉ (⊥ : IntermediateField K K̃))
    (himm : IsImmediateInFixed (K := K) K⟮η⟯) :
    ∀ c : K, ∃ c₁ : K,
      valuation K̃ (η - algebraMap K K̃ c₁) <
        valuation K̃ (η - algebraMap K K̃ c) := by
  let := fixedIntermediateValuativeRel (K := K) K⟮η⟯
  have := valuativeExtension_of_intermediateField (K := K) (L := K̃) K⟮η⟯
  have := ValuativeExtension.of_comap K⟮η⟯ K̃
  intro c
  let x : K⟮η⟯ := ⟨η, mem_adjoin_simple_self K η⟩ - algebraMap K K⟮η⟯ c
  have hx0 : x ≠ 0 :=
    fun h0 ↦ hmem <| mem_bot.mpr ⟨c, (sub_eq_zero.mp (congrArg Subtype.val h0)).symm⟩
  obtain ⟨γ, hγ⟩ := himm.1 (valuation K⟮η⟯ x)
  obtain ⟨d, rfl⟩ := valuation_surjective (K := K) γ
  rw [mapValueGroupWithZero_valuation] at hγ
  let u : K⟮η⟯ := x / algebraMap K K⟮η⟯ d
  let uO : 𝒪[K⟮η⟯] := ⟨u, mem_integer_iff_valuation_le_one.mpr
    (by rw [map_div₀, hγ, div_self ((Valuation.ne_zero_iff _).mpr hx0)])⟩
  obtain ⟨y, hy⟩ := himm.2 (IsLocalRing.residue 𝒪[K⟮η⟯] uO)
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨c + d * r.1, ?_⟩
  have hd0 : algebraMap K K⟮η⟯ d ≠ 0 :=
    fun h0 ↦ hx0 <| (Valuation.zero_iff (valuation K⟮η⟯)).mp (by
      rw [← hγ, h0, map_zero])
  have hsub : (⟨η, mem_adjoin_simple_self K η⟩ : K⟮η⟯) -
      algebraMap K K⟮η⟯ (c + d * r.1) =
      algebraMap K K⟮η⟯ d * (u - algebraMap K K⟮η⟯ r.1) := by
    simp only [u, x, map_add, map_mul, mul_sub, mul_div_cancel₀ _ hd0]; ring
  have hlt : valuation K⟮η⟯
      (⟨η, mem_adjoin_simple_self K η⟩ - algebraMap K K⟮η⟯ (c + d * r.1)) <
        valuation K⟮η⟯ x := by
    rw [hsub, map_mul, hγ]
    simpa [mul_one] using mul_lt_mul_of_pos_left
      ((mem_maximalIdeal_iff_valuation_lt_one
        (uO - algebraMap 𝒪[K] 𝒪[K⟮η⟯] r)).mp
        ((IsLocalRing.residue_eq_zero_iff _).mp (by
          rw [map_sub, ← IsLocalRing.ResidueField.map_residue]
          exact sub_eq_zero.mpr hy.symm)))
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx0))
  simpa [mapValueGroupWithZero_valuation, x] using
    mapValueGroupWithZero_strictMono (A := K⟮η⟯) (B := K̃) hlt

end FixedValuation

end ValuativeRel
