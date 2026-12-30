/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35Maximal
public import ValuationTheory.Tame.Example14_34ThetaDefect

/-!
# Example 14.35: `L⁰ = L(ϑ)` and containment in maximal immediate extensions (Kuhlmann, §14.9)

Over the maximal field `L = example14_35MaximalField k p`, we define `L⁰ = L(ϑ)`
where `ϑ ^ p - ϑ = (η / t) ^ p`. We show:

* `L⁰` is henselian, has divisible value group, and (when `k` is algebraically closed)
  has algebraically closed residue field and is `IsPurelyWildField`.
* `L⁰ / L` is a separable immediate dependent Artin–Schreier defect extension of degree `p`
  and defect `p`.
* Every maximal immediate extension `M` of `L` is algebraically closed, admits an
  `L`-algebra embedding `L⁰ →ₐ[L] M`, and contains a separable algebraic element over `L`
  outside `L` (so `L` is not separable-algebraically closed in any maximal immediate extension).

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section L0Field

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_35Field k p
local notation "Kbar" => AlgebraicClosure (example14_35Field k p)

/-- The extension `L⁰ = L(ϑ)` as an intermediate field of `Kbar / K₀`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
noncomputable def example14_35L0 (k : Type u) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    IntermediateField (example14_35Field k p) (AlgebraicClosure (example14_35Field k p)) :=
  example14_35Adjoin (example14_35MaximalField k p) (example14_35Theta (k := k) (p := p))

/-- `L ≤ L⁰`. (Kuhlmann, Example 14.35) -/
theorem le_example14_35L0 :
    example14_35MaximalField k p ≤ example14_35L0 k p :=
  fun _ hx ↦ ((example14_35MaximalField k p)⟮example14_35Theta (k := k) (p := p)⟯ :
    IntermediateField (example14_35MaximalField k p) Kbar).algebraMap_mem ⟨_, hx⟩

/-- `ϑ ∈ L⁰`. (Kuhlmann, Example 14.35) -/
theorem mem_example14_35L0_theta :
    example14_35Theta (k := k) (p := p) ∈ example14_35L0 k p :=
  mem_adjoin_simple_self (example14_35MaximalField k p) _

/-- `L⁰` is henselian (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isHenselian_example14_35L0 :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35L0 k p)
    IsHenselian (example14_35L0 k p) :=
  isHenselian_intermediate_example14_35 (k := k) (p := p) (example14_35L0 k p)

/-- The value group of `L⁰` is divisible (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem valueGroup_example14_35L0_divisible :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35L0 k p)
    ∀ (n : ℕ), 0 < n → ∀ γ : (ValueGroupWithZero (example14_35L0 k p))ˣ,
      ∃ δ : (ValueGroupWithZero (example14_35L0 k p))ˣ, δ ^ n = γ :=
  valueGroup_intermediate_example14_35_divisible (k := k) (p := p) (example14_35L0 k p)

/-- When `k` is algebraically closed, the residue field of `L⁰` is algebraically closed
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_residueField_example14_35L0 [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35L0 k p)
    IsAlgClosed 𝓀[example14_35L0 k p] :=
  isAlgClosed_residueField_intermediate_example14_35 (k := k) (p := p) (example14_35L0 k p)

/-- When `k` is algebraically closed, `L⁰` is equal to its absolute ramification field
(`IsPurelyWildField`) (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isPurelyWildField_example14_35L0 [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35L0 k p)
    haveI : IsHenselian (example14_35L0 k p) := isHenselian_example14_35L0 (k := k) (p := p)
    IsPurelyWildField (example14_35L0 k p) :=
  isPurelyWildField_intermediate_example14_35 (k := k) (p := p) (example14_35L0 k p)

private theorem example14_35_one_lt_valuation_inv_X :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    1 < valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  rw [← mapValueGroupWithZero_valuation (A := K₀),
    ← map_one (mapValueGroupWithZero K₀ Kbar),
    ← (valuation_example14_35SeqInField_pow k p 0).2]
  exact mapValueGroupWithZero_strictMono
    (one_lt_pow₀ (valuation_example14_35SeqInField_pow k p 0).1 (pow_ne_zero _ hp.out.ne_zero))

private theorem example14_35_thetaRhs_mem_maximalField :
    example14_35ThetaRhs (k := k) (p := p) ∈ example14_35MaximalField k p := by
  rw [example14_35ThetaRhs_eq]
  exact (example14_35MaximalField k p).algebraMap_mem _

private theorem example14_35_not_mem_maximalField_eta_div_X :
    example14_35Eta k p /
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ∉
      example14_35MaximalField k p := by
  intro h
  have ht0 : algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  refine not_mem_example14_35MaximalField_eta (k := k) (p := p) ?_
  rw [← div_mul_cancel₀ (example14_35Eta k p) ht0]
  exact mul_mem h ((example14_35MaximalField k p).algebraMap_mem _)

private theorem example14_35_adjoin_eta_div_X_eq_adjoin_eta :
    ((example14_35MaximalField k p)⟮
        example14_35Eta k p /
          algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)⟯ :
        IntermediateField (example14_35MaximalField k p) Kbar) =
      (example14_35MaximalField k p)⟮example14_35Eta k p⟯ := by
  let L := example14_35MaximalField k p
  let t : Kbar := algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)
  have ht : t ∈ L := L.algebraMap_mem _
  have ht0 : t ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  apply le_antisymm
  · refine adjoin_simple_le_iff.mpr ?_
    exact div_mem (mem_adjoin_simple_self L _)
      ((L⟮example14_35Eta k p⟯ : IntermediateField L Kbar).algebraMap_mem ⟨t, ht⟩)
  · refine adjoin_simple_le_iff.mpr ?_
    have hmem : example14_35Eta k p / t * t ∈
        (L⟮example14_35Eta k p / t⟯ : IntermediateField L Kbar) :=
      mul_mem (mem_adjoin_simple_self L (example14_35Eta k p / t))
        ((L⟮example14_35Eta k p / t⟯ : IntermediateField L Kbar).algebraMap_mem ⟨t, ht⟩)
    rwa [div_mul_cancel₀ _ ht0] at hmem

/-- For every `b ∈ L`, `v(1 / t) < v(ϑ - b)` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem inv_X_lt_valuation_sub_example14_35MaximalField_theta
    (b : example14_35MaximalField k p) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    valuation Kbar
        (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
      valuation Kbar (example14_35Theta (k := k) (p := p) - b.1) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  let t : Kbar := algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)
  have ht0 : t ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr RatFunc.X_ne_zero)
  let tb : example14_35MaximalField k p :=
    ⟨t * b.1, mul_mem ((example14_35MaximalField k p).algebraMap_mem _) b.2⟩
  have hmul :
      example14_35Eta k p / t - b.1 =
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
          (example14_35Eta k p - tb.1) := by
    change example14_35Eta k p / t - b.1 =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) *
        (example14_35Eta k p - t * b.1)
    have hinv : algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹) = t⁻¹ := by
      rw [map_inv₀, map_inv₀]
    rw [hinv, mul_sub, ← div_eq_inv_mul, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  have hright :
      valuation Kbar (algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X⁻¹)) <
        valuation Kbar (example14_35Eta k p / t - b.1) := by
    rw [hmul, map_mul]
    have hη := (example14_35MaximalField_admissible (k := k) (p := p)).2 tb
    have hu := example14_35_one_lt_valuation_inv_X (k := k) (p := p)
    simpa [mul_one] using mul_lt_mul_of_pos_left hη (lt_trans zero_lt_one hu)
  have hlt := valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)
  have hsplit : example14_35Theta (k := k) (p := p) - b.1 =
      (example14_35Theta (k := k) (p := p) - example14_35Eta k p / t) +
        (example14_35Eta k p / t - b.1) := by
    ring
  rw [hsplit, Valuation.map_add_eq_of_lt_right (valuation Kbar) (hlt.trans hright)]
  exact hright

/-- `ϑ ∉ L` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_mem_example14_35MaximalField_theta :
    example14_35Theta (k := k) (p := p) ∉ example14_35MaximalField k p := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  intro h
  have hlt := inv_X_lt_valuation_sub_example14_35MaximalField_theta (k := k) (p := p) ⟨_, h⟩
  rw [sub_self, map_zero] at hlt
  exact not_lt_of_ge zero_le hlt

/-- `ϑ ~_L η / t` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem approxEquivOver_example14_35MaximalField_theta :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    ApproxEquivOver (example14_35MaximalField k p)
      (example14_35Theta (k := k) (p := p))
      (example14_35Eta k p /
        algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · exact (valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)).le.trans
      (inv_X_lt_valuation_sub_example14_35MaximalField_theta b).le
  · exact (valuation_theta_sub_eta_div_X_lt_inv_X_example14_35 (k := k) (p := p)).trans
      (inv_X_lt_valuation_sub_example14_35MaximalField_theta b)

/-- When `k` is algebraically closed, `L(η) / L` is immediate
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isImmediateAdjoinFixed_example14_35MaximalField_eta [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    IsImmediateAdjoinFixed (K := K₀)
      (example14_35MaximalField k p) (example14_35Eta k p) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  have := charP_example14_35Field k p
  let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L Kbar
  let N : IntermediateField L Kbar := L⟮example14_35Eta k p⟯
  let := ValuativeRel.comap (algebraMap N Kbar)
  have : ValuativeExtension L N :=
    valuativeExtension_of_intermediateField (K := L) (L := Kbar) N
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := L) (example14_35Eta k p)).isIntegral
  have hdiv := valueGroup_example14_35MaximalField_divisible (k := k) (p := p)
  have := isAlgClosed_residueField_example14_35MaximalField (k := k) (p := p)
  have hpi := isPurelyInseparable_example14_35MaximalField_eta (k := k) (p := p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : ExpChar L p := .prime hp.out
  change IsImmediate L N
  refine ⟨fun γ ↦ if hγ0 : γ = 0 then ⟨0, by simp [hγ0]⟩ else by
    obtain ⟨x, rfl⟩ := valuation_surjective (K := N) γ
    obtain ⟨n, c, hc⟩ := (isPurelyInseparable_iff_pow_mem L p).mp hpi x
    have hxp : x ^ p ^ n = algebraMap L N c := hc.symm
    have hc0 : valuation L c ≠ 0 := fun h0 ↦
      pow_ne_zero (p ^ n) hγ0 (by
        rw [← map_pow, hxp, ← mapValueGroupWithZero_valuation (A := L) (B := N), h0, map_zero])
    obtain ⟨δ, hδ⟩ := hdiv (p ^ n) (pow_pos hp.out.pos n) (Units.mk0 (valuation L c) hc0)
    refine ⟨δ.1, (pow_left_inj₀ zero_le zero_le (pow_ne_zero n hp.out.ne_zero)).mp ?_⟩
    rw [← map_pow, show δ.1 ^ p ^ n = valuation L c from congrArg Units.val hδ,
      mapValueGroupWithZero_valuation, ← hxp, map_pow], fun y ↦ by
    have : Module.Finite 𝓀[L] 𝓀[N] := finite_residueField_extension (K := L) (L := N)
    have : Algebra.IsAlgebraic 𝓀[L] 𝓀[N] := Algebra.IsAlgebraic.of_finite 𝓀[L] 𝓀[N]
    exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := 𝓀[L]) (K := 𝓀[N])).2 y⟩

/-- When `k` is algebraically closed, `ϑ` generates a dependent Artin–Schreier defect
extension over `L` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isDependent_example14_35MaximalField_theta [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    IsDependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_35MaximalField k p) (example14_35Theta (k := k) (p := p)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  refine ⟨example14_35Eta k p /
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X),
    example14_35_not_mem_maximalField_eta_div_X,
    example14_35_thetaRhs_mem_maximalField (k := k) (p := p), ?_,
    approxEquivOver_example14_35MaximalField_theta⟩
  exact isImmediateAdjoinFixed_of_adjoin_eq
    example14_35_adjoin_eta_div_X_eq_adjoin_eta
    (isImmediateAdjoinFixed_example14_35MaximalField_eta (k := k) (p := p))

/-- `[L(ϑ) : L] = p` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem finrank_example14_35MaximalField_theta :
    Module.finrank (example14_35MaximalField k p)
      ((example14_35MaximalField k p)⟮example14_35Theta (k := k) (p := p)⟯ :
        IntermediateField (example14_35MaximalField k p) Kbar) = p := by
  let L := example14_35MaximalField k p
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  let a : L := ⟨example14_35ThetaRhs (k := k) (p := p),
    example14_35_thetaRhs_mem_maximalField (k := k) (p := p)⟩
  have hϑ : example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p) =
      algebraMap L Kbar a :=
    example14_35Theta_artinSchreier (k := k) (p := p)
  have hmem : example14_35Theta (k := k) (p := p) ∉ (⊥ : IntermediateField L Kbar) := by
    intro h
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp h
    exact not_mem_example14_35MaximalField_theta (by rw [← hb]; exact b.2)
  exact (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1

/-- When `k` is algebraically closed, `L(ϑ) / L` is immediate
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isImmediateAdjoinFixed_example14_35MaximalField_theta [IsAlgClosed k] :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    IsImmediateAdjoinFixed (K := K₀) (example14_35MaximalField k p)
      (example14_35Theta (k := k) (p := p)) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := absoluteValuativeExtension K₀
  have := charP_example14_35Field k p
  let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L Kbar
  let N : IntermediateField L Kbar := L⟮example14_35Theta (k := k) (p := p)⟯
  let := ValuativeRel.comap (algebraMap N Kbar)
  have : ValuativeExtension L N :=
    valuativeExtension_of_intermediateField (K := L) (L := Kbar) N
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic
        (R := L) (example14_35Theta (k := k) (p := p))).isIntegral
  have : IsHenselian L := isHenselian_example14_35MaximalField (k := k) (p := p)
  have : IsAlgClosed 𝓀[L] := isAlgClosed_residueField_example14_35MaximalField (k := k) (p := p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  change IsImmediate L N
  exact example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := L) (E := N) (p := p)
    (finrank_example14_35MaximalField_theta (k := k) (p := p))
    (valueGroup_example14_35MaximalField_divisible (k := k) (p := p) p hp.out.pos)

/-- When `k` is algebraically closed, `defect L⟮ϑL⟯ v = p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem defect_example14_35MaximalField_theta [IsAlgClosed k]
    (v : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      extensions (example14_35MaximalField k p)
        (IntermediateField.adjoin (example14_35MaximalField k p)
          {(intermediateAlgClosureEquiv (K := K₀) (example14_35MaximalField k p)).symm
            (example14_35Theta (k := k) (p := p))})) :
    letI := example14_35FieldValuativeRel k p
    haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
    letI := absoluteValuativeRel K₀
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
    defect (IntermediateField.adjoin (example14_35MaximalField k p)
      {(intermediateAlgClosureEquiv (K := K₀) (example14_35MaximalField k p)).symm
        (example14_35Theta (k := k) (p := p))}) v = (p : ℚ) := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  have := charP_example14_35Field k p
  let L := example14_35MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  let ϑL : AlgebraicClosure L :=
    (intermediateAlgClosureEquiv (K := K₀) L).symm (example14_35Theta (k := k) (p := p))
  let N : IntermediateField L (AlgebraicClosure L) := L⟮ϑL⟯
  let := v.1
  have : ValuativeExtension L N := v.2
  have : IsHenselian L := isHenselian_example14_35MaximalField (k := k) (p := p)
  have : IsAlgClosed 𝓀[L] := isAlgClosed_residueField_example14_35MaximalField (k := k) (p := p)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := L) ϑL).isIntegral
  let a : L := ⟨example14_35ThetaRhs (k := k) (p := p),
    example14_35_thetaRhs_mem_maximalField (k := k) (p := p)⟩
  have hϑ : example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p) =
      algebraMap L Kbar a :=
    example14_35Theta_artinSchreier (k := k) (p := p)
  have hϑL : ϑL ^ p - ϑL = algebraMap L (AlgebraicClosure L) a :=
    artinSchreier_symm_algClosureEquiv (K := K₀) L hϑ
  have hmemL : ϑL ∉ (⊥ : IntermediateField L (AlgebraicClosure L)) := fun h ↦
    not_mem_example14_35MaximalField_theta (by
      have := (mem_bot_algClosureEquiv_iff (K := K₀) L).mp h
      rwa [(intermediateAlgClosureEquiv (K := K₀) L).apply_symm_apply] at this)
  have hdeg : Module.finrank L N = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier hϑL hmemL).1
  have himm : IsImmediate L N :=
    example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := L) (E := N) (p := p)
      hdeg (valueGroup_example14_35MaximalField_divisible (k := k) (p := p) p hp.out.pos)
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  rw [defect_eq_finrank_div_of_isHenselian N v, hdeg]
  change (p : ℚ) /
      ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

/-- When `k` is algebraically closed, every maximal immediate extension `M` of `L`
is algebraically closed (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isAlgClosed_of_isImmediate_isMaximalField_example14_35MaximalField [IsAlgClosed k]
    {M : Type u} [Field M] [Algebra (example14_35MaximalField k p) M] [ValuativeRel M]
    (hVE : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      ValuativeExtension (example14_35MaximalField k p) M)
    (himm : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      haveI := hVE
      IsImmediate (example14_35MaximalField k p) M)
    (hmax : IsMaximalField M) :
    IsAlgClosed M := by
  let := example14_35FieldValuativeRel k p
  have := isHenselian_example14_35Field k p
  let := absoluteValuativeRel K₀
  let := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
  have := hVE
  exact isAlgClosed_of_isImmediate_of_isMaximalField
    (valueGroup_example14_35MaximalField_divisible (k := k) (p := p))
    (isAlgClosed_residueField_example14_35MaximalField (k := k) (p := p))
    himm hmax

/-- When `k` is algebraically closed, `L⁰ = L(ϑ)` embeds over `L` into every maximal
immediate extension `M` of `L` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem exists_algHom_example14_35L0_of_isMaximalField [IsAlgClosed k]
    {M : Type u} [Field M] [Algebra (example14_35MaximalField k p) M] [ValuativeRel M]
    (hVE : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      ValuativeExtension (example14_35MaximalField k p) M)
    (himm : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      haveI := hVE
      IsImmediate (example14_35MaximalField k p) M)
    (hmax : IsMaximalField M) :
    Nonempty (((example14_35MaximalField k p)⟮example14_35Theta (k := k) (p := p)⟯ :
      IntermediateField (example14_35MaximalField k p) Kbar) →ₐ[example14_35MaximalField k p]
      M) := by
  have : IsAlgClosed M :=
    isAlgClosed_of_isImmediate_isMaximalField_example14_35MaximalField hVE himm hmax
  exact ⟨IsAlgClosed.lift⟩

/-- When `k` is algebraically closed, `L` is not separable-algebraically closed in any
of its maximal immediate extensions `M` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem not_separablyClosed_in_maximalImmediate_example14_35MaximalField [IsAlgClosed k]
    {M : Type u} [Field M] [Algebra (example14_35MaximalField k p) M] [ValuativeRel M]
    (hVE : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      ValuativeExtension (example14_35MaximalField k p) M)
    (himm : letI := example14_35FieldValuativeRel k p
      haveI : IsHenselian K₀ := isHenselian_example14_35Field k p
      letI := absoluteValuativeRel K₀
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_35MaximalField k p)
      haveI := hVE
      IsImmediate (example14_35MaximalField k p) M)
    (hmax : IsMaximalField M) :
    ∃ x : M, IsSeparable (example14_35MaximalField k p) x ∧
      x ∉ Set.range (algebraMap (example14_35MaximalField k p) M) := by
  let L := example14_35MaximalField k p
  have := charP_example14_35Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  obtain ⟨f⟩ := exists_algHom_example14_35L0_of_isMaximalField hVE himm hmax
  let ϑL : (L⟮example14_35Theta (k := k) (p := p)⟯ : IntermediateField L Kbar) :=
    ⟨example14_35Theta (k := k) (p := p), mem_adjoin_simple_self L _⟩
  refine ⟨f ϑL, ?_, ?_⟩
  · let a : L := ⟨example14_35ThetaRhs (k := k) (p := p),
      example14_35_thetaRhs_mem_maximalField (k := k) (p := p)⟩
    have hϑL : ϑL ^ p - ϑL = algebraMap L _ a :=
      Subtype.ext (example14_35Theta_artinSchreier (k := k) (p := p))
    have hroot : aeval (f ϑL) (artinSchreierPoly p a) = 0 := by
      simp only [artinSchreierPoly, map_sub, map_pow, aeval_X, aeval_C]
      rw [← map_pow, ← map_sub, hϑL, AlgHom.commutes, sub_self]
    exact (artinSchreierPoly_separable (p := p) a).of_dvd (minpoly.dvd L (f ϑL) hroot)
  · rintro ⟨c, hc⟩
    have heq : algebraMap L (L⟮example14_35Theta (k := k) (p := p)⟯ :
        IntermediateField L Kbar) c = ϑL :=
      f.injective (by change f _ = f _; rw [f.commutes, hc])
    have hval : c.1 = example14_35Theta (k := k) (p := p) := congrArg Subtype.val heq
    exact not_mem_example14_35MaximalField_theta (k := k) (p := p) (hval ▸ c.2)

end L0Field

end ValuativeRel
