/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Dependent
public import ValuationTheory.Defect.OstrowskiLemma
public import ValuationTheory.Defect.Basic

/-!
# Example 14.34: immediacy and defect of `L(ϑ) / L` (Kuhlmann, §14.9)

For the Zorn-maximal field `L = example14_34MaximalField k p` and the dependent
Artin–Schreier generator `ϑ = example14_34Theta` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.34** (pp. 378–379), proves:

* `finrank_example14_34MaximalField_theta` : `[L(ϑ) : L] = p`.
* `subsingleton_extensions_example14_34MaximalField_theta` : the valuation on `L`
  extends uniquely to `L(ϑ)`.
* `isImmediateAdjoinFixed_example14_34MaximalField_theta` : `L(ϑ) / L` is immediate.
* `defect_example14_34MaximalField_theta` : `defect = p`.

## References
* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

/-- Over a henselian valued field `F` of prime characteristic `p` with algebraically closed
residue field and `p`-divisible value group, any degree-`p` valuative extension `E / F` is
immediate. (Kuhlmann, Example 14.34) -/
theorem example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian
    {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    [IsHenselian F] [IsAlgClosed 𝓀[F]]
    {p : ℕ} [hp : Fact p.Prime] [CharP F p]
    (hfin : Module.finrank F E = p)
    (hdiv : ∀ γ : (ValueGroupWithZero F)ˣ, ∃ δ : (ValueGroupWithZero F)ˣ, δ ^ p = γ) :
    ValuativeExtension.IsImmediate F E := by
  have : FiniteDimensional 𝓀[F] 𝓀[E] :=
    Module.finite_of_finrank_pos (inertiaDeg_pos (K := F) (L := E))
  have hf : inertiaDeg F E = 1 := inertiaDeg_eq_one_iff.mpr fun y ↦ by
    have hint : IsIntegral 𝓀[F] y := Algebra.IsIntegral.isIntegral y
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (minpoly 𝓀[F] y) (by
      rw [degree_eq_natDegree (minpoly.ne_zero hint)]
      exact_mod_cast (minpoly.natDegree_pos hint).ne')
    have hmin : minpoly 𝓀[F] y = X - C c :=
      (eq_of_monic_of_associated (monic_X_sub_C c) (minpoly.monic hint)
        ((((minpoly.irreducible hint).dvd_iff.mp
          (dvd_iff_isRoot.mpr hc)).resolve_left
            (irreducible_X_sub_C c).1).symm)).symm
    have hev := minpoly.aeval 𝓀[F] y
    rw [hmin] at hev
    exact ⟨c, (sub_eq_zero.mp (by simpa using hev)).symm⟩
  obtain ⟨n, hn⟩ := exists_finrank_eq_pow_mul_of_isHenselian (K := F) (L := E)
  have : CharP 𝓀[F] p := charP_residueField
  have : ExpChar 𝓀[F] p := ExpChar.prime hp.out
  have hchar : ringExpChar 𝓀[F] = p := ringExpChar.eq 𝓀[F] p
  rw [hfin, hchar, hf, mul_one] at hn
  have he : ramificationIdx F E = 1 := by
    cases n with
    | zero =>
      have he_p : ramificationIdx F E = p := by simpa using hn.symm
      have : Finite (valueGroupQuotient F E) := finite_valueGroup_quotient (K := F) (L := E)
      let : Fintype (valueGroupQuotient F E) := Fintype.ofFinite _
      have hcard : Fintype.card (valueGroupQuotient F E) = p := by
        rw [← he_p, ramificationIdx, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
      have h1 : ramificationIdx F E = 1 := ramificationIdx_eq_one_iff.mpr fun γ ↦ by
        by_cases hγ0 : γ = 0
        · exact ⟨0, by simp [hγ0]⟩
        · let u : (ValueGroupWithZero E)ˣ := Units.mk0 γ hγ0
          have hqp : (QuotientGroup.mk u : valueGroupQuotient F E) ^ p = 1 := by
            rw [← hcard]
            exact pow_card_eq_one
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqp
          obtain ⟨δ0, hδ0⟩ := hqp
          obtain ⟨δ, hδ⟩ := hdiv δ0
          let μ : (ValueGroupWithZero E)ˣ :=
            Units.map (mapValueGroupWithZero F E).toMonoidHom δ
          have hμpow : μ ^ p = u ^ p := by
            rw [← hδ0, ← hδ, map_pow]
          have hpow : (u / μ) ^ p = 1 := by
            rw [div_pow, hμpow]
            simp
          have huμ : u = μ :=
            div_eq_one.mp (units_eq_one_of_pow_eq_one hp.out.ne_zero hpow)
          refine ⟨δ.1, ?_⟩
          simpa [μ, u] using (congrArg Units.val huμ).symm
      exact (hp.out.ne_one (he_p.symm.trans h1)).elim
    | succ m =>
      have hmul : p * (p ^ m * ramificationIdx F E) = p * 1 := by
        rw [mul_one, ← mul_assoc, ← pow_succ']
        exact hn.symm
      exact (mul_eq_one.mp (Nat.eq_of_mul_eq_mul_left hp.out.pos hmul)).2
  exact isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mpr ⟨he, hf⟩

section Example14_34ThetaDefect

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

/-- Helper for Kuhlmann Example 14.34. -/
theorem example14_34_thetaRhs_mem_maximalField :
    example14_34ThetaRhs (k := k) (p := p) ∈ example14_34MaximalField k p := by
  change (example14_34Eta k p /
    algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ RatFunc.X)) ^ p ∈
      example14_34MaximalField k p
  rw [example14_33Theta_rhs_eq example14_34Eta_pow]
  exact (example14_34MaximalField k p).algebraMap_mem _

/-- `[L(ϑ) : L] = p` (Kuhlmann, §14.9, Example 14.34). -/
theorem finrank_example14_34MaximalField_theta :
    Module.finrank (example14_34MaximalField k p)
      (example14_34MaximalField k p)⟮example14_34Theta (k := k) (p := p)⟯ = p := by
  let L := example14_34MaximalField k p
  have := charP_example14_33Field k p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  let a : L := ⟨example14_34ThetaRhs (k := k) (p := p),
    example14_34_thetaRhs_mem_maximalField (k := k) (p := p)⟩
  have hϑ : example14_34Theta (k := k) (p := p) ^ p - example14_34Theta (k := k) (p := p) =
      algebraMap L Kbar a :=
    example14_34Theta_artinSchreier (k := k) (p := p)
  have hmem : example14_34Theta (k := k) (p := p) ∉ (⊥ : IntermediateField L Kbar) := by
    intro h
    obtain ⟨b, hb⟩ := IntermediateField.mem_bot.mp h
    exact not_mem_example14_34MaximalField_theta (by rw [← hb]; exact b.2)
  exact (finrank_adjoin_eq_prime_of_artinSchreier hϑ hmem).1

/-- The valuation on `L` extends uniquely to `L(ϑ)` (Kuhlmann, §14.9, Example 14.34). -/
theorem subsingleton_extensions_example14_34MaximalField_theta :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_34MaximalField k p)
    Subsingleton (extensions (example14_34MaximalField k p)
      (example14_34MaximalField k p)⟮example14_34Theta (k := k) (p := p)⟯) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  let := fixedIntermediateValuativeRel (K := K₀) (example14_34MaximalField k p)
  have : IsHenselian (example14_34MaximalField k p) :=
    isHenselian_example14_34MaximalField (k := k) (p := p)
  have : FiniteDimensional (example14_34MaximalField k p)
      (example14_34MaximalField k p)⟮example14_34Theta (k := k) (p := p)⟯ :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := example14_34MaximalField k p)
        (example14_34Theta (k := k) (p := p))).isIntegral
  exact IsHenselian.subsingleton_extensions

/-- When `k` is algebraically closed, `L(ϑ) / L` is immediate
(Kuhlmann, §14.9, Example 14.34). -/
theorem isImmediateAdjoinFixed_example14_34MaximalField_theta [IsAlgClosed k] :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    IsImmediateAdjoinFixed (K := K₀) (example14_34MaximalField k p)
      (example14_34Theta (k := k) (p := p)) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have : ValuativeExtension K₀ Kbar := (example14_34Extension k p).2
  have := charP_example14_33Field k p
  let L := example14_34MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  have : ValuativeExtension L Kbar := ValuativeExtension.of_comap L Kbar
  let N : IntermediateField L Kbar := L⟮example14_34Theta (k := k) (p := p)⟯
  let := ValuativeRel.comap (algebraMap N Kbar)
  have : ValuativeExtension L N :=
    valuativeExtension_of_intermediateField (K := L) (L := Kbar) N
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic
        (R := L) (example14_34Theta (k := k) (p := p))).isIntegral
  have : IsHenselian L := isHenselian_example14_34MaximalField (k := k) (p := p)
  have : IsAlgClosed 𝓀[L] :=
    isAlgClosed_residueField_intermediate_example14_34 (k := k) (p := p) L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  change IsImmediate L N
  exact example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := L) (E := N) (p := p)
    (finrank_example14_34MaximalField_theta (k := k) (p := p))
    (exists_valueGroup_pth_root_example14_34 (k := k) (p := p) L)

/-- When `k` is algebraically closed, `defect L⟮ϑL⟯ v = p`
(Kuhlmann, §14.9, Example 14.34). -/
theorem defect_example14_34MaximalField_theta [IsAlgClosed k]
    (v : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      letI := fixedIntermediateValuativeRel (K := K₀) (example14_34MaximalField k p)
      extensions (example14_34MaximalField k p)
        (IntermediateField.adjoin (example14_34MaximalField k p)
          {(intermediateAlgClosureEquiv (K := K₀) (example14_34MaximalField k p)).symm
            (example14_34Theta (k := k) (p := p))})) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀) (example14_34MaximalField k p)
    defect (IntermediateField.adjoin (example14_34MaximalField k p)
      {(intermediateAlgClosureEquiv (K := K₀) (example14_34MaximalField k p)).symm
        (example14_34Theta (k := k) (p := p))}) v = (p : ℚ) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := charP_example14_33Field k p
  let L := example14_34MaximalField k p
  let := fixedIntermediateValuativeRel (K := K₀) L
  let ϑL : AlgebraicClosure L :=
    (intermediateAlgClosureEquiv (K := K₀) L).symm (example14_34Theta (k := k) (p := p))
  let N : IntermediateField L (AlgebraicClosure L) := L⟮ϑL⟯
  let := v.1
  have : ValuativeExtension L N := v.2
  have : IsHenselian L := isHenselian_example14_34MaximalField (k := k) (p := p)
  have : IsAlgClosed 𝓀[L] :=
    isAlgClosed_residueField_intermediate_example14_34 (k := k) (p := p) L
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : FiniteDimensional L N :=
    adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic (R := L) ϑL).isIntegral
  let a : L := ⟨example14_34ThetaRhs (k := k) (p := p),
    example14_34_thetaRhs_mem_maximalField (k := k) (p := p)⟩
  have hϑ : example14_34Theta (k := k) (p := p) ^ p - example14_34Theta (k := k) (p := p) =
      algebraMap L Kbar a :=
    example14_34Theta_artinSchreier (k := k) (p := p)
  have hϑL : ϑL ^ p - ϑL = algebraMap L (AlgebraicClosure L) a :=
    artinSchreier_symm_algClosureEquiv (K := K₀) L hϑ
  have hmemL : ϑL ∉ (⊥ : IntermediateField L (AlgebraicClosure L)) := fun h ↦
    not_mem_example14_34MaximalField_theta (by
      have := (mem_bot_algClosureEquiv_iff (K := K₀) L).mp h
      rwa [(intermediateAlgClosureEquiv (K := K₀) L).apply_symm_apply] at this)
  have hdeg : Module.finrank L N = p :=
    (finrank_adjoin_eq_prime_of_artinSchreier hϑL hmemL).1
  have himm : IsImmediate L N :=
    example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian (F := L) (E := N) (p := p)
      hdeg (exists_valueGroup_pth_root_example14_34 (k := k) (p := p) L)
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp himm
  rw [defect_eq_finrank_div_of_isHenselian N v, hdeg]
  change (p : ℚ) / ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

end Example14_34ThetaDefect

end ValuativeRel
