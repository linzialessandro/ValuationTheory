/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module
public import ValuationTheory.Tame.Theorem14_37
public import ValuationTheory.Tame.InseparablyDefectlessFinite
public import ValuationTheory.Tame.Theorem14_36Helpers
public import Mathlib.FieldTheory.TranscendentalSeparable
/-!
# Another characterization of defectless fields (Kuhlmann, §14.10, Theorem 14.36)

Formalizes **Kuhlmann, §14.10, Theorem 14.36** for a henselian valued field `(K, v)` of
characteristic `p > 0`: if `(K, v)` is separably defectless and `K^c | K` is separable
(packaged as `HasSeparableCompletion K p`), then `(K, v)` is defectless. We also verify
`HasSeparableCompletion (Completion K) p` and deduce the application to `Completion K`.
-/
@[expose] public section
open IntermediateField Polynomial ValuativeExtension UniformSpace
open scoped IntermediateField Polynomial Topology Uniformity ValuativeRel
universe u
namespace ValuativeRel
section SeparableCompletion
/-- A henselian valued field `(K, v)` of characteristic `p > 0` has **separable completion**
if for every finite defectless `L / K` inside `K̃`, no `η ∈ L^{1/p} \ L` lies in `L^c`.
This packages the finite-defectless consequence of Kuhlmann's hypothesis "`K^c | K` is
separable" used in the proof of Theorem 14.36; the converse implication has not been checked. -/
def HasSeparableCompletion (K : Type u) [Field K] [ValuativeRel K] [IsHenselian K]
    (p : ℕ) [Fact p.Prime] [CharP K p] : Prop :=
  letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
  ∀ (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L],
    IsDefectlessIn K L →
    letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
    haveI : ValuativeExtension K L := valuativeExtension_of_intermediateField L
    haveI : IsHenselian L := .of_algebraic (K := K) (L := L)
    ∀ (d : L) (η : AlgebraicClosure L), η ^ p = algebraMap L (AlgebraicClosure L) d →
      η ∉ (⊥ : IntermediateField L (AlgebraicClosure L)) → ¬ InCompletion L η
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K]
local notation "Kc" => Completion K
/-- `Completion K` satisfies `HasSeparableCompletion` (every finite defectless `L / Completion K`
has a valuation basis over the complete field `Completion K`, so `L` is complete). -/
theorem hasSeparableCompletion_completion {p : ℕ} [hp : Fact p.Prime] [CharP K p] :
    letI : CharP (Completion K) p :=
      charP_of_injective_algebraMap (algebraMap K (Completion K)).injective p
    HasSeparableCompletion (Completion K) p := by
  haveI : CharP Kc p := charP_of_injective_algebraMap (algebraMap K Kc).injective p
  change HasSeparableCompletion Kc p; intro L _ hdefL d η hη hmem hinc
  letI := absoluteValuativeRel Kc; haveI := absoluteValuativeExtension Kc
  letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure Kc))
  haveI : ValuativeExtension Kc L := valuativeExtension_of_intermediateField L
  haveI : ValuativeExtension L (AlgebraicClosure Kc) := of_comap L _
  haveI : IsHenselian L := .of_algebraic (K := Kc) (L := L); haveI : ExpChar L p := .prime hp.out
  haveI : Subsingleton (extensions Kc L) := IsHenselian.subsingleton_extensions
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap Kc L).injective p
  haveI : CharP (AlgebraicClosure Kc) p := charP_algebraicClosure
  haveI : CharP (AlgebraicClosure L) p := charP_algebraicClosure
  letI := absoluteValuativeRel L; haveI := absoluteValuativeExtension L
  obtain ⟨eL, heL_c⟩ : ∃ eL : AlgebraicClosure Kc ≃ₐ[L] AlgebraicClosure L,
      @ValuativeRel.comap _ _ _ _ (absoluteValuativeRel L) eL.toRingHom =
        absoluteValuativeRel Kc :=
    ⟨algClosureEquiv L, comap_algEquiv_eq_of_isHenselian (F := L) (algClosureEquiv L)⟩
  obtain ⟨η₀, heL_η₀, hη₀p⟩ : ∃ η₀ : AlgebraicClosure Kc,
      eL η₀ = η ∧ η₀ ^ p = algebraMap L (AlgebraicClosure Kc) d :=
    ⟨eL.symm η, eL.apply_symm_apply η,
      eL.injective (by rw [map_pow, eL.apply_symm_apply, hη, eL.commutes])⟩
  have happrox : ∀ δ : (ValueGroupWithZero L)ˣ, ∃ x : L,
      valuation (AlgebraicClosure Kc) (η₀ - algebraMap L (AlgebraicClosure Kc) x) <
        mapValueGroupWithZero L (AlgebraicClosure Kc) δ.1 := fun δ ↦ by
    obtain ⟨x, hx⟩ := hinc δ; obtain ⟨t, ht⟩ := valuation_surjective (K := L) δ.1
    refine ⟨x, ?_⟩; rw [← ht, mapValueGroupWithZero_valuation] at hx ⊢
    rw [← (valuation (AlgebraicClosure Kc)).vlt_iff_lt]
    rw [← (valuation (AlgebraicClosure L)).vlt_iff_lt] at hx
    change ¬ (absoluteValuativeRel Kc).vle (algebraMap L _ t) (η₀ - algebraMap L _ x)
    rw [← heL_c, @comap_vle_iff (AlgebraicClosure Kc) (AlgebraicClosure L) _ _
      (absoluteValuativeRel L) eL.toRingHom]
    change ¬ (absoluteValuativeRel L).vle (eL (algebraMap L _ t)) (eL (η₀ - algebraMap L _ x))
    rw [map_sub, eL.commutes, eL.commutes, heL_η₀]; exact hx
  obtain ⟨w, hwp⟩ :=
    exists_pthRoot_of_approx_of_isDefectlessIn (K := K) (p := p) hdefL d η₀ hη₀p happrox
  exact hmem (IntermediateField.mem_bot.mpr ⟨w, frobenius_inj (AlgebraicClosure L) p
    (((map_pow (algebraMap L _) w p).symm.trans (congrArg _ hwp)).trans hη.symm)⟩)
end SeparableCompletion
section Theorem14_36
variable {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [hp : Fact p.Prime]
  [CharP K p]
local notation "K̃" => AlgebraicClosure K
/-- **Kuhlmann, §14.10, Theorem 14.36** (henselian case): a henselian separably defectless valued
field `(K, v)` of char `p > 0` with `HasSeparableCompletion K p` is defectless. Note that this Lean
statement assumes `[IsHenselian K]`, whereas the book statement does not mention henselianity. -/
theorem isDefectless_of_isSeparablyDefectless_of_hasSeparableCompletion
    (hsep : HasSeparableCompletion K p) (h : IsSeparablyDefectless K) : IsDefectless K := by
  by_contra hnd; letI := absoluteValuativeRel K; haveI := absoluteValuativeExtension K
  have hex : ∃ n : ℕ, ∃ F : IntermediateField K K̃,
      FiniteDimensional K F ∧ ¬ IsDefectlessIn K F ∧ Field.finInsepDegree K F = n := by
    by_contra hall; push Not at hall
    exact hnd ⟨fun F _ ↦ by_contra fun hF ↦ hall (Field.finInsepDegree K F) F inferInstance hF rfl⟩
  classical
  let n := Nat.find hex; obtain ⟨F, hFfin, hFnd, hFn⟩ := Nat.find_spec hex; haveI := hFfin
  have hmin : ∀ (M : IntermediateField K K̃) [FiniteDimensional K M],
      Field.finInsepDegree K M < n → IsDefectlessIn K M := fun M _ hlt ↦
    by_contra fun hMnd ↦ Nat.find_min hex hlt ⟨M, inferInstance, hMnd, rfl⟩
  let EF : IntermediateField K F := separableClosure K F; let E : IntermediateField K K̃ := lift EF
  have hEF : E ≤ F := IntermediateField.lift_le EF
  haveI : FiniteDimensional K E := FiniteDimensional.of_injective
    (IntermediateField.inclusion hEF).toLinearMap (IntermediateField.inclusion hEF).injective
  have hEsep : E ≤ separableClosure K K̃ := fun x hx ↦
    (map_mem_separableClosure_iff F.val).mpr ((IntermediateField.mem_lift ⟨x, hEF hx⟩).mp hx)
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  haveI : ExpChar E p := .prime hp.out
  haveI : ExpChar EF p := expChar_of_injective_algebraMap (algebraMap K EF).injective p
  have hpiEF := (isPurelyInseparable_iff_pow_mem E p).mpr fun x : extendScalars hEF ↦
    let ⟨k, c, hc⟩ := (isPurelyInseparable_iff_pow_mem EF p).mp
      (separableClosure.isPurelyInseparable K F) (extendScalarsEquiv hEF x)
    ⟨k, ⟨c.1.1, (mem_lift c.1).mpr c.2⟩,
      (extendScalarsEquiv hEF).injective (by rw [map_pow, ← hc]; exact Subtype.ext rfl)⟩
  letI := ValuativeRel.comap (algebraMap E K̃)
  haveI hE_ext : ValuativeExtension K E := valuativeExtension_of_intermediateField E
  haveI : Subsingleton (extensions K E) := IsHenselian.subsingleton_extensions
  haveI := (extendScalarsEquiv hEF).symm.toLinearEquiv.finiteDimensional
  have hndEF : NotDefectlessExtend hEF := fun hdef ↦
    hFnd ((isDefectlessIn_congr (extendScalarsEquiv hEF)).mp
      (IsDefectlessIn.trans K E (extendScalars hEF) (h.isDefectlessIn_intermediateField E hEsep)
        fun w ↦ by rw [Subsingleton.elim w ⟨_, hE_ext⟩]; exact hdef))
  obtain ⟨L, η, hEL, hLF, hηF, hηL, hηp, himmLη⟩ :=
    exists_immediate_pthRoot_of_not_isDefectlessIn hEF hpiEF hndEF
  haveI : FiniteDimensional K L := FiniteDimensional.of_injective
    (IntermediateField.inclusion hLF).toLinearMap (IntermediateField.inclusion hLF).injective
  have hL_insep_lt : Field.finInsepDegree K L < n :=
    Nat.lt_of_lt_of_eq
      (finInsepDegree_lt_of_lift_separableClosure (p := p) hEF hEL hLF hEsep hpiEF hηF hηL) hFn
  exact false_of_immediate_pthRoot_of_minimal L η hηL hηp himmLη n hmin hL_insep_lt
    (hsep L (hmin L hL_insep_lt))
end Theorem14_36
/-- Application of Theorem 14.36 to `Completion K` (for Theorem 14.37). -/
theorem isDefectless_completion_of_isSeparablyDefectless_completion
    {K : Type u} [Field K] [ValuativeRel K] [IsHenselian K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (h : IsSeparablyDefectless (Completion K)) : IsDefectless (Completion K) := by
  haveI : CharP (Completion K) p :=
    charP_of_injective_algebraMap (algebraMap K (Completion K)).injective p
  exact isDefectless_of_isSeparablyDefectless_of_hasSeparableCompletion (p := p)
    hasSeparableCompletion_completion h
end ValuativeRel
