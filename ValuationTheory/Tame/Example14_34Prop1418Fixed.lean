/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Prop1418

/-!
# Proposition 14.18 for a fixed valuation (Kuhlmann, §14.3)

If `M` is a henselian intermediate field of `K̃ / K`, the chosen valuation on
`K̃` is the unique extension. Proposition 14.18 then says that no element of an
independent Artin–Schreier defect extension of `M` is approximation-equivalent
over `M` to a purely inseparable element. Example 14.34 applies this to the
Zorn field `L`.

The printed citation Corollary 15.27 in Example 14.34 is Proposition 14.17.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.3,
  Proposition 14.18, and §14.9, Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel

universe u

namespace ValuativeRel

section FixedProp1418

variable {K : Type u} [Field K] [ValuativeRel K]
  [ValuativeRel (AlgebraicClosure K)] [ValuativeExtension K (AlgebraicClosure K)]
  {p : ℕ} [hp : Fact p.Prime] [CharP K p]

local notation "K̃" => AlgebraicClosure K

omit [ValuativeRel K] [ValuativeRel K̃] [ValuativeExtension K K̃]
  [Fact p.Prime] [CharP K p] in
theorem mem_bot_algClosureEquiv_iff
    (M : IntermediateField K K̃) {x : AlgebraicClosure M} :
    x ∈ (⊥ : IntermediateField M (AlgebraicClosure M)) ↔
      intermediateAlgClosureEquiv (K := K) M x ∈ M := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_bot.mp hx
    rw [← hc]
    exact ((intermediateAlgClosureEquiv (K := K) M).commutes c).symm ▸ c.2
  · intro hx
    refine mem_bot.mpr ⟨⟨_, hx⟩, ?_⟩
    exact (intermediateAlgClosureEquiv (K := K) M).injective
      ((intermediateAlgClosureEquiv (K := K) M).commutes ⟨_, hx⟩)

omit [ValuativeRel K] [ValuativeRel K̃] [ValuativeExtension K K̃]
  [Fact p.Prime] [CharP K p] in
theorem artinSchreier_symm_algClosureEquiv
    (M : IntermediateField K K̃) {a : M} {ϑ : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap M K̃ a) :
    (intermediateAlgClosureEquiv (K := K) M).symm ϑ ^ p -
        (intermediateAlgClosureEquiv (K := K) M).symm ϑ =
      algebraMap M (AlgebraicClosure M) a := by
  apply (intermediateAlgClosureEquiv (K := K) M).injective
  simp [map_sub, map_pow, AlgEquiv.apply_symm_apply, AlgEquiv.commutes, hϑ]

omit [ValuativeRel K] [ValuativeRel K̃] [ValuativeExtension K K̃]
  [Fact p.Prime] [CharP K p] in
theorem pow_mem_algClosureEquiv_iff
    (M : IntermediateField K K̃) {η : K̃} :
    η ^ p ∈ M ↔
      (intermediateAlgClosureEquiv (K := K) M).symm η ^ p ∈
        (⊥ : IntermediateField M (AlgebraicClosure M)) := by
  let e := intermediateAlgClosureEquiv (K := K) M
  constructor
  · intro h
    refine mem_bot.mpr ⟨⟨η ^ p, h⟩, ?_⟩
    apply e.injective
    rw [map_pow, e.apply_symm_apply, e.commutes]
    rfl
  · intro h
    obtain ⟨c, hc⟩ := mem_bot.mp h
    have hmap : e (algebraMap M (AlgebraicClosure M) c) = algebraMap M K̃ c :=
      e.commutes c
    have : η ^ p = algebraMap M K̃ c := by
      rw [← e.apply_symm_apply (η ^ p), map_pow, ← hmap, hc]
    exact this ▸ c.2

omit [ValuativeRel K] [ValuativeExtension K K̃] in
/-- Reverse immediacy transport: henselian `IsImmediateIn` implies fixed
immediacy of the image generator. -/
theorem isImmediateAdjoinFixed_of_isImmediateIn
    (M : IntermediateField K K̃)
    (hH : letI := fixedIntermediateValuativeRel (K := K) M; IsHenselian M)
    {η : K̃}
    (himm : letI := fixedIntermediateValuativeRel (K := K) M
      letI := intermediateAlgClosureValuativeRel (K := K) M
      IsImmediateIn M
        M⟮(intermediateAlgClosureEquiv (K := K) M).symm η⟯) :
    IsImmediateAdjoinFixed (K := K) M η := by
  -- The forward transport already identifies the two finite extensions.
  -- Reversing the same `e`/`f` comparison yields the fixed statement.
  let vM := fixedIntermediateValuativeRel (K := K) M
  let := vM
  have : IsHenselian M := hH
  have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
  let e := intermediateAlgClosureEquiv (K := K) M
  let η' := e.symm η
  let N : IntermediateField M K̃ := M⟮η⟯
  let N' : IntermediateField M (AlgebraicClosure M) := M⟮η'⟯
  let vN : ValuativeRel N := ValuativeRel.comap (algebraMap N K̃)
  let := absoluteValuativeRel M
  have := absoluteValuativeExtension M
  let vN' : ValuativeRel N' :=
    ValuativeRel.comap (algebraMap N' (AlgebraicClosure M))
  let := vN
  let := vN'
  have : ValuativeExtension M N :=
    valuativeExtension_of_intermediateField (K := M) (L := K̃) N
  have : ValuativeExtension M N' :=
    valuativeExtension_of_intermediateField
      (K := M) (L := AlgebraicClosure M) N'
  have : FiniteDimensional M N :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := M) η).isIntegral
  have : FiniteDimensional M N' :=
    adjoin.finiteDimensional
      (Algebra.IsAlgebraic.isAlgebraic (R := M) η').isIntegral
  let φ := adjoinAlgClosureEquiv (K := K) M η
  have hcomap : ValuativeRel.comap φ.toRingHom = vN' := by
    refine ValuativeRel.ext (funext₂ fun x y ↦ propext ?_)
    rw [ValuativeRel.comap_vle_iff]
    have hvN (a b : N) : a ≤ᵥ b ↔ (a : K̃) ≤ᵥ (b : K̃) :=
      ValuativeRel.comap_vle_iff (algebraMap N K̃)
    have hvN' (a b : N') :
        a ≤ᵥ b ↔ (a : AlgebraicClosure M) ≤ᵥ (b : AlgebraicClosure M) :=
      ValuativeRel.comap_vle_iff (algebraMap N' (AlgebraicClosure M))
    rw [hvN, hvN']
    have hφx : ((φ.toRingHom x : N) : K̃) = e x.1 :=
      adjoinAlgClosureEquiv_apply (K := K) M η x
    have hφy : ((φ.toRingHom y : N) : K̃) = e y.1 :=
      adjoinAlgClosureEquiv_apply (K := K) M η y
    rw [hφx, hφy]
    let vTr := intermediateAlgClosureValuativeRel (K := K) M
    have htr : e x.1 ≤ᵥ e y.1 ↔ vTr.vle x.1 y.1 := by
      change e x.1 ≤ᵥ e y.1 ↔
        (ValuativeRel.comap e.toRingHom).vle x.1 y.1
      rw [ValuativeRel.comap_vle_iff]
      rfl
    have hAbs := vle_iff_absolute_of_henselian (K := K) M x.1 y.1
    exact htr.trans hAbs
  have hef :=
    ramIdx_inertiaDeg_eq_of_isHenselian (F := M) (A := N') (B := N) φ
  have himmN' : IsImmediate M N' := by
    dsimp [IsImmediateIn] at himm
    exact himm
  have hN' :=
    (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
      (K := M) (L := N')).mp himmN'
  have hN : ramificationIdx M N = 1 ∧ inertiaDeg M N = 1 := by
    constructor
    · exact hef.1.symm.trans hN'.1
    · exact hef.2.symm.trans hN'.2
  exact (isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one
    (K := M) (L := N)).mpr hN

omit [ValuativeRel K] [ValuativeExtension K K̃] hp in
theorem isIndependent_henselian_of_fixed
    (M : IntermediateField K K̃)
    (hH : letI := fixedIntermediateValuativeRel (K := K) M; IsHenselian M)
    {ϑ : K̃}
    (hind : IsIndependentArtinSchreierDefectFixedOver (K := K) p M ϑ) :
    letI := fixedIntermediateValuativeRel (K := K) M
    letI := intermediateAlgClosureValuativeRel (K := K) M
    IsIndependentArtinSchreierDefect (K := M) p
      ((intermediateAlgClosureEquiv (K := K) M).symm ϑ) := by
  let := fixedIntermediateValuativeRel (K := K) M
  have : IsHenselian M := hH
  have : CharP M p :=
    charP_of_injective_algebraMap (algebraMap K M).injective p
  let := intermediateAlgClosureValuativeRel (K := K) M
  let e := intermediateAlgClosureEquiv (K := K) M
  intro hdep
  obtain ⟨η', hη'mem, hη'pow, himm', happrox'⟩ := hdep
  let η := e η'
  have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
  have hηM : η ∉ M := fun h ↦
    hη'mem ((mem_bot_algClosureEquiv_iff (K := K) M).mpr h)
  have hηp : η ^ p ∈ M := by
    obtain ⟨c, hc⟩ := hη'pow
    have : η ^ p = algebraMap M K̃ c := by
      rw [← map_pow, ← hc, e.commutes]
    exact this ▸ c.2
  have himmIn : IsImmediateIn M M⟮e.symm η⟯ := by
    convert himm'
    exact e.symm_apply_apply η'
  have himm : IsImmediateAdjoinFixed (K := K) M η :=
    isImmediateAdjoinFixed_of_isImmediateIn (K := K) M hH himmIn
  have happroxAbs :
      letI := absoluteValuativeRel M
      ApproxEquiv (K := M) (e.symm ϑ) η' := happrox'
  have happroxOver : ApproxEquivOver M ϑ η := by
    have htr : ApproxEquiv (K := M) (e.symm ϑ) η' :=
      (approxEquiv_iff_absolute_of_henselian (K := K) M).mpr happroxAbs
    have hfix : ApproxEquiv (K := M) (e.symm ϑ) (e.symm η) := by
      convert htr
      exact e.symm_apply_apply η'
    exact (approxEquiv_algClosureEquiv_iff (K := K) M (ϑ := ϑ) (η := η)).mp
      hfix
  exact hind ⟨η, hηM, hηp, himm, happroxOver⟩

/-- **Kuhlmann, §14.3, Proposition 14.18** for a henselian intermediate field
and a chosen valuation on `K̃`. -/
theorem not_approxEquivOver_purelyInseparable_of_independent
    (M : IntermediateField K K̃)
    (hH : letI := fixedIntermediateValuativeRel (K := K) M; IsHenselian M)
    {a : M} {ϑ ζ η : K̃}
    (hϑ : ϑ ^ p - ϑ = algebraMap M K̃ a) (hmem : ϑ ∉ M)
    (himm : IsImmediateAdjoinFixed (K := K) M ϑ)
    (hind : IsIndependentArtinSchreierDefectFixedOver (K := K) p M ϑ)
    (hζ_in : ζ ∈ (M⟮ϑ⟯ : IntermediateField M K̃)) (hζ_not : ζ ∉ M)
    (hpi : IsPurelyInseparable M (M⟮η⟯ : IntermediateField M K̃)) :
    ¬ ApproxEquivOver M ζ η := by
  let := fixedIntermediateValuativeRel (K := K) M
  have : IsHenselian M := hH
  have : CharP M p :=
    charP_of_injective_algebraMap (algebraMap K M).injective p
  have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
  let := intermediateAlgClosureValuativeRel (K := K) M
  have := intermediateAlgClosure_extension (K := K) M
  let e := intermediateAlgClosureEquiv (K := K) M
  let ϑ' := e.symm ϑ
  let ζ' := e.symm ζ
  let η' := e.symm η
  have hϑ' : ϑ' ^ p - ϑ' = algebraMap M (AlgebraicClosure M) a :=
    artinSchreier_symm_algClosureEquiv (K := K) M hϑ
  have hmem' : ϑ' ∉ (⊥ : IntermediateField M (AlgebraicClosure M)) :=
    fun h ↦ hmem (by
      have := (mem_bot_algClosureEquiv_iff (K := K) M).mp h
      rwa [e.apply_symm_apply] at this)
  have himm' : IsImmediateIn M M⟮ϑ'⟯ :=
    isImmediateIn_of_isImmediateAdjoinFixed (K := K) M hH himm
  have hind' : IsIndependentArtinSchreierDefect (K := M) p ϑ' :=
    isIndependent_henselian_of_fixed (K := K) M hH hind
  have hζ_in' : ζ' ∈ (M⟮ϑ'⟯ : IntermediateField M (AlgebraicClosure M)) := by
    let ζN : (M⟮ϑ⟯ : IntermediateField M K̃) := ⟨ζ, hζ_in⟩
    let ζN' := (adjoinAlgClosureEquiv (K := K) M ϑ).symm ζN
    have : (ζN' : AlgebraicClosure M) = ζ' := by
      apply e.injective
      have h1 : e ζN'.1 =
          ((adjoinAlgClosureEquiv (K := K) M ϑ ζN' : M⟮ϑ⟯) : K̃) :=
        (adjoinAlgClosureEquiv_apply (K := K) M ϑ ζN').symm
      have h2 :
          adjoinAlgClosureEquiv (K := K) M ϑ ζN' = ζN :=
        AlgEquiv.apply_symm_apply _ _
      rw [h1, h2]
      exact (e.apply_symm_apply ζ).symm
    exact this ▸ ζN'.2
  have hζ_not' : ζ' ∉ (⊥ : IntermediateField M (AlgebraicClosure M)) :=
    fun h ↦ hζ_not (by
      have := (mem_bot_algClosureEquiv_iff (K := K) M).mp h
      rwa [e.apply_symm_apply] at this)
  have hpi' : IsPurelyInseparable M
      (M⟮η'⟯ : IntermediateField M (AlgebraicClosure M)) := by
    have : ExpChar M p := .prime hp.out
    rw [isPurelyInseparable_iff_pow_mem M p]
    intro z
    have hz : e z.1 ∈ (M⟮η⟯ : IntermediateField M K̃) := by
      -- `e` identifies `M(η')` with `M(η)`.
      let zN : (M⟮η'⟯ : IntermediateField M (AlgebraicClosure M)) := z
      exact ((adjoinAlgClosureEquiv (K := K) M η) zN).2
    obtain ⟨n, c, hc⟩ :=
      (isPurelyInseparable_iff_pow_mem M p).mp hpi ⟨e z.1, hz⟩
    refine ⟨n, c, ?_⟩
    apply Subtype.ext
    apply e.injective
    have hpow : (e z.1) ^ p ^ n = algebraMap M K̃ c :=
      (congrArg Subtype.val hc).symm
    change e (algebraMap M (AlgebraicClosure M) c) =
      e ((z : AlgebraicClosure M) ^ p ^ n)
    rw [e.commutes, map_pow, hpow]
  intro happrox
  have happrox' :
      letI := absoluteValuativeRel M
      ApproxEquiv (K := M) ζ' η' := by
    have : ValuativeExtension M K̃ := ValuativeExtension.of_comap M K̃
    have hfix : ApproxEquiv (K := M) ζ' η' :=
      (approxEquiv_algClosureEquiv_iff (K := K) M).mpr happrox
    exact (approxEquiv_iff_absolute_of_henselian (K := K) M).mp hfix
  exact
    (not_approxEquiv_purelyInseparable_of_isIndependentArtinSchreierDefect
      (K := M) hϑ' hmem' himm' hind' hζ_in' hζ_not' hpi') happrox'

end FixedProp1418

end ValuativeRel
