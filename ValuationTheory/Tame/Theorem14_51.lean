/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.FieldTheory.ArtinSchreierRealClosed
public import ValuationTheory.Tame.Section13_11
public import ValuationTheory.Tame.TameCharacterization

/-!
# Tame, Kaplansky, and perfect fields under finite extensions (Kuhlmann, §14.14)

This file formalizes **Kuhlmann, Theorem 14.51** and **Corollaries 14.52–14.53** (§14.14):
* `ValuativeRel.charZero_residueField_of_isSemireal`: a henselian semireal (in particular, real
  closed) valued field has residue characteristic zero.
* `ValuativeRel.theorem14_51`: if `(L|K, v)` is a finite extension of henselian valued fields and
  `(L, v)` is a tame field, then `(K, v)` is a tame field and `(L|K, v)` is defectless.
* `ValuativeRel.corollary14_52_of_perfectField`, `ValuativeRel.corollary14_52_of_isKaplanskyField`:
  if `(K, v)` is a henselian perfect field of positive characteristic or a henselian Kaplansky
  field admitting a finite algebraically maximal extension `(L|K, v)`, then `(K, v)` is a tame
  field.
* `ValuativeRel.corollary14_53` (and `ValuativeRel.corollary14_53_not_perfectField`): in a finite
  extension `(L|K, v)` of henselian fields with `(L, v)` defectless and `(K, v)` not defectless
  (Kuhlmann (14.22)), neither `(K, v)` nor `(L, v)` can be a tame field, a Kaplansky field, or
  (in positive characteristic) a perfect field.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.14, Theorem 14.51 and
  Corollaries 14.52–14.53.
-/

@[expose] public section

open scoped ValuativeRel

universe u

namespace ValuativeRel

/-! ### 1. Henselian semireal fields have residue characteristic 0 -/

private lemma thm14_51_isSumSq_natCast {R : Type*} [Semiring R] (n : ℕ) : IsSumSq (n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, ← mul_one (1 : R)]
    exact IsSumSq.sq_add 1 ih

/-- Every henselian semireal (in particular, real closed) valued field has residue
characteristic `0`. (Kuhlmann, Theorem 14.51) -/
theorem charZero_residueField_of_isSemireal {R : Type*} [Field R] [ValuativeRel R]
    [IsHenselian R] [IsSemireal R] : CharZero 𝓀[R] := by
  rcases CharP.exists' 𝓀[R] with hcz | ⟨p, hp_fact, _⟩
  · exact hcz
  · exfalso
    have hp : p.Prime := hp_fact.out
    have hp_mem : (p : 𝒪[R]) ∈ IsLocalRing.maximalIdeal 𝒪[R] :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by
        change IsLocalRing.residue 𝒪[R] (p : 𝒪[R]) = 0
        rw [map_natCast, CharP.cast_eq_zero 𝓀[R] p])
    let f : Polynomial 𝒪[R] := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (p : 𝒪[R])
    have hdegX : (Polynomial.X : Polynomial 𝒪[R]).degree <
        (Polynomial.X ^ 2 : Polynomial 𝒪[R]).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      decide
    have hmon1 : (Polynomial.X ^ 2 + Polynomial.X : Polynomial 𝒪[R]).Monic :=
      (Polynomial.monic_X_pow 2).add_of_left hdegX
    have hdegC : (Polynomial.C (p : 𝒪[R])).degree <
        (Polynomial.X ^ 2 + Polynomial.X : Polynomial 𝒪[R]).degree := by
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdegX, Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hf : f.Monic := hmon1.add_of_left hdegC
    have hf0 : f.eval 0 ∈ IsLocalRing.maximalIdeal 𝒪[R] := by
      simpa [f] using hp_mem
    have hf'0 : IsUnit (f.derivative.eval 0) := by
      have heq : f.derivative.eval 0 = 1 := by
        dsimp only [f]
        rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X_pow,
          Polynomial.derivative_X, Polynomial.derivative_C]
        simp
      rw [heq]
      exact isUnit_one
    obtain ⟨y, hy, -⟩ := HenselianLocalRing.is_henselian f hf 0 hf0 hf'0
    have hy_O : y ^ 2 + y + (p : 𝒪[R]) = 0 := by
      have hy' : f.eval y = 0 := hy
      simpa [f] using hy'
    have hy_R : (y : R) ^ 2 + (y : R) + (p : R) = 0 := by
      have h := congrArg (algebraMap 𝒪[R] R) hy_O
      simp only [map_add, map_pow, map_natCast, map_zero] at h
      exact h
    have hcast : ((4 * p - 2 : ℕ) : R) = 4 * (p : R) - 2 := by
      rw [Nat.cast_sub (by have := hp.two_le; omega)]
      push_cast
      ring
    have hneg1 : (-1 : R) = (2 * (y : R) + 1) ^ 2 + ((4 * p - 2 : ℕ) : R) := by
      rw [hcast]
      linear_combination -4 * hy_R
    rw [sq] at hneg1
    exact IsSemireal.not_isSumSq_neg_one R <|
      hneg1 ▸ IsSumSq.sq_add (2 * (y : R) + 1) (thm14_51_isSumSq_natCast (4 * p - 2))

/-! ### 2. Theorem 14.51 (Kuhlmann §14.14) -/

private lemma thm14_51_ramificationField_eq_top {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] (L : IntermediateField K (AlgebraicClosure K))
    (hL :
      letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      haveI : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
      haveI : ValuativeExtension K L :=
        ValuativeExtension.valuativeExtension_of_intermediateField L
      haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
      IsTameField L) :
    letI := absoluteValuativeRel K
    ramificationField L (L := AlgebraicClosure K) = ⊤ := by
  let := absoluteValuativeRel K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  have : ValuativeExtension K L :=
    ValuativeExtension.valuativeExtension_of_intermediateField L
  have : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
  have hLr : absoluteRamificationField L = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hL
  have : Algebra.IsAlgebraic L (AlgebraicClosure K) := Algebra.IsAlgebraic.tower_top (K := K) L
  have : IsAlgClosure L (AlgebraicClosure K) := ⟨inferInstance, inferInstance⟩
  let e : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure K)
  have hcomap : ValuativeRel.comap e.toRingHom = absoluteValuativeRel L := by
    let w : extensions L (AlgebraicClosure L) :=
      ⟨ValuativeRel.comap e.toRingHom, by
        let := ValuativeRel.comap e.toRingHom
        exact ⟨fun a b => by
          rw [ValuativeRel.comap_vle_iff]
          change e (algebraMap L (AlgebraicClosure L) a) ≤ᵥ
              e (algebraMap L (AlgebraicClosure L) b) ↔ _
          rw [e.commutes a, e.commutes b, ValuativeRel.comap_vle_iff]⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian L w).symm
  let := absoluteValuativeRel L
  have hlt_iff : ∀ u : AlgebraicClosure L,
      valuation (AlgebraicClosure L) u < 1 ↔ valuation (AlgebraicClosure K) (e u) < 1 := by
    intro u
    rw [← map_one (valuation (AlgebraicClosure L)), ← not_le,
      ← (valuation (AlgebraicClosure L)).vle_iff_le,
      ← map_one (valuation (AlgebraicClosure K)), ← not_le,
      ← (valuation (AlgebraicClosure K)).vle_iff_le]
    change ¬ (absoluteValuativeRel L).vle 1 u ↔ _
    rw [← hcomap, ValuativeRel.comap_vle_iff, map_one]
    rfl
  rw [eq_top_iff]
  intro y _
  set x : AlgebraicClosure L := e.symm y
  have hx : x ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L := by
    change x ∈ absoluteRamificationField L
    rw [hLr]
    trivial
  rw [ValuationSubring.mem_ramificationField_iff] at hx
  rw [← e.apply_symm_apply y]
  change e x ∈ (valuation (AlgebraicClosure K)).valuationSubring.ramificationField L
  rw [ValuationSubring.mem_ramificationField_iff]
  refine ⟨fun τ hτ => ?_, ?_⟩
  · let σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L := (e.trans τ).trans e.symm
    have hσ : σ ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationGroup L := by
      rw [ValuationSubring.mem_ramificationGroup_iff]
      intro a ha
      have hea : e a ≠ 0 := fun h0 => ha (e.injective (h0.trans (map_zero e).symm))
      have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hτ) (e a) hea
      rw [mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnu ⊢
      rw [hlt_iff]
      have hdiv : e (σ a / a - 1) = τ (e a) / e a - 1 := by
        change e (e.symm (τ (e a)) / a - 1) = τ (e a) / e a - 1
        rw [map_sub, map_div₀, map_one, e.apply_symm_apply]
      rwa [hdiv]
    have hfix := congrArg e (hx.1 σ hσ)
    change e (e.symm (τ (e x))) = e x at hfix
    rwa [e.apply_symm_apply] at hfix
  · rw [IsSeparable, minpoly.algEquiv_eq e x]
    exact hx.2

private lemma thm14_51_isTameField_intermediateField {K : Type u} [Field K] [ValuativeRel K]
    [IsHenselian K] (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (hL :
      letI := absoluteValuativeRel K
      letI := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
      haveI : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
      haveI : ValuativeExtension K L :=
        ValuativeExtension.valuativeExtension_of_intermediateField L
      haveI : IsHenselian L := IsHenselian.of_algebraic (K := K) (L := L)
      IsTameField L) :
    IsTameField K := by
  let := absoluteValuativeRel K
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  have hram_top : ramificationField L (L := AlgebraicClosure K) = ⊤ :=
    thm14_51_ramificationField_eq_top L hL
  let Kr : IntermediateField K (AlgebraicClosure K) := absoluteRamificationField K
  have hsup : L ⊔ Kr = ⊤ := by
    rw [← ramificationField_algebraic_restrictScalars_eq_sup_absoluteRamificationField L,
      hram_top]
    ext x
    simp
  let b := Module.finBasis K L
  let s : Set (AlgebraicClosure K) := Set.range fun i => (b i : AlgebraicClosure K)
  have hadj_top : IntermediateField.adjoin Kr s = ⊤ := by
    rw [eq_top_iff]
    let M : IntermediateField K (AlgebraicClosure K) :=
      (IntermediateField.adjoin Kr s).restrictScalars K
    have hKrM : Kr ≤ M := fun x hx =>
      IntermediateField.algebraMap_mem (IntermediateField.adjoin Kr s) ⟨x, hx⟩
    have hLM : L ≤ M := fun x hx => by
      have hsum : (⟨x, hx⟩ : L) = ∑ i, b.repr ⟨x, hx⟩ i • b i := (b.sum_repr ⟨x, hx⟩).symm
      have hx_eq : x = ∑ i, algebraMap K (AlgebraicClosure K) (b.repr ⟨x, hx⟩ i) *
          (b i : AlgebraicClosure K) := by
        have h := congrArg (algebraMap L (AlgebraicClosure K)) hsum
        simp only [map_sum, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply K L (AlgebraicClosure K)] at h
        exact h
      rw [hx_eq]
      refine sum_mem fun i _ => M.mul_mem (M.algebraMap_mem _) ?_
      exact IntermediateField.subset_adjoin Kr s ⟨i, rfl⟩
    have hMtop : M = ⊤ := eq_top_iff.mpr (hsup ▸ sup_le hLM hKrM)
    intro x _
    change x ∈ M
    rw [hMtop]
    trivial
  have : Algebra.IsAlgebraic Kr (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := K) Kr
  have : Finite s := (Set.finite_range _).to_subtype
  have hfin_adj : FiniteDimensional Kr (IntermediateField.adjoin Kr s) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := Kr) x).isIntegral
  have : FiniteDimensional Kr (⊤ : IntermediateField Kr (AlgebraicClosure K)) :=
    hadj_top ▸ hfin_adj
  have : FiniteDimensional Kr (AlgebraicClosure K) :=
    (IntermediateField.topEquiv (F := Kr) (E := AlgebraicClosure K)).toLinearEquiv.finiteDimensional
  by_contra hnot
  have hKr_ne_top : Kr ≠ ⊤ := fun h =>
    hnot (isTameField_iff_absoluteRamificationField_eq_top.mpr h)
  have hgt : 1 < Module.finrank Kr (AlgebraicClosure K) :=
    lt_of_le_of_ne Module.finrank_pos (Ne.symm fun h =>
      hKr_ne_top (IntermediateField.finrank_eq_one_iff_eq_top.mp h))
  have : IsRealClosed Kr := ArtinSchreierRealClosed.isRealClosed_of_isAlgClosed hgt
  let := ValuativeRel.comap (algebraMap Kr (AlgebraicClosure K))
  have : ValuativeExtension K Kr :=
    ValuativeExtension.valuativeExtension_of_intermediateField Kr
  have : IsHenselian Kr := IsHenselian.of_algebraic (K := K) (L := Kr)
  have : CharZero 𝓀[Kr] := charZero_residueField_of_isSemireal
  have : CharZero 𝓀[K] := ⟨fun a b h =>
    Nat.cast_injective (R := 𝓀[Kr]) (by
      rw [← map_natCast (algebraMap 𝓀[K] 𝓀[Kr]), ← map_natCast (algebraMap 𝓀[K] 𝓀[Kr]), h])⟩
  exact hnot isTameField_of_charZero_residueField

private lemma thm14_51_isTameField_of_ringEquiv {L L₀ : Type u} [Field L] [Field L₀]
    [wL : ValuativeRel L] [wL₀ : ValuativeRel L₀] [IsHenselian L] [IsHenselian L₀]
    (e : L ≃+* L₀) (he : ValuativeRel.comap e.toRingHom = wL) (hL : IsTameField L) :
    IsTameField L₀ := by
  let : Algebra L (AlgebraicClosure L₀) :=
    ((algebraMap L₀ (AlgebraicClosure L₀)).comp e.toRingHom).toAlgebra
  have : Algebra.IsAlgebraic L (AlgebraicClosure L₀) := ⟨fun y => by
    obtain ⟨p, hp0, hpy⟩ := Algebra.IsAlgebraic.isAlgebraic (R := L₀) y
    refine ⟨p.map e.symm.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap L (AlgebraicClosure L₀)).comp e.symm.toRingHom =
        algebraMap L₀ (AlgebraicClosure L₀) := by
      ext a
      change algebraMap L₀ (AlgebraicClosure L₀) (e (e.symm a)) = _
      rw [e.apply_symm_apply]
    rw [hcomp, ← Polynomial.aeval_def]
    exact hpy⟩
  have : IsAlgClosure L (AlgebraicClosure L₀) := ⟨inferInstance, inferInstance⟩
  let E : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L₀ :=
    IsAlgClosure.equiv L (AlgebraicClosure L) (AlgebraicClosure L₀)
  let := absoluteValuativeRel L₀
  have : ValuativeExtension L₀ (AlgebraicClosure L₀) := absoluteValuativeExtension L₀
  have hE_comap : ValuativeRel.comap E.toRingHom = absoluteValuativeRel L := by
    let w : extensions L (AlgebraicClosure L) :=
      ⟨ValuativeRel.comap E.toRingHom, by
        let := ValuativeRel.comap E.toRingHom
        exact ⟨fun a b => by
          rw [ValuativeRel.comap_vle_iff]
          change E (algebraMap L (AlgebraicClosure L) a) ≤ᵥ
              E (algebraMap L (AlgebraicClosure L) b) ↔ wL.vle a b
          rw [E.commutes a, E.commutes b]
          change algebraMap L₀ (AlgebraicClosure L₀) (e a) ≤ᵥ
              algebraMap L₀ (AlgebraicClosure L₀) (e b) ↔ wL.vle a b
          rw [ValuativeExtension.vle_iff_vle, ← he, @comap_vle_iff L L₀ _ _ wL₀ e.toRingHom]
          rfl⟩⟩
    exact congrArg Subtype.val (defaultExtension_eq_of_isHenselian L w).symm
  let := absoluteValuativeRel L
  have hlt_iff : ∀ u : AlgebraicClosure L,
      valuation (AlgebraicClosure L) u < 1 ↔ valuation (AlgebraicClosure L₀) (E u) < 1 := by
    intro u
    rw [← map_one (valuation (AlgebraicClosure L)), ← not_le,
      ← (valuation (AlgebraicClosure L)).vle_iff_le,
      ← map_one (valuation (AlgebraicClosure L₀)), ← not_le,
      ← (valuation (AlgebraicClosure L₀)).vle_iff_le]
    change ¬ (absoluteValuativeRel L).vle 1 u ↔ _
    rw [← hE_comap, ValuativeRel.comap_vle_iff, map_one]
    rfl
  have hLr : absoluteRamificationField L = ⊤ :=
    isTameField_iff_absoluteRamificationField_eq_top.mp hL
  rw [isTameField_iff_absoluteRamificationField_eq_top, eq_top_iff]
  intro y _
  set x : AlgebraicClosure L := E.symm y
  have hx : x ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationField L := by
    change x ∈ absoluteRamificationField L
    rw [hLr]
    trivial
  rw [ValuationSubring.mem_ramificationField_iff] at hx
  rw [← E.apply_symm_apply y]
  change E x ∈ (valuation (AlgebraicClosure L₀)).valuationSubring.ramificationField L₀
  rw [ValuationSubring.mem_ramificationField_iff]
  refine ⟨fun τ hτ => ?_, ?_⟩
  · let σ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L :=
      { toRingEquiv := (E.toRingEquiv.trans τ.toRingEquiv).trans E.symm.toRingEquiv
        commutes' := fun a => by
          change E.symm (τ (E (algebraMap L (AlgebraicClosure L) a))) =
            algebraMap L (AlgebraicClosure L) a
          rw [E.commutes a]
          change E.symm (τ (algebraMap L₀ (AlgebraicClosure L₀) (e a))) = _
          rw [τ.commutes (e a)]
          exact E.injective (by rw [E.apply_symm_apply, E.commutes a]; rfl) }
    have hσ : σ ∈ (valuation (AlgebraicClosure L)).valuationSubring.ramificationGroup L := by
      rw [ValuationSubring.mem_ramificationGroup_iff]
      intro a ha
      have hea : E a ≠ 0 := fun h0 => ha (E.injective (h0.trans (map_zero E).symm))
      have hnu := (ValuationSubring.mem_ramificationGroup_iff.mp hτ) (E a) hea
      rw [mem_nonunits_valuationSubring_iff_valuation_lt_one] at hnu ⊢
      rw [hlt_iff]
      have hdiv : E (σ a / a - 1) = τ (E a) / E a - 1 := by
        change E (E.symm (τ (E a)) / a - 1) = τ (E a) / E a - 1
        rw [map_sub, map_div₀, map_one, E.apply_symm_apply]
      rwa [hdiv]
    have hEfix := congrArg E (hx.1 σ hσ)
    change E (E.symm (τ (E x))) = E x at hEfix
    rwa [E.apply_symm_apply] at hEfix
  · have hsep_map : ((minpoly L x).map e.toRingHom).Separable := Polynomial.Separable.map hx.2
    have haeval : Polynomial.aeval (E x) ((minpoly L x).map e.toRingHom) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have h0 := Polynomial.aeval_algHom_apply E x (minpoly L x)
      rw [minpoly.aeval, map_zero] at h0
      exact h0
    exact hsep_map.of_dvd (minpoly.dvd L₀ (E x) haeval)

/-- **Kuhlmann, Theorem 14.51 (§14.14, tame part)**: if `(L|K, v)` is a finite extension of
henselian valued fields and `(L, v)` is a tame field, then `(K, v)` is a tame field. -/
theorem isTameField_of_finiteDimensional_isTameField {K L : Type u} [Field K] [Field L]
    [Algebra K L] [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsHenselian K] [IsHenselian L] [FiniteDimensional K L] (hL : IsTameField L) :
    IsTameField K := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let L₀ : IntermediateField K (AlgebraicClosure K) := f.fieldRange
  let e : L ≃ₐ[K] L₀ := AlgEquiv.ofInjectiveField f
  have : FiniteDimensional K L₀ := e.toLinearEquiv.finiteDimensional
  let := absoluteValuativeRel K
  have : ValuativeExtension K (AlgebraicClosure K) := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L₀ (AlgebraicClosure K))
  have : ValuativeExtension K L₀ :=
    ValuativeExtension.valuativeExtension_of_intermediateField L₀
  have : IsHenselian L₀ := IsHenselian.of_algebraic (K := K) (L := L₀)
  have he_comap : ValuativeRel.comap e.toRingHom = (inferInstance : ValuativeRel L) := by
    let w₁ : extensions K L := ⟨ValuativeRel.comap e.toRingHom, by
      let := ValuativeRel.comap e.toRingHom
      exact ⟨fun a b => by
        rw [ValuativeRel.comap_vle_iff]
        change e (algebraMap K L a) ≤ᵥ e (algebraMap K L b) ↔ a ≤ᵥ b
        rw [e.commutes, e.commutes]
        exact ValuativeExtension.vle_iff_vle a b⟩⟩
    let w₂ : extensions K L := ⟨‹ValuativeRel L›, ‹ValuativeExtension K L›⟩
    have : Subsingleton (extensions K L) := IsHenselian.subsingleton_extensions
    exact congrArg Subtype.val (Subsingleton.elim w₁ w₂)
  have hL₀ : IsTameField L₀ := thm14_51_isTameField_of_ringEquiv e.toRingEquiv he_comap hL
  exact thm14_51_isTameField_intermediateField L₀ hL₀

/-- **Kuhlmann, Theorem 14.51 (§14.14)**: if `(L|K, v)` is a finite extension of henselian valued
fields and `(L, v)` is a tame field, then `(K, v)` is a tame field and `(L|K, v)` is defectless. -/
theorem theorem14_51 {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsHenselian K] [IsHenselian L] [FiniteDimensional K L] (hL : IsTameField L) :
    IsTameField K ∧ IsDefectlessIn K L := by
  have hK : IsTameField K := isTameField_of_finiteDimensional_isTameField hL
  have : IsDefectless K := hK.isDefectless
  exact ⟨hK, IsDefectless.isDefectlessIn L⟩

/-! ### 3. Corollary 14.52 (Kuhlmann §14.14) -/

/-- Every finite extension of a perfect field is perfect. (Kuhlmann, Corollary 14.52) -/
theorem perfectField_of_finiteDimensional {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [PerfectField K] : PerfectField L := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  exact Algebra.IsAlgebraic.perfectField K

/-- **Kuhlmann, Corollary 14.52 (§14.14, perfect field case)**: if `(K, v)` is a perfect
henselian valued field of positive characteristic `p` admitting a finite algebraically maximal
extension `(L|K, v)`, then `(K, v)` is a tame field. -/
theorem corollary14_52_of_perfectField {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian K] [IsHenselian L]
    [FiniteDimensional K L] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    (hmaxL : IsAlgebraicallyMaximal L) : IsTameField K := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have : PerfectField L := perfectField_of_finiteDimensional (K := K)
  have hL : IsTameField L := isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmaxL
  exact isTameField_of_finiteDimensional_isTameField hL

/-- **Kuhlmann, Corollary 14.52 (§14.14, Kaplansky field case)**: if `(K, v)` is a henselian
Kaplansky field admitting a finite algebraically maximal extension `(L|K, v)`, then `(K, v)` is a
tame field. -/
theorem corollary14_52_of_isKaplanskyField {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L] [IsHenselian K] [IsHenselian L]
    [FiniteDimensional K L] (hkapK : IsKaplanskyField K) (hmaxL : IsAlgebraicallyMaximal L) :
    IsTameField K := by
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  have hkapL : IsKaplanskyField L := hkapK.of_isAlgebraic
  have hL : IsTameField L :=
    isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField hmaxL hkapL
  exact isTameField_of_finiteDimensional_isTameField hL

/-! ### 4. Corollary 14.53 (Kuhlmann §14.14, situation (14.22)) -/

/-- **Kuhlmann, Corollary 14.53 (§14.14)**: if `(L|K, v)` is a finite extension of henselian valued
fields with `(L, v)` defectless and `(K, v)` not defectless, then neither `(K, v)` nor `(L, v)`
is a tame field or a Kaplansky field. -/
theorem corollary14_53 {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsHenselian K] [IsHenselian L] [FiniteDimensional K L] [IsDefectless L]
    (hndK : ¬ IsDefectless K) :
    ¬ IsTameField K ∧ ¬ IsTameField L ∧ ¬ IsKaplanskyField K ∧ ¬ IsKaplanskyField L := by
  have hnot_tameK : ¬ IsTameField K := fun hK => hndK hK.isDefectless
  have hnot_tameL : ¬ IsTameField L := fun hL =>
    hnot_tameK (isTameField_of_finiteDimensional_isTameField hL)
  have hmaxL : IsAlgebraicallyMaximal L := isAlgebraicallyMaximal_of_isDefectless
  have hnot_kapL : ¬ IsKaplanskyField L := fun hkapL =>
    hnot_tameL (isTameField_of_isAlgebraicallyMaximal_of_isKaplanskyField hmaxL hkapL)
  have hnot_kapK : ¬ IsKaplanskyField K := fun hkapK =>
    hnot_tameK (corollary14_52_of_isKaplanskyField hkapK hmaxL)
  exact ⟨hnot_tameK, hnot_tameL, hnot_kapK, hnot_kapL⟩

/-- **Kuhlmann, Corollary 14.53 (§14.14, positive characteristic)**: if `(L|K, v)` is a finite
extension of henselian valued fields of prime characteristic `p` with `(L, v)` defectless and
`(K, v)` not defectless, then neither `K` nor `L` is a perfect field. -/
theorem corollary14_53_not_perfectField {K L : Type u} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [ValuativeRel L] [ValuativeExtension K L]
    [IsHenselian K] [IsHenselian L] [FiniteDimensional K L] [IsDefectless L]
    (hndK : ¬ IsDefectless K) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬ PerfectField K ∧ ¬ PerfectField L := by
  have hnot_tameL : ¬ IsTameField L := (corollary14_53 hndK).2.1
  have hmaxL : IsAlgebraicallyMaximal L := isAlgebraicallyMaximal_of_isDefectless
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hnot_perfL : ¬ PerfectField L := fun _ =>
    hnot_tameL (isTameField_of_isAlgebraicallyMaximal_of_perfectField p hmaxL)
  have hnot_perfK : ¬ PerfectField K := fun _ =>
    hnot_perfL (perfectField_of_finiteDimensional (K := K))
  exact ⟨hnot_perfK, hnot_perfL⟩

end ValuativeRel

end
