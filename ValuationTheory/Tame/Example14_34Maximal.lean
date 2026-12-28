/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_34Field
public import ValuationTheory.Tame.Example14_34Prop1418Fixed
public import ValuationTheory.Henselian.Henselization

/-!
# Example 14.34: the maximal field is henselian and has no independent defect

The Zorn field `L` of Example 14.34 contains a henselization of the
Example 14.33 field, hence is henselian. Maximality among separable extensions
that preserve `dist(η, ·) = 0⁻`, together with Proposition 14.18, implies that
`L` admits no independent Artin–Schreier defect extension.

The construction includes the henselization so that later arguments may use
henselianity. This is a separable algebraic extension of the Example 14.33
field, as in the book. The printed citations Corollary 15.27, Lemma 15.29 and
Corollary 15.23 are Proposition 14.17, Lemma 14.28 and Corollary 14.16.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9,
  Example 14.34 (pp. 378–379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Maximal

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_33Field k p
local notation "Kbar" => AlgebraicClosure (example14_33Field k p)

/-- The restricted valuation on the henselization agrees with
`henselizationValuativeRel`. -/
theorem henselizationValuativeRel_eq_fixed :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    henselizationValuativeRel (example14_34Extension k p) =
      fixedIntermediateValuativeRel (K := K₀)
        (example14_34Henselization k p) :=
  rfl

/-- The maximal admissible field is henselian, because it is algebraic over a
henselization (Kuhlmann, Lemma 7.33). -/
theorem isHenselian_example14_34MaximalField :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    letI := fixedIntermediateValuativeRel (K := K₀)
      (example14_34MaximalField k p)
    IsHenselian (example14_34MaximalField k p) := by
  let := example14_33FieldValuativeRel k p
  let w := example14_34Extension k p
  let := w.1
  have := w.2
  let H := henselization w
  let L := example14_34MaximalField k p
  let := henselizationValuativeRel w
  let := fixedIntermediateValuativeRel (K := K₀) L
  have : IsHenselian H := henselization_isHenselian w
  have hHL : H ≤ L := example14_34MaximalField_admissible.1
  let : Algebra H L :=
    RingHom.toAlgebra (IntermediateField.inclusion hHL).toRingHom
  have : ValuativeExtension H L := ⟨fun x y ↦ by
    rw [ValuativeRel.comap_vle_iff, ValuativeRel.comap_vle_iff]
    rfl⟩
  have : Algebra.IsAlgebraic H L :=
    Algebra.IsAlgebraic.tower_top (K := K₀) (L := H) (A := L)
  exact IsHenselian.of_algebraic (K := H) (L := L)

/-- Adjoining one element to an intermediate field, viewed over `K₀`. -/
noncomputable def example14_34Adjoin
    (L : IntermediateField K₀ Kbar) (ϑ : Kbar) :
    IntermediateField K₀ Kbar :=
  (L⟮ϑ⟯ : IntermediateField L Kbar).restrictScalars K₀

theorem mem_example14_34Adjoin
    (L : IntermediateField K₀ Kbar) (ϑ : Kbar) {x : Kbar} :
    x ∈ example14_34Adjoin L ϑ ↔
      x ∈ (L⟮ϑ⟯ : IntermediateField L Kbar) :=
  Iff.rfl

theorem le_example14_34Adjoin
    (L : IntermediateField K₀ Kbar) (ϑ : Kbar) :
    L ≤ example14_34Adjoin L ϑ :=
  fun _ hx ↦ (L⟮ϑ⟯ : IntermediateField L Kbar).algebraMap_mem ⟨_, hx⟩

/-- An Artin–Schreier adjunction of a separable field remains separable. -/
theorem isSeparable_example14_34Adjoin
    {L : IntermediateField K₀ Kbar} {a : L} {ϑ : Kbar}
    (hsep : Algebra.IsSeparable K₀ L)
    (hϑ : ϑ ^ p - ϑ = algebraMap L Kbar a) :
    Algebra.IsSeparable K₀ (example14_34Adjoin L ϑ) := by
  have := charP_example14_33Field k p
  have : CharP L p :=
    charP_of_injective_algebraMap (algebraMap K₀ L).injective p
  have : Algebra.IsSeparable L (L⟮ϑ⟯ : IntermediateField L Kbar) :=
    (isGalois_adjoin_artinSchreier hϑ).to_isSeparable
  have : Algebra.IsSeparable K₀ L := hsep
  have : Algebra.IsSeparable K₀ (L⟮ϑ⟯ : IntermediateField L Kbar) :=
    Algebra.IsSeparable.trans K₀ L _
  exact ⟨fun x ↦ Algebra.IsSeparable.isSeparable K₀
    (⟨x.1, x.2⟩ : (L⟮ϑ⟯ : IntermediateField L Kbar))⟩

/-- If `dist(η, L) = 0⁻` and `L(ϑ) / L` is an independent Artin–Schreier
defect extension, then `dist(η, L(ϑ)) = 0⁻` (Kuhlmann, Proposition 14.18). -/
theorem one_lt_valuation_sub_eta_of_independent_adjoin
    {L : IntermediateField K₀ Kbar} {a : L} {ϑ : Kbar}
    (hH : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      letI := fixedIntermediateValuativeRel (K := K₀) L
      IsHenselian L)
    (hdist : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      ∀ ζ : L, (1 : ValueGroupWithZero Kbar) <
        valuation Kbar (example14_34Eta k p - ζ.1))
    (hϑ : ϑ ^ p - ϑ = algebraMap L Kbar a) (hmem : ϑ ∉ L)
    (himm : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      IsImmediateAdjoinFixed (K := K₀) L ϑ)
    (hind : letI := example14_33FieldValuativeRel k p
      letI := (example14_34Extension k p).1
      IsIndependentArtinSchreierDefectFixedOver (K := K₀) p L ϑ)
    {ζ : Kbar} (hζ : ζ ∈ example14_34Adjoin L ϑ) :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    (1 : ValueGroupWithZero Kbar) <
      valuation Kbar (example14_34Eta k p - ζ) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := (example14_34Extension k p).2
  by_cases hζL : ζ ∈ L
  · exact hdist ⟨ζ, hζL⟩
  · have hpiL : IsPurelyInseparable L
        (L⟮example14_34Eta k p⟯ : IntermediateField L Kbar) := by
      have := charP_example14_33Field k p
      have : CharP Kbar p :=
        charP_of_injective_algebraMap (algebraMap K₀ Kbar).injective p
      have : CharP L p :=
        charP_of_injective_algebraMap (algebraMap K₀ L).injective p
      have : ExpChar L p := .prime hp.out
      rw [isPurelyInseparable_iff_pow_mem L p]
      intro z
      let S : IntermediateField L Kbar :=
        { carrier := {x | x ^ p ∈ L}
          mul_mem' := fun hx hy ↦ by
            simp only [Set.mem_ofPred_eq, mul_pow]; exact mul_mem hx hy
          one_mem' := by simp
          add_mem' := fun {x y} hx hy ↦ by
            simp only [Set.mem_ofPred_eq, add_pow_char]
            exact add_mem hx hy
          zero_mem' := by simp [zero_pow hp.out.ne_zero]
          inv_mem' := fun _ hx ↦ by
            simp only [Set.mem_ofPred_eq, inv_pow]; exact inv_mem hx
          algebraMap_mem' := fun c ↦ by
            simp only [Set.mem_ofPred_eq]
            exact pow_mem c.2 p }
      have hηS : example14_34Eta k p ∈ S := by
        change example14_34Eta k p ^ p ∈ L
        rw [example14_34Eta_pow]
        exact L.algebraMap_mem _
      have hle : (L⟮example14_34Eta k p⟯ : IntermediateField L Kbar) ≤ S :=
        adjoin_simple_le_iff.mpr hηS
      exact ⟨1, ⟨z.1 ^ p, hle z.2⟩, Subtype.ext (by simp)⟩
    have := charP_example14_33Field k p
    have hVE : ValuativeExtension K₀ Kbar :=
      (example14_34Extension k p).2
    have hnot : ¬ ApproxEquivOver L ζ (example14_34Eta k p) :=
      not_approxEquivOver_purelyInseparable_of_independent
        (K := K₀) (p := p) L hH hϑ hmem himm hind
        ((mem_example14_34Adjoin L ϑ).mp hζ) hζL hpiL
    by_cases hgt : (1 : ValueGroupWithZero Kbar) <
        valuation Kbar (example14_34Eta k p - ζ)
    · exact hgt
    · have hle : valuation Kbar (ζ - example14_34Eta k p) ≤ 1 := by
        rwa [Valuation.map_sub_swap, not_lt] at hgt
      have hval (b : L) :
          valuation Kbar (ζ - b.1) =
            valuation Kbar (example14_34Eta k p - b.1) := by
        rw [show ζ - b.1 =
          (ζ - example14_34Eta k p) +
            (example14_34Eta k p - b.1) by ring]
        exact Valuation.map_add_eq_of_lt_right (valuation Kbar)
          (hle.trans_lt (hdist b))
      refine (hnot ⟨fun b ↦ ?_, fun b ↦ ?_⟩).elim
      · rw [hval b]
        exact hle.trans (hdist b).le
      · rw [hval b]
        exact hle.trans_lt (hdist b)

/-- The maximal admissible field admits no independent Artin–Schreier defect
extension (Kuhlmann, §14.9, Example 14.34). -/
theorem hasNoIndependent_example14_34MaximalField :
    letI := example14_33FieldValuativeRel k p
    letI := (example14_34Extension k p).1
    HasNoIndependentArtinSchreierDefectFixedOver (K := K₀) p
      (example14_34MaximalField k p) := by
  let := example14_33FieldValuativeRel k p
  let := (example14_34Extension k p).1
  have := (example14_34Extension k p).2
  intro a ϑ hϑ hmem himm hind
  let L := example14_34MaximalField k p
  let N := example14_34Adjoin L ϑ
  have hLN : L ≤ N := le_example14_34Adjoin L ϑ
  have hNL : ¬ N ≤ L := fun h ↦
    hmem (h ((mem_example14_34Adjoin L ϑ).mpr
      (mem_adjoin_simple_self L ϑ)))
  have hadm : example14_34Admissible (k := k) (p := p) N := by
    refine ⟨example14_34MaximalField_admissible.1.trans hLN, ?_, ?_⟩
    · exact isSeparable_example14_34Adjoin
        example14_34MaximalField_admissible.2.1 hϑ
    · intro ζ
      exact one_lt_valuation_sub_eta_of_independent_adjoin
        (L := L) isHenselian_example14_34MaximalField
        example14_34MaximalField_admissible.2.2 hϑ hmem himm hind ζ.2
  have hmax := example14_34MaximalField_maximal (k := k) (p := p)
  exact hNL (hmax.2 hadm hLN)

end Maximal

end ValuativeRel
