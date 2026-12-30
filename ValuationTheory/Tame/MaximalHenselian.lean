/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.MaxMaximal
public import ValuationTheory.Henselian.Immediate
public import ValuationTheory.Tame.AlgebraicallyMaximal

/-!
# Maximal fields are henselian and algebraically maximal

The henselization is an immediate extension, so a maximal field is
henselian. Every immediate algebraic extension is then trivial.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §8.5 and
  §11.4, Corollary 11.29 and Lemma 11.30.
-/

@[expose] public section

open scoped ValuativeRel
open IntermediateField ValuativeExtension

universe u

namespace ValuativeRel

variable {K : Type u} [Field K] [ValuativeRel K]

omit [ValuativeRel K] in
/-- Helper for Kuhlmann Corollary 11.29. -/
lemma eq_bot_of_surjective_algebraMap
    {L : IntermediateField K (AlgebraicClosure K)}
    (h : Function.Surjective (algebraMap K L)) :
    L = ⊥ := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  obtain ⟨c, hc⟩ := h ⟨x, hx⟩
  exact mem_bot.mpr ⟨c, congrArg Subtype.val hc⟩

/-- A maximal valued field is henselian. (Kuhlmann, Corollary 11.29) -/
theorem IsMaximalField.isHenselian (hK : IsMaximalField K) :
    IsHenselian K := by
  let w := defaultExtension K
  let := henselizationValuativeRel w
  have := henselization_valuativeExtension w
  have himm := henselization_isImmediate w
  have hsurj := hK (henselization w) himm
  have hbot : henselization w = ⊥ :=
    eq_bot_of_surjective_algebraMap hsurj
  exact (isHenselian_iff_henselization_eq_bot w).mpr hbot

/-- A maximal valued field is algebraically maximal.
(Kuhlmann, Corollaries 11.29 and 11.31) -/
theorem IsMaximalField.isAlgebraicallyMaximal
    (hK : IsMaximalField K) :
    haveI := hK.isHenselian
    IsAlgebraicallyMaximal K := by
  have := hK.isHenselian
  intro L himm
  let := absoluteValuativeRel K
  have := absoluteValuativeExtension K
  let := ValuativeRel.comap (algebraMap L (AlgebraicClosure K))
  have := valuativeExtension_of_intermediateField L
  exact eq_bot_of_surjective_algebraMap (hK L himm)

end ValuativeRel
