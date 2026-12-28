/-
Copyright (c) 2026 Alessandro Linzi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alessandro Linzi
-/
module

public import ValuationTheory.Tame.Example14_35Eta
public import ValuationTheory.Tame.Example14_35L0

/-!
# Example 14.35: degree, immediacy and defect of `K(ϑ) / K` (Kuhlmann, §14.9)

For the Example 14.35 base field `K = example14_35Field k p = k(t)^r(a_i | i ∈ ℕ)` and the
dependent Artin–Schreier generator `ϑ = example14_35Theta` of `X ^ p - X - (η / t) ^ p` in
**Kuhlmann, *Valuation Theory*, §14.9, Example 14.35** (p. 379), proves the analogues of the
Example 14.33 statements for `K₀(ϑ) / K₀`:

* `finrank_example14_35Field_theta`: `[K(ϑ) : K] = p`.
* `subsingleton_extensions_example14_35Field_theta`: the valuation on `K` extends uniquely
  to `K(ϑ)` (since `K` is henselian).
* `isImmediate_example14_35Field_theta`: when `k` is algebraically closed, `K(ϑ) / K` is
  immediate.
* `defect_example14_35Field_theta`: when `k` is algebraically closed, `defect K(ϑ) v = p`.

## References

* [F.-V. Kuhlmann, *Valuation Theory*][kuhlmannValuation], §14.9, Example 14.35 (p. 379).
-/

@[expose] public section

open Polynomial IntermediateField ValuativeExtension
open scoped ValuativeRel WithZero RatFunc

universe u

namespace ValuativeRel

section Example14_35ThetaDefect

variable {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

local notation "K₀" => example14_35Field k p
local notation "Kbar" => AlgebraicClosure (example14_35Field k p)

/-- `[K(ϑ) : K] = p` (Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem finrank_example14_35Field_theta :
    Module.finrank K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ = p := by
  have := charP_example14_35Field k p
  have hϑ : example14_35Theta (k := k) (p := p) ^ p - example14_35Theta (k := k) (p := p) =
      algebraMap K₀ Kbar (algebraMap (RatFunc k) K₀ (RatFunc.X⁻¹ ^ (p + 1))) :=
    (example14_35Theta_artinSchreier (k := k) (p := p)).trans
      (example14_35ThetaRhs_eq (k := k) (p := p))
  exact (finrank_adjoin_eq_prime_of_artinSchreier hϑ
    (not_mem_example14_35Field_theta (k := k) (p := p))).1

/-- The valuation on `K` extends uniquely to `K(ϑ)`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem subsingleton_extensions_example14_35Field_theta :
    letI := example14_35FieldValuativeRel k p
    Subsingleton (extensions K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯) := by
  let := example14_35FieldValuativeRel k p
  have : IsHenselian K₀ := isHenselian_example14_35Field k p
  have : FiniteDimensional K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ :=
    adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K₀) (example14_35Theta (k := k) (p := p)))
  exact IsHenselian.subsingleton_extensions

/-- When `k` is algebraically closed, `K(ϑ) / K` is an immediate extension
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem isImmediate_example14_35Field_theta [IsAlgClosed k]
    (v : letI := example14_35FieldValuativeRel k p
      extensions K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯) :
    letI := example14_35FieldValuativeRel k p
    letI := v.1
    haveI : ValuativeExtension K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ := v.2
    ValuativeExtension.IsImmediate K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ := by
  let := example14_35FieldValuativeRel k p
  let := v.1
  have : ValuativeExtension K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ := v.2
  have : IsHenselian K₀ := isHenselian_example14_35Field k p
  have : IsAlgClosed 𝓀[K₀] := isAlgClosed_residueField_example14_35Field k p
  have := charP_example14_35Field k p
  have : FiniteDimensional K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ :=
    adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K₀) (example14_35Theta (k := k) (p := p)))
  exact example14_34_isImmediate_of_finrank_eq_prime_of_isHenselian
    (F := K₀) (E := K₀⟮example14_35Theta (k := k) (p := p)⟯) (p := p)
    (finrank_example14_35Field_theta (k := k) (p := p))
    (valueGroup_example14_35Field_divisible k p p hp.out.pos)

/-- When `k` is algebraically closed, `defect K(ϑ) v = p`
(Kuhlmann, §14.9, Example 14.35, p. 379). -/
theorem defect_example14_35Field_theta [IsAlgClosed k]
    (v : letI := example14_35FieldValuativeRel k p
      extensions K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯) :
    letI := example14_35FieldValuativeRel k p
    defect K₀⟮example14_35Theta (k := k) (p := p)⟯ v = (p : ℚ) := by
  let := example14_35FieldValuativeRel k p
  let := v.1
  have : ValuativeExtension K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ := v.2
  have : IsHenselian K₀ := isHenselian_example14_35Field k p
  have : FiniteDimensional K₀ K₀⟮example14_35Theta (k := k) (p := p)⟯ :=
    adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K₀) (example14_35Theta (k := k) (p := p)))
  obtain ⟨he, hf⟩ := isImmediate_iff_ramificationIdx_eq_one_and_inertiaDeg_eq_one.mp
    (isImmediate_example14_35Field_theta v)
  rw [defect_eq_finrank_div_of_isHenselian K₀⟮example14_35Theta (k := k) (p := p)⟯ v,
    finrank_example14_35Field_theta (k := k) (p := p)]
  change (p : ℚ) /
      ((extensionRamificationIdx v : ℚ) * (extensionInertiaDeg v : ℚ)) = (p : ℚ)
  rw [show extensionRamificationIdx v = 1 from he, show extensionInertiaDeg v = 1 from hf]
  norm_num

end Example14_35ThetaDefect

end ValuativeRel
